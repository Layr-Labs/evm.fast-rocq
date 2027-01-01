From Candidate Require Import ProofBatch0070 ProofBatch0054 ProofBatch0007 ProofBatch0039 ProofBatch0025 ProofBatch0012 ProofBatch0013 ProofBatch0002 ProofBatch0047 ProofBatch0021 ProofBatch0014 ProofBatch0000 ProofBatch0057 ProofBatch0061 ProofBatch0024 ProofBatch0053 ProofBatch0045 ProofBatch0006 ProofBatch0034 ProofBatch0062 ProofBatch0069 ProofBatch0020 ProofBatch0029 ProofBatch0036 ProofBatch0011 ProofBatch0063 ProofBatch0056 ProofBatch0023 ProofBatch0055 ProofBatch0001 ProofBatch0042 ProofBatch0041 ProofBatch0028 ProofBatch0003 ProofBatch0068 ProofBatch0051 ProofBatch0044 ProofBatch0067 ProofBatch0040 ProofBatch0046 ProofBatch0010 ProofBatch0065 ProofBatch0059 ProofBatch0037 ProofBatch0004 ProofBatch0008 ProofBatch0005 ProofBatch0043 ProofBatch0038 ProofBatch0060 ProofBatch0009 ProofBatch0026 ProofBatch0032 ProofBatch0035 ProofBatch0019 ProofBatch0058 ProofBatch0066 ProofBatch0018 ProofBatch0022 ProofBatch0052.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
Module Qawg.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QawX QawW Qd8 QvB QaD Qdw Qas Qap QaG Qai Qck QaM Qji QY Qab QaU QaH QaB QN QT QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeG3 input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock t ->YF s child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->exists launch launched head last out,reached prepared s Ycj launch/\ caller_path(Ylo "frame_start")Ycj launch prepared s/\ globals launch=globals s/\lower<=clock launch/\ evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) /\ Yj t=Yj last/\ reached Ycj launch driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\ YF launch child/\YaV launch bs tx msg fence first owns/\ (YkC launch child ->YaV head bs tx msg fence first owns/\ YgU head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P At Time Ev Cover Group Catalog Run.
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)as(launch&launched&Path&Visit&_&Actual).
destruct(Ykq _ _ _ _ _ Path _ _ Actual)as(z&Back&Frame);rewrite Run in Back;injection Back as<-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaP _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(YeFt input ctxt s0 k lower s launch bs pl rows n bo arr tx log buf cell directory floor msg fence first owns D U P At ltac:(lia)Path Cover Group Catalog)as(Names&Tables&Before).
assert(LaunchTime:lower<=clock launch)by lia.
assert(Active:YF launch child)by(unfold YF;now rewrite Names).
destruct(YeFu input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns D U P(reached_trans _ _ _ _ _ _ At Visit)ltac:(lia)Active Cover Tables Before Actual)as(head&last&out&Head&Drive&End&Preserve).
exists launch,launched,head,last,out;split;[exact Visit|split;[exact Path|split;[exact Names|split;[exact LaunchTime|]]]].
exact(conj Actual(conj(eq_trans Frame End)(conj Head(conj Drive(conj Active(conj Tables Preserve)))))).
Qed.
End Qawg.
Module Qawh.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import QaM QJ.
Local Opaque evaluate.
Lemma Y2P {F} mark target(x y:state 64 F)p s:caller_path mark target x p s ->caller_path mark target y p s ->x=y.
Proof.
intros Path;revert y.
induction Path as[Hit|k sh e q s v Miss Arg Shape Next IH|a b s mid Miss Prefix Next IH|k sh f args q s pc ls rt v mid Miss Entry Body Binding ReturnShape Next IH];intros y Other;inversion Other;subst;try congruence.
- match goal with K:caller_path mark target y q(set_var k ?w s) |- _=>assert(w=v)by congruence;subst;exact(IH y K)end.
- match goal with K:caller_path mark target y b ?end_|- _=>assert(end_=mid)by congruence;subst;exact(IH y K)end.
- destruct Entry as(vs&Args&Lookup&Clock).
match goal with E:entry_call s f args ?pc' ?ls' ?rt' |- _=>destruct E as(vs' &Args' &Lookup' &Clock');assert(vs'=vs)by congruence;subst vs';assert(pc'=pc)by congruence;assert(ls'=ls)by congruence;subst end.
match goal with K:caller_path mark target y q(set_var k ?w(set_locals(locals s) ?end_)) |- _=>assert(w=v)by congruence;assert(end_=mid)by congruence;subst;exact(IH y K)end.
Qed.
End Qawh.
Module Qawi.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd8 QvB QaD Qdw Qas Qap QaG Qai Qck QaM QY Qab QaH QaB QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 QpM Qap QaG QZ Qawd Qawe Qawf QYM Qcb Qb9 QfF Qad0 QaD Qawg Qawh Q1X QvB.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeG4 input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b body sys ->Yj sys=Yj b ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared ready ->YF ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->exists head last ret,reached prepared ready driver head/\evaluate(driver,head)=(Some(panSem.Return ret),last) /\ Yj t=Yj last/\ (exists tx log buf dir floor msg fence first packet stop,let owns:=Qb3.Yai(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in YaV head bs tx msg fence first owns/\YgU head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(Ylo "frame_start")Ycj u prepared ready/\YkC u child.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YeG0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as(after&tailfin&opened&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&At&Tail&Mark&Name&End&Final&Clock&Target&Lo&Hi&Operand&Stable&Geometry&Publish&Cases).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Beacon Enter))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YeG1 sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YF launch opened/\ YaV launch bs tx msg fence first(Qb3.Yai(YS bs pl rows n bo arr tx log(Qas.BuilderKeyBuffer buf)fence first)packet stop) /\YgU launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\ dispatch_startup_fields after launch opened msg/\(Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_&_&_&Normal)|(raised&dis&en&val&finish&post&end_&YK7&Outcome&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- destruct Normal as(l&R&E&A&G&Bnd&F&O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_&_&l&R&E&A&G&Bnd&F&O);exists l;auto 8. }
destruct Ready as(launch&R&E&A&G&Bnd& (Link&Flag&Code) &O).
assert(ready=launch)by(exact(YdZw sys ready launch C Scope(reached_trans _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as<- <-.
pose proof G as(h&os&fs&ws&_&_&Max&BsEnd&TxEnd&Gap&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max.
assert(Choices:Yl ready msg 168=Word(n2w 1) \/Yl ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:Yl ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(YeG2 input ctxt s0 k b sys ready t child lower msg target D Beacon Enter Frame Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia)ltac:(lia))as(head&z&ret&Head&Drive&Back& (launch&Path&Quiet) &Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Beacon(reached_trans _ _ _ _ _ _ Enter Scope))as Global.
set(owns:=Qb3.Yai(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in*.
destruct(YeG3 input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns D Un Pn Global Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)as(u&uend&actual&done_&v&Visit&Pu&Names&Tc&Eval&EndFrame&Site&DR&Ac&Gu&W).
assert(launch=u)by(exact(Y2P _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(YYb sys actual head C(reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ Visit Site))(reached_trans _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End Qawi.
Module Qawj.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QvB QaD Qdw Qas Qap QaG Qai QaM Qab QaH QN QT QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 QpM Qap QaG Qawd Qawe Qcb Qb9 QfF QaD QvB.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qawi.
Theorem YeG5 input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b body sys ->Yj sys=Yj b ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared ready ->YF ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->exists head last ret,reached prepared ready driver head/\evaluate(driver,head)=(Some(panSem.Return ret),last) /\ Yj t=Yj last/\ (exists tx log buf dir floor msg fence first packet stop,let owns:=Qb3.Yai(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in YaV head bs tx msg fence first owns/\YgU head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\forall a,w2n a<scratchStart ->memory head a=memory ready a.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YeG4 input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child D Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut)as(head&last&ret&Head&Drive&End&Catalog&Words&Launch).
exists head,last,ret;exact(conj Head(conj Drive(conj End(conj Catalog Words)))).
Qed.
End Qawj.
Module Qawk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qcb Qas Qgk QfF QaH Qb9 Qai Qab QU QN QT QJ QG QY Qaw2 QaG QpM Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawA QawB Qap QaG QawC QaI QawU QfA Qb8 Qr5 Qu4 QawH.
Theorem YeG6 input ctxt s0 k b out sys lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->lower<=clock(snd(evaluate(body,sys))) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,Yf6 pl bo a ->memory t a=memory s a) ->YeFJ sys lower bs pl rows n bo arr cell(Yf6 pl bo).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell U P Prepared.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
refine(YeFL input ctxt s0 k sys lower bs pl rows n bo arr cell _ D Root U P Prepared _).
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo3 input ctxt s0 k out body sys D Out Sys)as(owner1&B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(YwG input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(Yas _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YeFS input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)as(nib&Nib&Nlow&Sponge&PlLow).
exact(YeFr input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns D Beacon Pl Target Tgt Prior Out(reached_trans _ _ _ _ _ _ Sys Path)Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia)ltac:(lia)Cell BufFit KeyEnd ltac:(lia)Cover Warm Catalog Leaf U P Run Cut).
Qed.
End Qawk.
Module QEH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qas Qgk QfF QaH Qab QN QT QJ Qaw2 QpM Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawA QawB Qap QawC QfA Qr5 QawH.
Import Qawj Qawk FrameIterationWork.
Import QBX QaR.
Definition YeG7 {F} bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):=Y7 s bs tx msg fence first owns/\YFP s bs pl rows n bo arr tx log buf cell dir floor(w2n fence).
Import Ql7 Qpl Qat QaJ.
Lemma YWk {F}(s t:state 64 F)hp owns rows:Yj t=Yj s ->Ydn s hp owns rows ->Ydn t hp owns rows.
Proof.
intros Frame[All Peers];split;[|exact Peers].
intros r I;destruct(All r I)as((Base&Width&Wide&Content) &Apart).
split;[split;[exact Base|split;[exact Width|split;[exact Wide|]]]|exact Apart].
apply(Ymt s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
intros b n a _ _;exact(f_equal(fun z=>memory z a)Frame).
Qed.
Lemma YeG8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:Yj t=Yj s ->YeG7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->YeG7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros Frame[Tables(hp&segments&records&zones&old&fresh&index&Ptr&Dir&Block&Tx&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads)].
split.
- destruct Tables as(h&os&fs&ws&H&A&Max&Bs&TxBound&Fence&Msg&Top&B&T&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YWk s t h owns _ Frame Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
- exists hp,segments,records,zones,old,fresh,index.
do 17(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YWk s t hp _ _ Frame Group).
all:try exact(YuX s t hp dir segments records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
Qed.
End QEH.
Module QTb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qcb QcM.
Open Scope N_scope.
Import alignment.
Import Qas QcC QcF Qat QbV Qbi QdO QfS Qae QaJ QBX.
Lemma Yxk {F}(s:state 64 F)hp top base specs xs ys:List.Forall2(YaU s base)specs xs ->List.Forall2(YaU s base)specs ys -> (forall r,List.In r xs ->Ybl s hp r) ->(forall r,List.In r ys ->Ybl s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaU s base spec ?peer|-_=>assert(E:r=peer)by(apply(Yba s hp top r peer(Rx r(or_introl eq_refl)) (Ry peer(or_introl eq_refl)));destruct Bound as((_&A) &_);destruct Other as((_&B) &_);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Theorem YeG9 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YFP s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YeAg s pl rows n bs ->(exists idx,YE9 s bo arr idx) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n(YE bs)+64<=w2n arr+128 ->YbR s bo arr pl rows n bs cell.
Proof.
intros(hp&os&fs&ws&H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds) (top&parts&records&zones&old&fresh&r&H' &Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Payload Journal Log Buf Al Lo End Before KeyEnd.
unfold Yn in H,H';rewrite H in H';injection H' as<-.
assert(Ident:os=old).
{ apply(Yxk s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl I)))). }
subst os.
assert(Rold:forall q,List.In q old ->YaB s hp q).
{ intros q I;exact(Strong q(in_or_app _ _ _(or_introl I))(or_introl I)). }
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+split.
*intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(_&Away).
split;[exact(Rold x I)|intros b k p m R S;exact(Away b k p m(or_introl R)S)].
*intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+split;[rewrite !map_app in Unique;exact(NoDup_app_remove_r _ _(NoDup_app_remove_r _ _ Unique))|split;[intros b k R;exact(Bounds b k(or_introl(or_introl R)))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes[Prefix|[(-> & ->)|(peer&In&Segment)]]Piece.
*exact(Apart b len p bytes(or_introl Prefix)Piece).
*pose proof(proj2(Ydw s hp r p bytes Ready Piece));right;lia.
*apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+split.
*intros items Bind All;assert(items=old)by(exact(Yv9 s hp hp bs _ items old Bind B All Rold)).
subst items;intros x I;exact(Sep x(in_or_app _ _ _(or_introl I))).
*intros q K Q;rewrite Name in K;injection K as Eq.
assert(r=q)by(exact(Yba s hp hp r q(YaQ s hp r Ready)(YaQ s hp q Q)Eq));now subst.
+destruct Regions as(BlockRegion&_&Cell&K&S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj BlockRegion(conj Cell(conj K S))))))).
Qed.
End QTb.
Module Qawl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qcb QcM Qan.
Open Scope N_scope.
Import alignment.
Import Qas Qat QbV Qbi QdO Qau QfS Qae Qan Qa9 QaQ Qnb Qbm QeP Qbz QTb Qt5 QBX QaJ.
Lemma YeGA {F}(s:state 64 F)bs rows members spec:List.Forall2(YaU s bs)rows members ->List.In spec rows ->exists r,List.In r members/\YaU s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item&I&R);exists item;split;[now right|exact R].
Qed.
Theorem YeGB {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp cell dir floor ceiling:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YFP s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->w2n YG<=w2n bs -> (forall b k,journal_output_regions(YE bs)log bo arr b k ->YU b k bs 80) ->exists tab,YzY s hp bs tab(journal_output_regions(YE bs)log bo arr).
Proof.
intros B(top&parts&records&zones&old&fresh&index&Ptr&D&Bl&Tr&Gr&Strong&Rest)Hp Floor Sep.
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YeGA s bs _ _ YaL Bl(ltac:(apply in_or_app;right;now left)))as(r&In&Slot&Width&Stride).
change(Yaw r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(_&Apart).
pose proof(Strong r(in_or_app _ _ _(or_introl In))(or_introl In))as Ready.
assert(Shape:r=YnT(Yo r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:YV r(Yo r)88)by(left;auto).
pose proof(proj2(Ydw s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(Yo r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(Yo r)88(or_introl(or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))))Head)as S.
unfold YU in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n YG)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(Yo r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(Ycm5 s hp(Yo r)(table_arrays_at r)).
- now rewrite<-Shape.
- rewrite<-Shape;intros b k p m R S;exact(Apart b k p m(or_introl(or_intror(or_intror(or_intror(or_introl R)))))S).
Qed.
Theorem YeGC {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx ceiling msg fence first:system_builder_geometry en bs tx arr buf floor ->YE9 en bo arr oldidx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) -> (forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->YpS t bo(w2n arr+128)[(56,arr);(64,idx)] ->YeAg t pl rows n bs ->Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YFP t bs pl rows n bo arr tx log buf cell directory floor ceiling ->YbR t bo arr pl rows n bs cell.
Proof.
intros[Buf Order KeyEnd Base Align High Floor] (h&key&l&owner&old&H&K&L&Cap&Low&Before&End&Gap&Out&Read)Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as<-;rewrite J in L;injection L as<-.
destruct Read as(B&_&Sponge&_&_&Apart&_);rewrite Bs in B;injection B as<-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(YeG9 t bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp&os&fs&ws&Hp&_&_&_&_&_&_&_&Bt&_).
destruct(YeGB t bs pl rows n bo arr tx log buf hp cell directory floor ceiling Bt Scan Hp Sponge Apart)as(tab&R).
exists idx,hp,(YE bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End Qawl.
Module Qawm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaR Qawl Qac2 Qa0 QaT Qat QaL Qab QT QN QJ Qae QaJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YeGD {F}(s:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->exists hp account storage ac sc,Yn s hp/\ FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\ Yan s tx 16(Yo account) /\Yan s tx 32(Yo storage) /\ Ybl s hp account/\Ybl s hp storage/\ Yan s(Yo account)24 ac/\Yan s(Yo storage)24 sc.
Proof.
intros(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&Ts&_&Bind&_&G&_).
destruct(YeGA s tx _ _(Build_record_table 16 20 24 32)Bind ltac:(cbn[tx_rows List.In];tauto))as(a&Ia&SlotA&_).
destruct(YeGA s tx _ _(Build_record_table 32 20 24 8)Bind ltac:(cbn[tx_rows List.In];tauto))as(d&Id&SlotD&_).
assert(Ready:forall r,List.In r fresh ->Ybl s hp r).
{ intros r I;apply(proj1(proj1 G r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
exists hp,a,d;eexists;eexists;exact(conj Ptr(conj Ts(conj SlotA(conj SlotD(conj(Ready a Ia)(conj(Ready d Id) (conj(Yd68 s hp a(Ready a Ia))(Yd68 s hp d(Ready d Id))))))))).
Qed.
End Qawm.
Module Qawn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLc QEH QaR QlO Ql7 Qab QT QN QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YOQ {F} bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes(s:state 64 F):=Y7 s bs tx msg fence first owns/\YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Lemma Y7J {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes:Yj t=Yj s ->YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes s ->YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes t.
Proof.
intros Frame[Tables(hp&segments&records&zones&old&fresh&index&Ptr&Dir&Block&Tx&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&DirAway&IndexAway)].
split.
- destruct Tables as(h&os&fs&ws&H&A&Max&Bs&TxBound&Fence&Msg&Top&B&T&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YWk s t h owns _ Frame Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
- exists hp,segments,records,zones,old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YWk s t hp _ _ Frame Group).
all:try exact(YuX s t hp dir segments records zones Frame Dir).
all:try(intros b len Piece;apply DirAway;eapply YxF;[exact Dir|intros p k Q a V;exact(f_equal(fun st=>memory st a)Frame)|exact Piece]).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
Qed.
End Qawn.
Module Qawo.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qas7 QauV QcH Qat QhP Qek QoC QmI Qa9 Qau QQ QG QJ Qaf QY Qab Qac QU Qad Qae QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance) (dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yo src).
Hypothesis Dst:Ya start(strlit "dst")(Yo dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:Yaw src=Yaw dst.
Hypothesis Unique:List.NoDup(map Yo(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Definition YeGE(s:state 64 F):=exists h a,Yn s h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy/\ Yeq s h owns(pre++Yd7 dst a::post) /\ (Yd7 dst a=dst \/w2n hp<=w2n(array_keys a)) /\ forall b n x,Yop owns(pre++post)b n ->YD b n x ->memory s x=memory start x.
Lemma YeGF s t rv:reached union_body start setter s ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->YeGE(Yj s) ->YeGE(Yj t).
Proof.
intros At Run(h&a&H&A& (Low&Hi) &Group&Origin&Same).
change(Yeq s h owns(pre++Yd7 dst a::post))in Group.
assert(Inside:List.In src(pre++Yd7 dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(Ye4X s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Yblg initial start s(Yo src)(Yo dst)_(proj1 M)Root Src Dst At Rows)as(key&value&T&K&V&Fit&Query).
assert(ND:List.NoDup(map Yo(pre++Yd7 dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
assert(Older:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h).
{ intros b n O;specialize(Bounds b n O);lia. }
assert(KeyWords:forall x,YcI key(Yaw(Yd7 dst a))x ->exists b n,Yop owns(pre++post)b n/\YD b n x).
{ change(Yaw(Yd7 dst a))with(Yaw dst);rewrite<-Width.
intros x Q;destruct(Query x Q)as(b&n&Seg&Cell);exists b,n;split;[right;exists src;auto|exact Cell]. }
assert(KeyFit:w2n key+Yaw(Yd7 dst a)<=dimword 64).
{ change(Yaw(Yd7 dst a))with(Yaw dst);rewrite<-Width;exact Fit. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Ms.
destruct(Ycy7 s t h owns pre(Yd7 dst a)post key value rv Group ND Older KeyWords KeyFit H A Hi Ms T K V Run)as(stop&new&P&Al&Span&Kept&Keep).
pose proof(YeA7 s t h stop owns pre(Yd7 dst a)post new key value rv Group ND Older KeyWords KeyFit H A Hi Ms T K V Run Kept)as Provenance.
change(Yd7 dst new=Yd7 dst a \/w2n h<=w2n(array_keys new))in Provenance.
assert(NewOrigin:Yd7 dst new=dst \/w2n hp<=w2n(array_keys new)).
{ destruct Provenance as[Unchanged|Fresh];[|right;lia].
destruct Origin as[Old|Above];[left;now rewrite Unchanged|].
right;apply(f_equal table_arrays_at)in Unchanged;change(new=a)in Unchanged;now rewrite Unchanged. }
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|split;[exact NewOrigin|]]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem YeGG t rv:Yn start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yeq start hp owns(pre++dst::post) ->evaluate(union_body,start)=(Some(panSem.Return rv),t) ->YeGE t.
Proof.
intros H A Hi G Run;apply(YblH start YeGE(YN _ _(proj1 M)_ _ Root)YeGF t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|split;[left;destruct dst;reflexivity|intros;reflexivity]]]]].
Qed.
End Union.
End Qawo.
Module QGd.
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
Import QDG Qat QbV Qa9 Qau Qaa Qc2 QbO Qa0 Qdq QbE QaT Qbm Qzz Qcx QZ QQ QG QJ Qaf Qab QU Qad QT QN Qag Qeh QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Definition YeGH:=Eval vm_compute in call_closure 5000[] [strlit "htab_union_into"].
Definition YeGI(f:funname):=existsb(fun g=>bool_decide(g=f))YeGH.
Example direct_union_globals:forallb(fun key=>forallb(Qag.entry_ok key YeGI)(functions guestAst) &&keeps_key key YeGI union_body)[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeGJ {F}(s t:state 64 F)rv:code s=Yi ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key In;pose proof direct_union_globals as All;rewrite forallb_forall in All;specialize(All key In).
apply Bool.andb_true_iff in All as[Closed Stable];exact(Yao _ _ Closed(_,s)C Stable _ _ Run).
Qed.
Theorem YeGK {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder br tr dst src ret:let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in mapped initial ->reached QG.entry_call initial union_body s ->Ya6 s bs pl rows n bo arr tx log builder ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->Ya6 t bs pl rows n bo arr tx log builder/\ (forall b len x,owns b len ->YD b len x ->memory t x=memory s x) /\ forall off tab,List.In off(map record_offset tx_rows) ->Yl s tx off=Word tab ->Yl t tab 24=Yl s tab 24.
Proof.
intros owns M At(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)Bin Tin Sizes D S Dst Src Run.
destruct(Ybv s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybv s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(Ye4a initial s hp owns pre item(post++fresh)other M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Unique Bounds t ret H Al Limit Group Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YD b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Counts:forall off tab,List.In off(map record_offset tx_rows) ->Yl s tx off=Word tab ->Yl t tab 24=Yl s tab 24).
{ intros off tab I Field;apply in_map_iff in I as(spec& <- &Member).
destruct(Ybv s tx _ _ spec Tx Member)as(xs&peer&ys&Seq& ((_&Slot) &_)).
rewrite Field in Slot;injection Slot as Eq;subst tab.
assert(In:List.In peer(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:YV peer(Yo peer)88)by(left;auto).
assert(Inside:List.In peer(pre++item::(post++fresh)))by(apply in_or_app;right;right;apply in_or_app;right;rewrite Seq;apply in_elt).
pose proof(proj2(Ydw s hp peer _ _(proj1(proj1 Group peer Inside))Seg))as B.
unfold Yl;apply(Keep(Yo peer)88);[right;exists peer;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact(conj W Counts)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YeGJ s t ret(YN _ _(proj1 M)_ _ At)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n Yy)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(Ycyd pre item(post++fresh)a)as Same;rewrite<-ListEq in Same.
destruct(Ycye old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(Ycyf t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(Ycyf t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+rewrite<-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End QGd.
Module Qawp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qawo Qat Qa9 Qau Qld QeB Qmu QdO Q78 QiL QEf QGd Qag QQ QG QT QJ QU Qae Qad Qac.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Example union_preserves_directory_name:forallb(Qag.entry_ok(strlit "bal_accounts")YeGI)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")YeGI body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeGL {F}(initial s t:state 64 F)hp owns pre dst post src directory segments records zones rv:mapped initial ->reached QG.entry_call initial body s ->Ya s(strlit "src")(Yo src) ->Ya s(strlit "dst")(Yo dst) ->List.In src(pre++post) ->Yaw src=Yaw dst ->List.NoDup(map Yo(pre++dst::post)) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcW s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Yeq s hp owns(pre++dst::post) -> (forall r,List.In r(pre++dst::post) ->YvK segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=YxX segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YcW t top directory more records zones/\YpJ hp segments records zones more records zones/\ Yeq t top owns(pre++Yd7 dst arrays::post) /\ (forall r,List.In r(pre++Yd7 dst arrays::post) ->YvK more records zones r) /\ (forall b len a,Yop owns(pre++post)b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M At ArgS ArgD Peer Width ND Bounds Dir Align Limit G Sep Run.
set(extra:=YeW s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Yeq s hp protected(pre++dst::post)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YDN s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Yon s hp directory segments records zones Dir b len Piece)]. }
destruct(YeGG initial s hp protected pre dst post src M At ArgS ArgD Peer Width ND Fit t rv(proj1 Dir)Align Limit WithDirectory Run)as(top&arrays&Ptr&A&Span&Final&Origin&Keep).
set(more:=YxX segments hp top).
assert(Shape:more=segments \/(more=YqW segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,YxX;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YqC s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yao _ _(proj1 union_preserves_directory_name)(body,s)(proj1 Ms) (proj2 union_preserves_directory_name)_ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[|split]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r In;pose proof(proj1(proj1 Final r In))as Ready.
apply in_app_or in In as[Earlier|[<-|Later]].
*exact(Y2R s t hp top directory segments records zones r r Dir(Sep r(in_or_app _ _ _(or_introl Earlier)))Ready eq_refl(or_introl eq_refl)).
*exact(Y2R s t hp top directory segments records zones dst(Yd7 dst arrays)Dir(Sep dst ltac:(apply in_or_app;right;left;reflexivity))Ready eq_refl Origin).
*exact(Y2R s t hp top directory segments records zones r r Dir(Sep r ltac:(apply in_or_app;right;right;exact Later))Ready eq_refl(or_introl eq_refl)).
+intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qawp.
Module Qawq.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qat QaJ Qpl Qa9 QauU Qj8 QcC Qbh QcH Qau Qae QJ Qad Qab QQ QT QU QaQ.
Open Scope N_scope.
Theorem YeGM {F}(s t:state 64 F)hp owns r rows key value ret:YaB s hp r ->Ydn s hp owns(r::rows) ->(forall q,List.In q rows ->Yo r<>Yo q) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall cell,YcI key(Yaw r)cell ->exists b n,Yop owns rows b n/\YD b n cell) ->w2n key+Yaw r<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ (Yd7 r new=r \/w2n hp<=w2n(array_keys new)) /\YaB t stop(Yd7 r new) /\Ydn t stop owns(Yd7 r new::rows) /\ forall b n a,Yop owns rows b n ->YD b n a ->memory t a=memory s a.
Proof.
intros(Base&Width&Wide&Rep)(Items&Pairs)Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_&Sep).
assert(Full:Yau(Yop owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,Yop owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(YcE _ _ _ _ _ _ R B Str b n Seg). }
destruct(YcUc s t hp(Yo r)(Yaw r)(table_stride r)(table_lanes r)(table_arrays_at r)(Yop owns rows)key value ret Rep(proj1(YfV _ _)Full)Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop&a&P&Al&Span&New&S&Frame).
set(fresh:=Yd7 r a).
assert(Apart:Yau(Yop owns rows)fresh)by(apply(proj2(YfV _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Strong:YaB t stop fresh)by(exact(conj Base(conj Width(conj Wide New)))).
pose proof(YeA6 s t hp stop r fresh(Yop owns rows)key value ret(conj Base(conj Width(conj Wide Rep)))Strong eq_refl Full Safe Query Fit H Ah Hi M T K V Run)as Origin.
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+split;[exact(YaQ t stop fresh Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Ymt s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YCx;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
End Qawq.
Module Qawr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Parameters.
Import Qp4 Qek QaJ Qat QdQ QaL Qaa Qad Qe6 Qau Qa9 QZ.
Open Scope N_scope.
Theorem YeGN {F} (s:state 64 F)src keys nodes ord size stride lanes cap pos(owns:word 64 ->N ->Prop):YdN s src keys nodes ord pos size stride cap -> (forall i,w2n i<w2n pos ->exists leaf,memory s(Yf8 ord i)=Word leaf/\w2n leaf<=cap) ->aligned 3 keys ->stride=8*lanes ->owns src 88 ->owns keys((cap+1)*stride) ->owns ord((cap+1)*8) ->Ybmd src size owns s.
Proof.
intros Lay Rows Al Step Header KeyArray OrdArray.
destruct Lay as((NR&ORoom&Fit) &Tab&Nodes&Pc&Small&_&Str&Ks&_&Count&Order).
change(w2n Yy)with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->Yan s src off v ->Yan t src off v).
{ intros off v B[D V];split;[rewrite Dom;exact D|unfold Yl;rewrite(Same src 88 _ Header);[exact V|]].
unfold YD;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In)as(leaf&Read&Valid).
exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord((cap+1)*8)_ OrdArray);[exact Read|].
unfold YD,Yf8;rewrite<-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Ybme keys leaf size stride lanes cap Al Step Small ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia))as(End&Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.
Theorem YeGO {F}(s:state 64 F)hp r:Ybl s hp r ->Ybmd(Yo r)(Yaw r)(YV r)s.
Proof.
destruct r as[src size lanes[ks ns ord half]].
intros(_&_&_&_&Al&_&_&_&pos&next&live&slots&Lay&_&_&_&Nx&Live&Shape).
apply(YeGN s src ks ns ord size(8*lanes)lanes(2*half)pos _ Lay);[|exact Al|reflexivity|left;auto|right;left;auto|right;right;right;auto].
intros i I;destruct Shape as[(-> &_)|(_&root&tag&Index&_)].
- change(w2n i<0)in I;lia.
- destruct Index as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows i I)as(leaf&Read&L);exists leaf;split;[exact Read|exact(N.le_trans _ _ _(N.lt_le_incl _ _(proj2(Live leaf L)))(proj2 Nx))].
Qed.
End Qawr.
Module Q2U.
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
Import Qawq Qawr QaJ QEH.
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yo src).
Hypothesis Dst:Ya start(strlit "dst")(Yo dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:Yaw src=Yaw dst.
Hypothesis Unique:forall q,List.In q rows ->Yo dst<>Yo q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Definition YeGP(s:state 64 F):=exists h a,Yn s h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy/\ (Yd7 dst a=dst \/w2n hp<=w2n(array_keys a)) /\YaB s h(Yd7 dst a) /\Ydn s h owns(Yd7 dst a::rows) /\ forall b n x,Yop owns rows b n ->YD b n x ->memory s x=memory start x.
Lemma YeGQ s t rv:reached union_body start setter s ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->YeGP(Yj s) ->YeGP(Yj t).
Proof.
intros At Run(h&a&H&A& (Low&Hi) &Origin&Strong&Group&Same).
apply(YWk(Yj s)s h owns _ eq_refl)in Group.
pose proof(proj1(proj1 Group src(or_intror Peer)))as Ready.
pose proof(YeGO s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Yblg initial start s(Yo src)(Yo dst)_(proj1 M)Root Src Dst At Rows)as(key&value&T&K&V&Fit&Query).
destruct(YeGM s t h owns(Yd7 dst a)rows key value rv Strong Group Unique ltac:(intros b n O;specialize(Bounds b n O);lia)ltac:(change(Yaw(Yd7 dst a))with(Yaw dst);rewrite<-Width;intros x Q;destruct(Query x Q)as(b&n&Seg&Cell);exists b,n;split;[right;exists src;auto|exact Cell])ltac:(change(Yaw(Yd7 dst a))with(Yaw dst);rewrite<-Width;exact Fit)H A Hi(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))T K V Run)as(stop&new&P&Al&Span&Provenance&NewReady&Kept&Keep).
assert(NewOrigin:Yd7 dst new=dst \/w2n hp<=w2n(array_keys new)).
{ change(Yd7 dst new=Yd7 dst a \/w2n h<=w2n(array_keys new))in Provenance.
destruct Provenance as[E|Above];[|right;lia].
destruct Origin as[Old|Above];[left;now rewrite E|right;apply(f_equal table_arrays_at)in E;change(new=a)in E;now rewrite E]. }
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact NewOrigin|split;[exact NewReady|split;[|]]]]]].
- exact(YWk t(Yj t)stop owns _ eq_refl Kept).
- intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem YeGR t rv:Yn start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaB start hp dst ->Ydn start hp owns(dst::rows) ->evaluate(union_body,start)=(Some(panSem.Return rv),t) ->YeGP t.
Proof.
intros H A Hi Strong G Run.
assert(Seed:YeGP(Yj start)).
{ exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(YWk start(Yj start)hp owns _ eq_refl G). }
destruct(YblH start YeGP(YN _ _(proj1 M)_ _ Root)YeGQ t rv Run Seed)as(top&arr&Ptr&Al&Span&Origin&Ready&Group&Same).
exists top,arr;exact(conj Ptr(conj Al(conj Span(conj Origin(conj Ready(conj(YWk(Yj t)t top owns _ eq_refl Group)Same)))))).
Qed.
End Union.
End Q2U.
Module QBC.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qat QhP Qek QoC QmI Qa9 Qau QQ QG QJ Qab QU Qad Qae QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaJ Q2U.
Lemma YDc {F}(s:state 64 F)hp owns(xs ys:list table_instance): (forall r,List.In r ys ->List.In r xs) ->Ydn s hp owns xs ->Ydn s hp owns ys.
Proof.
intros Included(Rows&Pairs);split;[intros r I;exact(Rows r(Included r I))|].
intros r q Ir Iq Ne;exact(Pairs r q(Included r Ir)(Included q Iq)Ne).
Qed.
Theorem YeGS {F}(initial s t:state 64 F)hp owns pre dst post src rv:mapped initial ->reached QG.entry_call initial union_body s ->Ya s(strlit "src")(Yo src) ->Ya s(strlit "dst")(Yo dst) ->List.In src(pre++post) ->Yaw src=Yaw dst ->List.NoDup(map Yo(pre++dst::post)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaB s hp dst ->Ydn s hp owns(pre++dst::post) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (Yd7 dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\ YaB t top(Yd7 dst arrays) /\Ydn t top owns(pre++Yd7 dst arrays::post) /\ forall b len x,Yop owns(pre++post)b len ->YD b len x ->memory t x=memory s x.
Proof.
intros M R S D Src Width ND Bounds H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yo dst<>Yo q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo pre)(map Yo post)(Yo dst)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YDc s hp owns _(dst::pre++post) (fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(YeGR initial s hp owns dst(pre++post)src M R S D Src Width Ne Bounds t rv H Al Max Ready Group Run)as(top&arrays&P&A&Span&Origin&New&Rows&Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(YDc t top owns _ _(fun r=>proj1(middle_members pre post(Yd7 dst arrays)r))Rows).
Qed.
End QBC.
Module Qaws.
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
Import QDG Qat Qa9 Qau Qae Qa0 Qdq QbE QaT Qbm QZ QQ QG QJ Qaf Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QcC QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaD QLc Qawl QcF QcC Qb3.
Theorem YeGT {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->reached QG.entry_call initial union_body s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ forall b len x,owns b len ->YD b len x ->memory t x=memory s x.
Proof.
intros owns M At(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin Tin Width D S ArgD ArgS Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybv s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
destruct(Ybv s tx _ _ tr Tx Tin)as(before&source&after&Fresh& ((_&Sptr) &Sw&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
rewrite Eq in Gr,ND.
destruct(YeGA s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Yba s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
destruct(YeGS initial s t hp owns pre target tail source ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)ND Bounds Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YeGJ s t ret(YN _ _(proj1 M)_ _ At)Run)as Gl.
exists top,(pre++Yd7 target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(YYc t bs _ pre target post arrays);rewrite<-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[left;left;left;left;auto|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[left;left;right;auto|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[left;right;auto|unfold YD;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:((pre++Yd7 target arrays::post)++fresh)++warm=pre++Yd7 target arrays::tail)by(unfold tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qaws.
Module Qawt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat Qa9 Qau Qld QeB Qmu QdO Q78 QiL QEf Qag QQ QG QT QJ QU Qae Qad Qac.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import Qawp Q2U QaJ.
Theorem YeGU {F}(initial s t:state 64 F)hp owns dst rows src directory segments records zones rv:mapped initial ->reached QG.entry_call initial body s ->Ya s(strlit "src")(Yo src) ->Ya s(strlit "dst")(Yo dst) ->List.In src rows ->Yaw src=Yaw dst ->(forall q,List.In q rows ->Yo dst<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcW s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->YaB s hp dst ->Ydn s hp owns(dst::rows) -> (forall r,List.In r(dst::rows) ->YvK segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=YxX segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YcW t top directory more records zones/\YpJ hp segments records zones more records zones/\ YaB t top(Yd7 dst arrays) /\Ydn t top owns(Yd7 dst arrays::rows) /\ (forall r,List.In r(Yd7 dst arrays::rows) ->YvK more records zones r) /\ (forall b len a,YeW s hp directory segments records zones b len ->YD b len a ->memory t a=memory s a) /\ (forall b len a,Yop owns rows b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M At ArgS ArgD Peer Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=YeW s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Ydn s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YDN s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Yon s hp directory segments records zones Dir b len Piece)]. }
destruct(YeGR initial s hp protected dst rows src M At ArgS ArgD Peer Width ND Fit t rv(proj1 Dir)Align Limit Strong WithDirectory Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=YxX segments hp top).
assert(Shape:more=segments \/(more=YqW segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,YxX;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YqC s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yao _ _(proj1 union_preserves_directory_name)(body,s)(proj1 Ms) (proj2 union_preserves_directory_name)_ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(Y2R s t hp top directory segments records zones dst(Yd7 dst arrays)Dir(Sep dst(or_introl eq_refl))NewStrong eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qawt.
Module QJq.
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
Import QDG Qat Qa9 Qau Qae Qc2 QbO Qa0 Qbi Qdq QbE QaT Qbm Qzz Qcx QZ QQ QG QJ Qaf Qab QU QT Qag QpZ.
Open Scope N_scope.
Import Qawp Qkv Qmu QiL Q78 Qgq QdO Qb5 QcC QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Example union_preserves_builder_index:forallb(Qag.entry_ok(Yag false)YeGI)(functions guestAst)=true/\ keeps_key(Yag false)YeGI union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeGV {F}(initial s t:state 64 F)hp bs pl rows n bo arr tx log builder buf br tr dst src ret directory segments records zones:let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in mapped initial ->reached QG.entry_call initial union_body s ->Ya6 s bs pl rows n bo arr tx log builder ->YcW s hp directory segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->Yrl s bs pl rows n bo arr tx log builder buf segments records zones ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->exists top more,w2n hp<=w2n top/\YpJ hp segments records zones more records zones/\ YcW t top directory more records zones/\ Ya6 t bs pl rows n bo arr tx log builder/\ Ymp t top bs pl rows n bo arr tx log builder more records zones/\ Yrl t bs pl rows n bo arr tx log builder buf more records zones/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
Proof.
intros owns M At(h&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)Dir(bx&by_&BR&TR&GR&SX)IX Bin Tin Sizes D S Dst Src Run.
pose proof(proj1 Dir)as H';unfold Yn in H,H';rewrite H' in H;injection H as<-.
destruct(Yrs s hp hp bs tx _ _ old fresh bx by_ owns owns Block Tx Group BR TR GR)as(<- & <-).
destruct(IX hp old fresh H' Block Tx Group)as(index&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog).
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Yeq s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|IndexPart]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))IndexPart)as Away.
unfold YU in Away|-*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybv s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybv s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in WithIndex,Unique,SX.
destruct(YeGL initial s t hp extended pre item(post++fresh)other directory segments records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Unique ExtBounds Dir Al Limit WithIndex SX Run)as(stop&arrays&Ptr&Align&Span&FinalDir&Growth&WideGroup&Sep&Keep).
set(more:=YxX segments hp stop)in*.
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
{ intros b len a R W;exact(Keep b len a(or_introl(or_introl R))W). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
pose proof(YeGJ s t ret Code Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c K;apply(W bs 80 c);[left;left;auto|exact K]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c K;apply(W tx 72 c);[right;auto|exact K]]. }
pose proof(Ycyd pre item(post++fresh)arrays)as Same;rewrite<-ListEq in Same.
destruct(Ycye old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
assert(B':List.Forall2(YaU t bs)(block_rows++[YaL])old').
{ refine(Ycyf t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity]. }
assert(T':List.Forall2(YaU t tx)tx_rows fresh').
{ refine(Ycyf t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
rewrite NewList in WideGroup,Sep.
assert(Group':Yeq t stop owns(old'++fresh')).
{ split;[|exact(proj2 WideGroup)].
intros r I;destruct(proj1 WideGroup r I)as(Ready&Away).
exact(conj Ready(fun b len p bytes O R=>Away b len p bytes(or_introl O)R)). }
assert(ND:List.NoDup(map Yo(old'++fresh'))).
{ rewrite<-NewList,map_app;rewrite map_app in Unique;exact Unique. }
assert(Active:Ya6 t bs pl rows n bo arr tx log builder).
{ exists stop,old',fresh';split;[exact Ptr|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B'|split;[exact T'|split;[exact ND|split;[exact Group'|]]]].
intros b len R;specialize(Bounds b len R);lia. }
assert(IndexReady':YaB t stop index).
{ destruct IndexReady as(Lo&Width&Wide&Live);split;[exact Lo|split;[exact Width|split;[exact Wide|]]].
refine(Ygu s t hp stop _ _ _(table_lanes index)_ Live(proj1 Span)Width eq_refl Dom Byte _).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(IndexName':FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo index))).
{ rewrite(Yao _ _(proj1 union_preserves_builder_index)(union_body,s)Code(proj2 union_preserves_builder_index)_ _ Run).
exact IndexName. }
exists stop,more;split;[exact(proj1 Span)|split;[exact Growth|split;[exact FinalDir|split;[exact Active|split]]]].
- exists old',fresh';exact(conj B'(conj T'(conj Group' Sep))).
- split;[|exact W].
intros top xs ys Ht Bx Tx' Gx;unfold Yn in Ht,Ptr;rewrite Ptr in Ht;injection Ht as<-.
destruct(Yrs t stop stop bs tx _ _ old' fresh' xs ys owns owns B' T' Group' Bx Tx' Gx)as(<- & <-).
exists index;split;[exact IndexName'|split;[exact IndexWidth|split;[exact IndexOrder|split;[exact IndexReady'|split;[|split;[exact IndexBuf|]]]]]].
+intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
*exact(IndexApart b len p bytes(or_introl Prefix)Part).
*exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
*pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R)as A.
unfold YU in*;tauto.
+exact(Y2R s t hp stop directory segments records zones index index Dir IndexCatalog IndexReady' eq_refl(or_introl eq_refl)).
Qed.
End QJq.
Module Qawu.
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
Import QDG QhP Qat Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qdq QbE QaT Qbm QZ QQ QG QJ Qaf Qab QU QT Qag QpZ.
Open Scope N_scope.
Import Qkv Qmu Q78 QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qawt QBC QaR QaJ QaD QLc Qb3 QJq QlO QqA QeX Qe2.
Theorem YeGW {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->reached QG.entry_call initial union_body s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->YAv t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet).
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
set(more:=YxX parts hp top)in*.
set(new:=Yd7 item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YDc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl O))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YYc t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(Yao _ _(proj1 union_preserves_builder_index)(union_body,s)(YN _ _(proj1 M)_ _ At)(proj2 union_preserves_builder_index)_ _ Run);exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y2R s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[intros b len Q;apply DirGap;exact(YxF s t hp top directory parts more records zones Dir(fun p k V x C=>ReadCells p k x V C)b len Q)|exact IndexGap].
Qed.
End Qawu.
Module QVv.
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
Import QDG Qat Qa9 Qau QaL Qaa Qc2 QbO Qa0 Qdq QbE QaT Qbm Qcx QZ QQ QG QJ Qaf Qab QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QGd QUI QV6.
Lemma YeGX off:List.In off[24;8;40;16;48] ->exists br tr,List.In br block_rows/\List.In tr tx_rows/\record_offset br=off/\record_offset tr=off/\record_key_size br=record_key_size tr.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exists(Build_record_table 24 52 56 128),(Build_record_table 24 52 56 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 8 20 24 128),(Build_record_table 8 20 24 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 40 52 56 32),(Build_record_table 40 52 56 8);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 16 20 24 128),(Build_record_table 16 20 24 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 48 32 32 32),(Build_record_table 48 32 32 8);cbn[block_rows tx_rows List.In];tauto.
Qed.
Theorem YeGY {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder cell storage off:mapped initial ->reached QG.entry_call initial(YNB off)s ->List.In off[24;8;40;16;48] ->Ya6 s bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->Yan s tx 32 storage ->Yl s storage 24=Word(n2w 0) ->evaluate(YNB off,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\Yan t tx 32 storage/\ Yl t storage 24=Word(n2w 0) /\memory t cell=memory s cell.
Proof.
intros M At In G Front Prior Storage Zero Run.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeGX off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaL]))by(apply in_or_app;auto).
destruct(Ybv s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybv s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQW s t off bs tx(Yo source)(Yo target)(YN _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yl en bs(record_offset br)=Word(Yo target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yo target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yo source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yo source));rewrite Entry,To;exact(proj2 SS)).
destruct(YeGK initial en end_ bs pl rows n bo arr tx log builder br tr _ _ val M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width De Se Dst Src Body)as(New&Words&Counts).
assert(Prefix:YdP(YbE bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbE;right;right;right;right;right;auto).
assert(Old:Yl en tx 32=Word storage)by(change(Yl(Yj en)tx 32=Word storage);rewrite Entry;exact(proj2 Storage)).
split;[change(Ya6(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Storage)|].
change(Yl(Yj t)tx 32=Word storage);rewrite Exit;unfold Yl;change(memory end_(tx+n2w 32)%w=Word storage).
rewrite(Words tx 72);[exact Old|right;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split.
+change(Yl(Yj t)storage 24=Word(n2w 0));rewrite Exit;change(Yl end_ storage 24=Word(n2w 0)).
rewrite(Counts 32 storage ltac:(vm_compute;tauto)Old);change(Yl(Yj en)storage 24=Word(n2w 0));rewrite Entry;exact Zero.
+change(memory(Yj t)cell=memory(Yj s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QVv.
Module Qawv.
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
Import QDG Qat Qa9 QbO Qa0 Qdq QbE QaT Qbm QZ QQ QG QJ Qaf Qab QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 Qaws Qawu Qawn QVv QUI QfA.
Theorem YeGZ {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(YNB off)s ->List.In off[24;8;40;16;48] ->Inv s ->evaluate(YNB off,s)=(None,t) ->Inv t/\forall a,Yf6 pl bo a ->memory t a=memory s a.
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
destruct(YeGT initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body)as(Gt&Keep).
pose proof(YeGW initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body)as Ct.
split;[exact(Y7J end_ t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Exit(conj Gt Ct))|].
assert(P:YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Fld;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
apply(YeFY en end_ bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Fld].
intros b len x R W;exact(Keep b len x(or_introl(or_introl(or_introl R)))W).
Qed.
End Qawv.
Module Qaww.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qki QKV QdG Qvg QsX Qab Qef QJ Qaf QN QT SiteTracker Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation builder:=(Yh guestFn_update_builder_from_tx).
Definition scan_readers:=map strlit["htab_item";"htab_get";"memeq";"u256_eq"].
Definition YeGa:=map strlit["htab_new";"htab_set";"htab_union_into"].
Definition YeGb updates f:=Ysy scan_readers f||Ysy updates f.
Lemma YeGc {F} root(s:state 64 F)P updates:code s=Yi ->YlE root s P(Ysy updates) ->YlE root s P(YeGb updates).
Proof.
intros C U site x f args cmd ls rt Here Call Allowed Entry z v Run Prev.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(U site x f args cmd ls rt Here Call Writer Entry z v Run Prev)].
refine(Ydrw root s P(Ysy scan_readers)site x f args cmd ls rt C _ Here Call Reader Entry z v Run Prev).
intros fn vs body loc shape Read Lookup en fin rv At Ev Live.
unfold Ysy in Read;apply existsb_exists in Read as(name&In&Eq);apply bool_decide_spec in Eq;subst fn.
assert(Fm:Yj fin=Yj en);[|rewrite Fm;exact Live].
destruct In as[<-|[<-|[<-|[<-|[]]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YFJ(Yh guestFn_htab_item)eq_refl en fin _(YN _ _ C _ _ At)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_htab_get);exact(Ysl en fin _(YN _ _ C _ _ At)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(YVr en fin _(YN _ _ C _ _ At)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YFJ(Yh guestFn_u256_eq)eq_refl en fin _(YN _ _ C _ _ At)Ev).
Qed.
End Qaww.
Module Qawx.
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
Import QDG Qat Qa9 Qau Qae QbO Qa0 Qdq QaT Qbm QQ QJ Qab QU QT Qag QpZ.
Open Scope N_scope.
Import Qkv QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD QLc Qb3 Qaws Qawu Qawn QVv QUI QfA Qbh QaEj Qcq Qawm QqA Qag Qfn Qab.
Lemma YeGd:forallb(fun key=>forallb(entry_ok key YVF)(functions guestAst) &&keeps_key key YVF(Yh guestFn_htab_new)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeGe {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped s ->w2n msg+176<=w2n packet ->Inv s ->Ya s(strlit "key_len")(n2w 32) ->Ya s(strlit "cap")(n2w 8) ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->Inv t/\forall a,Yf6 pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv M Gap[Groups Catalog]K C Run.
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
assert(Own:owns packet bytes)by(right;auto).
split.
- split.
+refine(YeDq s t bs tx msg fence first hp top owns packet bytes Groups H End Al ltac:(lia)Gap Own _ _ Dom Byte _);try(apply Names;cbn[List.In];tauto);intros;apply Keep;assumption.
+refine(YeDr s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes M Catalog H End ltac:(lia)Groups Own Gap _ _ Dom Byte _);try(apply Names;cbn[List.In];tauto);intros;apply Keep;assumption.
- assert(P:YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Field;apply(YeFY s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R W;apply Keep;pose proof(Bounds b len(or_introl(or_introl(or_introl R))));unfold YD in W;lia.
Qed.
End Qawx.
Module Qawy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEH QlO QfA Qab QG QT QN QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QKV Qas.
Import SiteTracker QdG Qaq Qki.
Definition YeGf {F} root(start:state 64 F) (Post:state 64 F->Prop)pl bo updates:=forall site caller f args body ls rt z v,lreach root start site caller ->YJ site f args ->Ysy updates f=true ->entry_call caller f args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->Post caller ->Post z/\forall a,Yf6 pl bo a ->memory z a=memory caller a.
Lemma YeGg {F} root(start orig:state 64 F)Post pl bo updates: (forall x y,Yj y=Yj x ->Post x ->Post y) ->YeGf root start Post pl bo updates ->YlE root start(fun st=>Post st/\forall a,Yf6 pl bo a ->memory st a=memory orig a)(Ysy updates).
Proof.
intros Frame W site caller f args body ls rt At Call Allowed Entry z v Run(Layout&Old).
destruct(W site caller f args body ls rt z v At Call Allowed Entry Run(Frame(Yj caller)caller eq_refl Layout))as(Next&Keep).
split;[exact(Frame z(Yj z)eq_refl Next)|intros a Field;exact(eq_trans(Keep a Field)(Old a Field))].
Qed.
End Qawy.
Module QKz.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qat Qek QoC QmI Qa9 QJ Qab QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qawr QaJ Q2U QBC QaL Qe6.
Definition YiB {F}(s:state 64 F)tab key:Prop:=exists i count keys stride ord leaf,Yan s tab 24 count/\w2n i<w2n count/\ Yan s tab 32 keys/\Yan s tab 8 stride/\Yan s tab 48 ord/\ memory s(Yf8 ord i)=Word leaf/\key=(keys+leaf*stride)%w.
Lemma YeGh {F}(s:state 64 F)hp r key:Ybl s hp r ->YiB s(Yo r)key ->Ycg(Yaw r)(YV r)key.
Proof.
intros R(i&count&keys&stride&ord&leaf& (_&C) &I& (_&K) & (_&S) & (_&O) &L& ->).
destruct(YeGO s hp r R s eq_refl(fun _ _ _ _ _=>eq_refl))as(c& (_&C') &Rows).
rewrite C in C';injection C' as<-.
destruct(Rows i I)as(ks&st&ord' &leaf' & (_&K') & (_&S') & (_&O') &L' &Q).
rewrite K in K';injection K' as<-;rewrite S in S';injection S' as<-;rewrite O in O';injection O' as<-.
rewrite L in L';injection L' as<-;exact Q.
Qed.
Lemma YeGi {F}(s:state 64 F)hp(owns:word 64->N->Prop)peers dst src key:Ybl s hp src ->List.In src peers ->Yaw src=Yaw dst ->YiB s(Yo src)key ->Ycg(Yaw dst)(Yop owns peers)key.
Proof.
intros R I<- Row;destruct(YeGh s hp src key R Row)as(Fit&Q).
split;[exact Fit|intros a X;destruct(Q a X)as(b&n&Seg&Cell);exists b,n;split;[right;exists src;auto|exact Cell]].
Qed.
End QKz.
Module Qawz.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qat Qek QoC QmI Qa9 QJ Qab QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaJ Q2U QBC QaL QZ Qe6 QKz.
Import lemmas.
Import Qbh Qaa.
Lemma YeGj {F}(s t:state 64 F)hp r key:Ybl s hp r ->YiB s(Yo r)key ->memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YiB t(Yo r)key.
Proof.
intros(Base&Width&Wide&Rep)(i&count&keys&stride&ord&j&C&I&K&S&O&L& ->)Dom Keep.
pose proof(YcE s hp _ _ _ _ Rep Base Wide(Yo r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Head).
destruct Rep as(Min&Ak&An&Ao&End&pos&next&live&slots&Lay&_).
destruct Lay as((_&_&_) &_&_&Pc&_&_&_&_&_&Count&Ord).
pose proof(proj2 Count)as Count';rewrite(proj2 C)in Count';injection Count' as<-.
pose proof(proj2 Ord)as Ord';rewrite(proj2 O)in Ord';injection Ord' as Eq.
assert(Slot:forall off v,off<=48 ->Yan s(Yo r)off v ->Yan t(Yo r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yl;rewrite Keep;[exact V|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
exists i,count,keys,stride,ord,j;split;[exact(Slot 24 _ ltac:(lia)C)|split;[exact I|split;[exact(Slot 32 _ ltac:(lia)K)|split;[exact(Slot 8 _ ltac:(lia)S)|split;[exact(Slot 48 _ ltac:(lia)O)|split;[|reflexivity]]]]]].
rewrite Keep;[exact L|]. unfold Yf8;rewrite Eq,<-(n2w_w2n i)at 1;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import panProps.
End Qawz.
Module Qax0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEH QlO QfA Qab QT QN QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QKV Qas.
Import SiteTracker.
Import extra.
Import panLang.
Lemma YeGk(table:fmap funname(list(varname*shape)*(prog 64*shape)))f p body(ls:fmap varname(v 64))rt:FLOOKUP table f=Some([(strlit "key_len",One);(strlit "cap",One)],(p,One)) ->lookup_code table f[ValWord(n2w 32);ValWord(n2w 8)]=Some(body,(ls,rt)) ->body=p/\FLOOKUP ls(strlit "key_len")=Some(ValWord(n2w 32)) /\FLOOKUP ls(strlit "cap")=Some(ValWord(n2w 8)).
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_&&_)%bool;[|discriminate].
intros[= -> <- _];split;[reflexivity|split];vm_compute;reflexivity.
Qed.
End Qax0.
Module Qax1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEH QaJ Qae QlO QfA Qab QQ QT QN QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QKV Qas.
Import SiteTracker.
Import extra.
Import panLang.
Import QaEj QKz Qawz Qax0 Qbj QaJ Qad.
Definition YRh:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Lemma YeGl {F}(s t:state 64 F)hp r key:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ybl s hp r ->YiB s(Yo r)key ->evaluate(YRh,s)=(None,t) ->YiB t(Yo r)key/\(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\forall name,name<>strlit "binner" ->FLOOKUP(locals t)name=FLOOKUP(locals s)name.
Proof.
intros M H Fit R Key Run.
destruct(Ydh s t(Some(strlit "binner"))_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeGk _ _ _ _ _ _ D Lookup)as(-> &_).
split.
- change(YiB(Yj t)(Yo r)key);rewrite Frame.
apply(YeGj s mid hp r key R Key(proj1(evaluate_invariants _ _ _ _ Body)));exact(Ybo2(set_locals ls(dec_clock s))mid hp rv M H Fit Body).
- split;[intros a Bound;change(memory(Yj t)a=memory s a);rewrite Frame;exact(Ybo2(set_locals ls(dec_clock s))mid hp rv M H Fit Body a Bound)|].
intros name Ne;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qax1.
Module Qax2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaJ Qae QlO Qab QQ QT QN QJ QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qas.
Import SiteTracker Qaq.
Import extra.
Import panLang.
Import QKz QaJ Qad Qax1 Qe0 QZ Qaa.
Definition YeGm:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Lemma YeGn {F}(s t:state 64 F)site args:lreach(Seq YRh YeGm)s site t ->YJ site(strlit "htab_set")args ->evaluate(YRh,s)=(None,t).
Proof.
intros R Call;destruct(lreach_first _ _ _ _ R)as[(EQ&_)|(q&u&E&Tail)];[subst site;contradiction|].
inversion E;subst.
- destruct(lreach_first _ _ _ _ Tail)as[(EQ&_)|(q1&u1&Step&_)];[subst site;destruct Call as[Bad _];discriminate Bad|inversion Step].
- destruct(lreach_first _ _ _ _ Tail)as[(_&Eq)|(q1&u1&Step&_)];[subst;assumption|inversion Step].
Qed.
Theorem YeGo {F}(s t:state 64 F)hp r key value bs tx dst site args:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ybl s hp r ->w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->Yl s bs 32=Word dst ->Yl s tx 32=Word(Yo r) ->Ya s(strlit "bouter")dst ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) ->YiB s(Yo r)key ->lreach(Seq YRh YeGm)s site t ->YJ site(strlit "htab_set")args ->Ya t(strlit "bouter")dst/\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\ Yl t bs 32=Word dst/\Yl t tx 32=Word(Yo r) /\YiB t(Yo r)key.
Proof.
intros M H Fit R B T D S Bind Item Key At Call.
destruct(YeGl s t hp r key M H Fit R Key(YeGn s t site args At Call))as(Row&Keep&Loc).
split;[unfold Ya;rewrite Loc by discriminate;exact Bind|split;[rewrite Loc by discriminate;exact Item|]].
split;[unfold Yl;rewrite Keep;[exact D|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[unfold Yl;rewrite Keep;[exact S|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|exact Row].
Qed.
End Qax2.
Module Qax3.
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
Import Qawq QaJ Q2U QBC QcH.
Theorem YeGp {F}(s t:state 64 F)hp owns pre dst post key value rv:mapped s ->Ya s(strlit "t")(Yo dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.NoDup(map Yo(pre++dst::post)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall x,YcI key(Yaw dst)x ->exists b len,Yop owns(pre++post)b len/\YD b len x) ->w2n key+Yaw dst<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaB s hp dst ->Ydn s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (Yd7 dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\ YaB t top(Yd7 dst arrays) /\Ydn t top owns(pre++Yd7 dst arrays::post) /\ forall b len x,Yop owns(pre++post)b len ->YD b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query Fit H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yo dst<>Yo q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo pre)(map Yo post)(Yo dst)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YDc s hp owns _(dst::pre++post) (fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(YeGM s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)as(top&arrays&P&A&Span&Origin&New&Rows&Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(YDc t top owns _ _(fun r=>proj1(middle_members pre post(Yd7 dst arrays)r))Rows).
Qed.
End Qax3.
Module QPc.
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
Import Qcq Qbi QbV Qa9 Qat QaJ Qbh QgR Qbj Qad QT QU QQ QN Qha QaEj Qab QaT QJ Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qag Qfn.
Lemma YeGq:forallb(fun key=>forallb(entry_ok key YVF)(functions guestAst) &&keeps_key key YVF(Yh guestFn_htab_new))[strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeGr name:prog 64:=Call(Some(Some(Local,name),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Theorem YeGs {F}(s t:state 64 F)name hp owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->Ydn s hp owns peers ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->evaluate(YeGr name,s)=(None,t) -> (forall k,k<>name ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ (forall k,List.In k[strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall x,w2n x+8<=w2n hp ->memory t x=memory s x) /\ exists top dst,Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Ya t name hp/\Yo dst=hp/\Yaw dst=32/\table_stride dst=32/\ YaB t top dst/\(forall r,List.In r peers ->Yo r<>hp) /\ Ydn t top owns(dst::peers).
Proof.
intros M H Base Fit Al G Bounds Run.
destruct(Ydh s t(Some name)_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
destruct(Y6v en mid hp 32 32 4 rv M H Base Fit Al ltac:(vm_compute;reflexivity)eq_refl eq_refl Body)as(-> &top&New).
assert(After:Yzs t hp top 32 32)by(change(Yzs(Yj t)hp top 32 32);rewrite Frame;exact New).
destruct After as(Ptr&A&Span&Empty).
set(spec:=Build_record_table 0 32 32 8).
destruct(YcmB t hp top spec Base ltac:(unfold spec,YP3;vm_compute;intuition congruence)Empty)as(dst&Addr&Size&Stride&Ready).
assert(Older:forall r,List.In r peers ->forall b n,YV r b n ->w2n b+n<=w2n hp).
{ intros r In b n Seg;destruct(proj1(proj1 G r In))as(L&W&Wide&Rep);exact(proj2(proj2(YcE s hp _ _ _ _ Rep L Wide b n Seg))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Old:Ydn t top owns peers).
{ apply(YlZ s t hp top owns peers G ltac:(lia)Dom Byte);intros r b n a I Seg Cell.
change(memory(Yj t)a=memory s a);rewrite Frame;apply(Ybo2 en mid hp _ M H Fit Body).
pose proof(Older r I b n Seg);unfold YD in Cell;lia. }
split;[intros k Ne;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split.
{ intros k I;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)YeGq k I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yao _ _ Closed(_,en)(proj1 M)Checked _ _ Body). }
split;[intros x Cell;change(memory(Yj t)x=memory s x);rewrite Frame;exact(Ybo2 en mid hp _ M H Fit Body x Cell)|].
exists top,dst;refine(conj Ptr(conj A(conj Span(conj _(conj Addr(conj Size(conj Stride(conj Ready(conj _ _))))))))).
- unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros r In Eq;pose proof(Older r In(Yo r)88(or_introl(conj eq_refl eq_refl)))as End;rewrite Eq in End;lia.
- split.
+intros r[<-|In];[|exact(proj1 Old r In)]. split.
*destruct Ready as(L&W&Wide&Rep);exact(conj L(conj W(conj Wide(YL9 _ _ _ _ _ _ Rep)))).
*intros b n c k Owned Seg;pose proof(Ydw t top dst c k Ready Seg)as Bound;rewrite Addr in Bound;specialize(Bounds b n Owned);left;lia.
+intros r q[<-|Ir] [<-|Iq]Ne;try contradiction;[| |exact(proj2 Old r q Ir Iq Ne)].
*intros b n c k S Q;pose proof(Older q Iq b n S);pose proof(Ydw t top dst c k Ready Q)as Bound;rewrite Addr in Bound;left;lia.
*intros b n c k S Q;pose proof(Older r Ir c k Q);pose proof(Ydw t top dst b n Ready S)as Bound;rewrite Addr in Bound;right;lia.
Qed.
End QPc.
Module Qax4.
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
Import Qax1 Qa9 Qat QaJ Qad QT QU QQ QN Qha Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QPc.
Theorem YeGt {F}(s t:state 64 F)hp owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->Ydn s hp owns peers ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->evaluate(YRh,s)=(None,t) ->exists top dst,Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Ya t(strlit "binner")hp/\Yo dst=hp/\Yaw dst=32/\table_stride dst=32/\ YaB t top dst/\(forall r,List.In r peers ->Yo r<>hp) /\ Ydn t top owns(dst::peers).
Proof. intros M H B Fit A Gr Bounds Run;exact(proj2(proj2(proj2(YeGs s t(strlit "binner")hp owns peers M H B Fit A Gr Bounds Run)))). Qed.
End Qax4.
Module Qax5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlO Qab QG QT QN QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qas.
Import SiteTracker Qaq.
Import extra.
Import panLang.
Import QeS Qax1 Qax2 Qvg Qef Qe0.
Definition miss_arm:prog 64:=Seq YRh YeGm.
Definition Y7H:prog 64:=Dec(strlit "binner")One(panLang.Const(n2w 0)) (Seq(If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))))) (Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])).
Definition YHK:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get") [Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]Y7H.
Lemma YeGu {F}(s t:state 64 F)site args:code s=Yi ->lreach YHK s site t ->YJ site(strlit "htab_set")args ->exists mid,Yj mid=Yj s/\ (forall k,k<>strlit "m" ->k<>strlit "binner" ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k) /\ lreach miss_arm mid site t.
Proof.
intros C At Call;unfold YHK in At.
destruct(lreach_first _ _ _ _ At)as[(EQ&_)|(q&u&E&Tail)];[subst site;destruct Call as[Bad _];discriminate Bad|].
inversion E;subst.
match goal with H:QJ.entry_call s _ _ _ _ _|-_=>destruct H as(vs&Args&Lookup&Tick)end.
rewrite C in Lookup;lookup_merge_table_body Lookup(Yh guestFn_htab_get).
match goal with B:evaluate(Yh guestFn_htab_get,?en)=(Some(panSem.Return _),?z)|-_=>pose proof(Ysl en z _ C B)as Frame end.
unfold Y7H in Tail;destruct(lreach_first _ _ _ _ Tail)as[(EQ&_)|(q&d&Edge&From)];[subst site;contradiction|].
inversion Edge;subst.
destruct(lreach_first _ _ _ _ From)as[(EQ&_)|(q&w&Branch&Last)];[subst site;contradiction|].
inversion Branch;subst.
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Last Call)as Bad;change(List.In args[])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Last)as[(EQ&_)|(q&v&Step&End)];[subst site;contradiction|].
inversion Step;subst;destruct(negb _)in End.
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ End Call)as Bad;change(List.In args[])in Bad;exact Bad. }
lazymatch type of End with lreach _ ?mid _ _=>exists mid end;split;[exact Frame|split;[|exact End]].
intros k N1 N2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qax5.
Module Qax6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaJ Qae QlO Qab QQ QT QN QJ QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qas.
Import SiteTracker Qaq.
Import extra.
Import panLang.
Import QKz QaJ Qad Qe0 QZ Qax5 Qax2 Qpl.
Lemma YeGv {F}(s t:state 64 F)hp r:Yj t=Yj s ->Ybl s hp r ->Ybl t hp r.
Proof.
intros Frame(Base&Width&Wide&Rep);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame));intros b n cell Seg W;exact(f_equal(fun m=>m cell)(f_equal(@memory 64 F)Frame)).
Qed.
Theorem YeGw {F}(s t:state 64 F)hp r key value bs tx dst site args:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ybl s hp r ->w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->Yl s bs 32=Word dst ->Yl s tx 32=Word(Yo r) ->Ya s(strlit "bouter")dst ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) ->YiB s(Yo r)key ->lreach YHK s site t ->YJ site(strlit "htab_set")args ->Ya t(strlit "bouter")dst/\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\ Yl t bs 32=Word dst/\Yl t tx 32=Word(Yo r) /\YiB t(Yo r)key.
Proof.
intros M H Fit R B T D S Bind Item Key At Call.
destruct(YeGu s t site args(proj1 M)At Call)as(mid&Frame&Loc&Reach).
assert(Mm:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact M).
assert(Hm:Yn mid hp)by(change(Yn(Yj mid)hp);rewrite Frame;exact H).
assert(Dm:Yl mid bs 32=Word dst)by(change(Yl(Yj mid)bs 32=Word dst);rewrite Frame;exact D).
assert(Sm:Yl mid tx 32=Word(Yo r))by(change(Yl(Yj mid)tx 32=Word(Yo r));rewrite Frame;exact S).
assert(Row:YiB mid(Yo r)key)by(change(YiB(Yj mid)(Yo r)key);rewrite Frame;exact Key).
refine(YeGo mid t hp r key value bs tx dst site args Mm Hm Fit(YeGv s mid hp r Frame R)B T Dm Sm _ _ Row Reach Call).
all:unfold Ya in*;rewrite Loc by discriminate;assumption.
Qed.
End Qax6.
Module Qax7.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qat Qek QoC QmI Qa9 QJ Qab QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q2U QBC QKz.
Lemma YeGx {F}(s:state 64 F)tab P:Yble s tab P ->Yble s tab(YiB s tab).
Proof.
intros(c&C&Rows);exists c;split;[exact C|intros i I].
destruct(Rows i I)as(ks&str&ord&j&K&S&O&L&_).
exists ks,str,ord,j;split;[exact K|split;[exact S|split;[exact O|split;[exact L|]]]].
exists i,c,ks,str,ord,j;auto 8.
Qed.
End Qax7.
Module Qax8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEH QlO QfA Qab QG QT QN QJ QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QKV Qas.
Import SiteTracker Qaq.
Import extra.
Import panLang.
Import QeS Qef Qe0.
Import Qax5 QoC Q86 QaDz QbX.
Import list.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Definition YeGy:exp 64:=Cmp asm.NotEqual(RField 0(Var Local(strlit "s")))(panLang.Const(n2w 0)).
Definition YeGz:prog 64:=Seq(If YeGy YHK Skip) (Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])).
Definition YS6:prog 64:=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item") [Var Local(strlit "outer");Var Local(strlit "i")]YeGz.
Lemma YeH0 {F}(x:state 64 F)body ls rt:code x=Yi ->QJ.entry_call x(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]body ls rt ->body=item_body/\exists aw i,Ya x(strlit "outer")aw/\FLOOKUP ls(strlit "t")=Some(ValWord aw) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "outer"))as[a|]eqn:A in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)(strlit "i"))as[i|]eqn:I in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(YfI a(eq_sym H))as[aw ->]end.
match goal with H:snd(_,One)=shape_of i|- _=>destruct(YfI i(eq_sym H))as[ord ->]end.
split;[reflexivity|exists aw,ord;exact(conj A(conj eq_refl eq_refl))].
Qed.
Lemma YeH1 {F}(s t:state 64 F)site args:lreach YeGz s site t ->YJ site(strlit "htab_set")args -> (exists w,eval s YeGy=Some(ValWord w) /\w<>n2w 0) /\lreach YHK s site t.
Proof.
intros R Call;unfold YeGz in R.
destruct(lreach_first _ _ _ _ R)as[(EQ&_)|(q&u&E&Tail)];[subst site;contradiction|].
inversion E;subst.
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Tail Call)as Bad;change(List.In args[])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Tail)as[(EQ&_)|(q&v&Step&End)];[subst site;contradiction|].
inversion Step;subst;destruct(bool_decide(w=n2w 0))eqn:B in End;cbn[negb]in End.
- exfalso;pose proof(Ygi _ _ _ _ _ _ End Call)as Bad;change(List.In args[])in Bad;exact Bad.
- split;[exists w;split;[assumption|intro Eq;unfold bool_decide in B;destruct(decide _);congruence]|exact End].
Qed.
End Qax8.
Module Qax9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlO Qab QT QN QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qas.
Import SiteTracker Qaq.
Import extra.
Import panLang.
Import QeS Qef Qe0.
Import Qax5 QoC Q86 QaDz QbX.
Import list.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Qax8 Qa9.
Lemma YeH2 {F}(s t:state 64 F)site args:lreach YeGz s site t ->YJ site(strlit "htab_union_into")args -> (exists w,eval s YeGy=Some(ValWord w) /\w<>n2w 0) /\lreach YHK s site t.
Proof.
intros R Call;unfold YeGz in R.
destruct(lreach_first _ _ _ _ R)as[(EQ&_)|(q&u&E&Tail)];[subst site;contradiction|].
inversion E;subst.
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Tail Call)as Bad;change(List.In args[])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Tail)as[(EQ&_)|(q&v&Step&End)];[subst site;contradiction|].
inversion Step;subst;destruct(bool_decide(w=n2w 0))eqn:B in End;cbn[negb]in End.
- exfalso;pose proof(Ygi _ _ _ _ _ _ End Call)as Bad;change(List.In args[])in Bad;exact Bad.
- split;[exists w;split;[assumption|intro Eq;unfold bool_decide in B;destruct(decide _);congruence]|exact End].
Qed.
End Qax9.
Module QaxA.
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
Import Qa9 Qat QaL QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import Qe6 Qfg.
Definition YYY {F}(s:state 64 F)r sources:=forall i count leaf v,Yan s(Yo r)24 count ->w2n i<w2n count ->memory s(Yf8(array_order(table_arrays_at r))i)=Word leaf ->memory s(Yb6(array_nodes(table_arrays_at r))leaf(n2w 8))=Word v ->exists src,List.In src sources/\Yo src=v/\Yaw src=32.
End QaxA.
Module QHq.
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
Import Qa9 Qat QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Definition YeH3:prog 64:=Call(Some(None,None))(strlit "jset")[Var Local(strlit "outer");Var Local(strlit "addr");Var Local(strlit "inner")].
Definition YeH4:prog 64:=Call(Some(Some(Local,strlit "inner"),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition Yq6:=Seq YeH4 YeH3.
End QHq.
Module QaxB.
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
Import QT QU QN Qax QBQ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qad QN QT Qa7 QaZ Qap Qbe QgI QeE Qfg QaL QdQ QdH QUG QaB7 Qiy Q6U QabK Qvz Qbg QqF.
  Theorem YeH5 {F}(s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab free next cap stride ->free<>n2w 0 ->YkV s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(Yb6 nodes free(n2w 8))=value.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
rewrite Y1G in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbZA entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz&Changed).
destruct(YbWa entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply YdI in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdN pre tab keys nodes order pos size stride cap).
{ unfold YdN;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(Y1N pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
exact(Ybml pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail).
Qed.
  Theorem YeH6 {F}(s t:state 64 F)tab free successor next size stride keys nodes order pos cap(w:word 64)ret owns:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Ydd s tab free next cap stride ->free<>n2w 0 ->YkV s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->w2n next<=cap+1 ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Yvv s nodes(n2w(size*8))next owns ->Yvv t nodes(n2w(size*8))next owns.
Proof.
intros M T V Own Head Nonzero Link Ix P Nx Layout0 Run Alloc i v I Tag Val.
destruct(classical_dec(i=free))as[->|Ne].
- unfold YfZ in Val;rewrite(YeH5 s t tab free successor next size stride keys nodes order pos cap _ ret M T V Head Nonzero Link Ix P Layout0 Run)in Val.
injection Val as<-;exact Own.
- destruct(Yd4y s t tab free successor next size stride keys nodes order pos cap _ ret M T V Head Nonzero Link Ix P Layout0 Run)as(Old&_).
unfold YfZ in Tag,Val;rewrite Old in Tag,Val by(first[lia|exact Ne]).
exact(Alloc i v I Tag Val).
Qed.
End QaxB.
Module QaxC.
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
Import QT Qaa Qad Qae Qfg Qe6 QaNG QaJq QaJv Qbv QaZh QaK1 Qaa1.
Open Scope N_scope.
  Lemma YeH7 nodes(x y:word 64)o1 o2:o1<32 ->o2<32 ->o1<>o2 ->Yb6 nodes x(n2w o1)<>Yb6 nodes y(n2w o2).
Proof.
intros A B D Hit;apply(f_equal YcQb)in Hit;unfold Yb6 in Hit.
rewrite !YcQd,!YcQe,!YcQc in Hit.
rewrite N.add_0_l,!(N.mod_small _ 32)in Hit by lia.
set(c:=YcQb nodes)in*;assert(c<32)by(unfold c,YcQb;apply N.mod_lt;lia).
pose proof(N.div_mod(c+o1)32 ltac:(lia));pose proof(N.div_mod(c+o2)32 ltac:(lia)).
assert((c+o1)/32<=1)by(apply N.div_le_upper_bound;lia).
assert((c+o2)/32<=1)by(apply N.div_le_upper_bound;lia).
lia.
Qed.
Lemma YeH8 nodes(x y:word 64)o cap:w2n nodes+(cap+1)*32<=dimword 64 ->w2n x<=cap ->w2n y<=cap ->o<32 ->Yb6 nodes x(n2w o)=Yb6 nodes y(n2w o) ->x=y.
Proof.
intros Room X Y O E;apply(f_equal w2n)in E.
assert(Ow:w2n(n2w o:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]).
rewrite !(YsI nodes _ _ cap)in E by assumption.
apply word_eq_w2n;lia.
Qed.
Lemma YeH9 tab nodes order cap off(x:word 64)o:Ynf tab nodes order cap ->off<88 ->w2n x<=cap ->o<32 ->(tab+n2w off)%w<>Yb6 nodes x(n2w o).
Proof.
intros(TR&NR&OR)Off X O E;apply(f_equal w2n)in E.
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia).
rewrite(YsI nodes _ _ cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia|rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]]).
lia.
Qed.
Lemma YeHA order(i:word 64)cap:w2n order+(cap+1)*8<=dimword 64 ->w2n i<=cap ->w2n(Yf8 order i)=w2n order+w2n i*8.
Proof.
intros Room I;unfold Yf8,word_add,word_mul;rewrite !w2n_n2w.
change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma YeHB tab nodes order cap(j x:word 64)o:Ynf tab nodes order cap ->w2n j<=cap ->w2n x<=cap ->o<32 ->Yf8 order j<>Yb6 nodes x(n2w o).
Proof.
intros(TR&NR&OR)J X O E;apply(f_equal w2n)in E.
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
rewrite(YeHA order j cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia]).
rewrite(YsI nodes _ _ cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia|rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]]).
rewrite w2n_n2w,N.mod_small in E by(change(o<18446744073709551616);lia).
lia.
Qed.
Lemma YeHC m tab leaf nodes order cap(x:word 64):load_table m tab 40=nodes ->load_table m tab 48=order ->Ynf tab nodes order cap ->w2n x<=cap ->w2n(YgE m nodes leaf 16)<=cap ->YXA m tab leaf(Yb6 nodes x(n2w 0))=m(Yb6 nodes x(n2w 0)).
Proof.
intros N40 N48 R X Pos.
unfold YXA;cbv zeta;rewrite N40.
rewrite YzF by(intro E;exact(YeH9 tab nodes order cap 24 x 0 R ltac:(lia)X ltac:(lia)(eq_sym E))).
unfold YcC1,YcBz;cbv zeta;rewrite N48.
destruct(bool_decide _);[reflexivity|].
rewrite YzF by(intro E;exact(YeH7 nodes x _ 0 16 ltac:(lia)ltac:(lia)ltac:(lia)E)).
rewrite YzF by(intro E;exact(YeHB tab nodes order cap _ x 0 R Pos X ltac:(lia)(eq_sym E))).
reflexivity.
Qed.
  End QaxC.
Module Q9c.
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
Import QT QU QN Qax QQ QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QaK Qa1 Qam QN QT Qa7 Qbg Qap Qbe QgI QeE Qe6 QaL QdQ Qy1 Qdr QsX Qab QDu.
Import Parameters.
Import Qiy QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QZb QwX QZh Qdr Q14 Q1V QaxB QqF Qpa QaxC Q94 QabM.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma YeHD {F}(s t:state 64 F)tab ks ns ord pos size stride cap idx bits next owns ret:Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->YdN s tab ks ns ord pos size stride cap ->w2n next<=cap+1 ->evaluate(YaYj,s)=(Some(panSem.Return ret),t) ->Yvv s ns bits next owns ->Yvv t ns bits next owns.
Proof.
intros T I Lay Max E Alloc;pose proof Lay as(R&_).
destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&End).
destruct(YbT _ _ _(Var Local(strlit "nl"))_ _(Ybj _ _ _(n2w 56)T)I Put)as(_&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ Eu;subst t|discriminate End].
intros i v Ii Tag Val;unfold YfZ in Tag,Val;change(memory(empty_locals u))with(memory u)in Tag,Val.
assert(Ic:w2n i<=cap)by lia.
rewrite Other in Tag by(intro Eq;exact(YeH9 tab ns ord cap 56 i 24 R ltac:(lia)Ic ltac:(lia)(eq_sym Eq))).
rewrite Other in Val by(intro Eq;exact(YeH9 tab ns ord cap 56 i 8 R ltac:(lia)Ic ltac:(lia)(eq_sym Eq))).
exact(Alloc i v Ii Tag Val).
Qed.
  Theorem YeHE {F}(s t:state 64 F)r next i rest w ret owns:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord(n2w 0)size stride cap ->Ydd s tab i next cap stride ->Yw2 s tab ns next(fun _=>False)(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->Yvv s ns(n2w(size*8))next owns ->Yvv t ns(n2w(size*8))next owns.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Max M T V Own Run Alloc.
pose proof Pool as(_&_&All&Link&_);inversion All as[|? ? [Inside _]_];subst.
pose proof Layout as(R&_).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
assert(B:w2n i<=cap)by lia.
assert(Acc:YkV s ns i 0(YrD rest))by(split;[exact Link|exact(Yd50 s r i M Low Align R B)]).
assert(Cap:2<=cap)by lia.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as<- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbZB entry z tab i(YrD rest)next size stride ks ns ord(n2w 0)cap(Word w)val M eq_refl eq_refl Head Nz Acc B ltac:(change(0<cap);lia)Layout Call)as(-> &_&_&Layz).
pose proof(YeH6 entry z tab i(YrD rest)next size stride ks ns ord(n2w 0)cap w _ owns M eq_refl eq_refl Own Head Nz Acc B ltac:(change(0<cap);lia)ltac:(lia)Layout Call Alloc)as Leafed.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
exact(YeHD pre u tab ks ns ord _ size stride cap i _ next owns ret(Yat s(strlit "nl")(ValWord i)(strlit "t")tab ltac:(discriminate)T)(YaS _ _ _)Layz ltac:(lia)Tail Leafed).
Qed.
  Theorem YeHF {F}(s t:state 64 F)r next i rest w ret owns:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord(n2w 0)size stride cap ->Ydd s tab i next cap stride ->Yw2 s tab ns next(fun _=>False)(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->YeB s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yvv s ns(n2w(size*8))next owns ->Yvv t ns(n2w(size*8))next owns.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Max M T V Own Empty Run Alloc.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZC entry z tab val eq_refl Empty Call)as ->.
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(ValWord w))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 YmZ=Some(ValWord(n2w 1)))by(cbn[YmZ eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If YmZ Yqr panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(Yqr,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaI st0 finish R))].
assert(Head0:Ydd st0 tab i next cap stride)by(unfold Ydd,Yl;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdN st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdN z tab ks ns ord(n2w 0)size stride cap);unfold YdN,Yan,Yl;rewrite Dom,Mem;exact Layout).
assert(Pool0:Yw2 st0 tab ns next(fun _=>False)(i::rest))by(exact(Yd4Q s st0 _ _ _ _ _ Mem Dom Pool)).
assert(Alloc0:Yvv st0 ns(n2w(size*8))next owns)by(unfold Yvv,YfZ;change(memory st0)with(memory z);rewrite Mem;exact Alloc).
exact(YeHE st0 fin r next i rest w ret owns Low Align Layout0 Head0 Pool0 Max(YI _ entry _ _ Call M)T0 V0 Own R Alloc0).
Qed.
  Theorem YeHG {F}(s t:state 64 F)hp r w ret owns:let tab:=Yo r in let bits:=(n2w(Yaw r)*n2w 8)%w in Ybl s hp r ->YeB s tab ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Yhr s tab bits owns ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yhr t tab bits owns.
Proof.
intros tab bits(Base&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape)Empty M T V Own Owned Run.
unfold tab in*.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z&_)|(_&root&tag&Index&_)];[exact Z|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold YeB in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
pose proof Lay as(_&_&_&_&_&_&_&_&Ns&_).
destruct Owned as(ns0&next0&S40&S64&Rows).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as H64.
destruct Ns as[_ N40];destruct S40 as[_ A40];rewrite N40 in A40;injection A40 as<-.
destruct H64 as[_ N64];destruct S64 as[_ A64];rewrite N64 in A64;injection A64 as<-.
unfold bits in Rows|-*;rewrite word_mul_n2w in Rows|-*.
destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold YuK in Bal;change(w2n next=1)in Bal;rewrite<-(n2w_w2n next),Bal;reflexivity);subst next.
assert(Fresh:Y2z s hp tab(Yaw r)(table_stride r)(table_arrays_at r)).
{ split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;exact(conj Lay(conj Head Empty))]]]]]. }
destruct(Yd4o s t r hp(Word w)ret Fresh Empty M T V Run)as(_&Lt&Ht&_).
pose proof(Ybmo s t tab(n2w 1)(Yaw r)(table_stride r)_ _ _(n2w 0)(Yde(table_arrays_at r))(Word w)ret M T V Empty Head ltac:(change(1<=Yde(table_arrays_at r));lia)ltac:(change(0<Yde(table_arrays_at r));lia)Lay Run)as Stored.
exists(array_nodes(table_arrays_at r)),(n2w 2).
pose proof Lt as(_&_&_&_&_&_&_&_&Nt&_).
split;[exact Nt|split;[exact(Ht 64 _(or_intror(or_introl eq_refl)))|]].
intros j v J Tag Val;change(0<w2n j<2)in J;assert(Ej:j=n2w 1)by(apply word_eq_w2n;change(w2n j=1);lia).
subst j;unfold YfZ in Val;rewrite Stored in Val;injection Val as<-;exact Own.
- assert(Pool':Yw2 s tab(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H&U&A&Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
destruct(Yd4n s t r next i rest(Word w)ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run)as(_&Lt&Ht&_).
exists(array_nodes(table_arrays_at r)),next.
pose proof Lt as(_&_&_&_&_&_&_&_&Nt&_).
split;[exact Nt|split;[exact(Ht 64 _(or_intror(or_introl eq_refl)))|]].
exact(YeHF s t r next i rest w ret owns Base An Lay Head Pool'(proj2 Nx)M T V Own Empty Run Rows).
Qed.
End Q9c.
Module QaxD.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX QND Q2S QaaV Qox.
Definition relocated_row r keys nodes order:=Build_table_instance(Yo r)(Yaw r)(table_lanes r) (Build_table_arrays keys nodes order(Yde(table_arrays_at r))).
Import QqF Qpa QaEY Q2S QaaV Qho.
  Lemma YeHH {F}(s:state 64 F)tab keys nodes order size stride cap pos next:Y71 s tab keys nodes order size stride cap pos next ->Yxu s tab keys nodes order size stride cap pos next.
Proof. intros(LH&root&live&tag& (Routed&_) &Before);split;[exact LH|exists root,live,tag;exact(conj Routed Before)]. Qed.
Theorem YeHI {F}(s t:state 64 F)hp r pos frontier live tag root key w ret owns:let a:=table_arrays_at r in let tab:=Yo r in let cap:=Yde a in let size:=Yaw r in Ybl s hp r ->0<w2n pos ->YsP s r pos frontier live tag[]root ->w2n frontier=cap ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")w ->owns w ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yvv s(array_nodes a)(n2w size*n2w 8)%w frontier owns ->Yhr t tab(n2w size*n2w 8)%w owns.
Proof.
intros a tab cap size(Base&Width&Wide&Min&Ak&An&Ao&End&Rep)Pos Row AtCap Heap Limit M T K V Own Run Alloc.
pose proof(Yd4v s r pos frontier live tag root Row)as LR.
pose proof(YeHH _ _ _ _ _ _ _ _ _ _ LR)as Ready.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold YuK in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,Yde,a;lia).
assert(Nz:0<w2n frontier)by(destruct Nx;lia).
assert(Le:w2n frontier<=cap)by lia.
exact(YbnS s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)cap frontier w key ret owns Ready Nz Le Room Cap Heap Limit KBase An Ao End M T V K Width Alloc Own Run).
Qed.
End QaxD.
Module QaxE.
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
Import QT QU Qad Qae Qfg QRh QaJr Qbv QaZk QaK1 Qaa1 QaJy Qbg QqF QaxC.
Open Scope N_scope.
  Lemma YeHJ m tab leaf nodes order cap root bits live tag(j:word 64)o:load_table m tab 40=nodes ->load_table m tab 48=order ->Ynf tab nodes order cap -> (forall i,live i ->w2n i<=cap) ->w2n(YgE m nodes leaf 16)<=cap ->journal_parent_links m nodes root bits live tag -> (forall i,live i ->m(Yb6 nodes i(n2w 24))=Word(tag i)) ->live leaf ->leaf<>root ->w2n j<=cap ->o<32 ->o<>0 ->o<>16 -> (o=8 ->m(Yb6 nodes j(n2w 24))=Word bits) -> ~List.In(Yb6 nodes j(n2w o))(Ycyv m tab leaf).
Proof.
intros N40 N48 R Bound Pos Links Tags Ll Nr Ij O O0 O16 LeafTag.
pose proof Links as[NZ RP Back Dist Parent].
destruct(Parent leaf Ll Nr)as(Lp&Tp&_).
set(p:=YgE m nodes leaf 0)in*.
pose proof(Bound p Lp)as Ip;pose proof(Bound leaf Ll)as Il.
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Hdr:forall off,off<88 ->(tab+n2w off)%w<>Yb6 nodes j(n2w o))by(intros off Off;exact(YeH9 tab nodes order cap off j o R Off Ij O)).
assert(Off:forall(x:word 64)o',o'<32 ->o'<>o ->Yb6 nodes x(n2w o')<>Yb6 nodes j(n2w o))by(intros x o' O' D;exact(YeH7 nodes x j o' o O' O D)).
unfold Ycyv;cbv zeta;rewrite N40,N48.
unfold Ycyt,YcBw,YcBx;cbv zeta.
rewrite(YeHC m tab leaf nodes order cap leaf N40 N48 R Il Pos).
change(theWord(m(Yb6 nodes leaf(n2w 0))))with p.
rewrite(YeHC m tab leaf nodes order cap p N40 N48 R Ip Pos).
set(g:=theWord(m(Yb6 nodes p(n2w 0))))in*.
cbn[List.In app].
intros H;destruct H as[H|H];[exact(Hdr 24 ltac:(lia)H)|].
apply List.in_app_or in H;destruct H as[H|H].
{ destruct(bool_decide _)in H;[contradiction|cbn[List.In]in H].
destruct H as[H|[H|[]]];[exact(YeHB tab nodes order cap _ j o R Pos Ij O H)|exact(Off _ 16 ltac:(lia)ltac:(lia)H)]. }
cbn[List.In]in H;destruct H as[H|[H|H]];[exact(Off _ 0 ltac:(lia)ltac:(lia)H)|exact(Hdr 72 ltac:(lia)H)|].
destruct(bool_decide _)in H;cbn[List.In]in H.
- destruct H as[H|[]];exact(Hdr 56 ltac:(lia)H).
- destruct H as[H|[H|[H|[H|[]]]]].
+exact(Off _ 0 ltac:(lia)ltac:(lia)H).
+unfold YcBn in H;destruct(bool_decide(g=n2w 0))eqn:G0 in H;[exact(Hdr 56 ltac:(lia)H)|].
assert(G1:g<>n2w 0)by(intro Z;apply(proj2(bool_decide_spec(g=n2w 0)))in Z;congruence).
destruct(bool_decide _)in H;[|exact(Off _ 16 ltac:(lia)ltac:(lia)H)].
destruct(N.eq_dec o 8)as[->|Ne];[|exact(Off _ 8 ltac:(lia)ltac:(lia)H)].
destruct(classical_dec(p=root))as[Pr|Pn].
*apply G1;unfold g;rewrite Pr;exact RP.
*destruct(Parent p Lp Pn)as(Lg&Tg&_).
pose proof(YeH8 nodes g j 8 cap Room(Bound g Lg)Ij ltac:(lia)H)as Eg.
apply Tg;change(tag g=bits).
pose proof(Tags g Lg)as Tgw;change(YgE m nodes p 0)with g in Tgw;rewrite Eg,(LeafTag eq_refl)in Tgw.
injection Tgw as E;rewrite Eg;exact(eq_sym E).
+exact(Off _ 0 ltac:(lia)ltac:(lia)H).
+exact(Hdr 72 ltac:(lia)H).
Qed.
Theorem YeHK {F}(s t:state 64 F)tab leaf nodes order cap root bits live tag next owns:load_table(memory s)tab 40=nodes ->load_table(memory s)tab 48=order ->Ynf tab nodes order cap -> (forall i,live i ->w2n i<=cap) ->w2n(YgE(memory s)nodes leaf 16)<=cap ->journal_parent_links(memory s)nodes root bits live tag -> (forall i,live i ->memory s(Yb6 nodes i(n2w 24))=Word(tag i)) ->live leaf ->leaf<>root ->w2n next<=cap+1 ->memory t=YJ8(memory s)tab leaf ->Yvv s nodes bits next owns ->Yvv t nodes bits next owns.
Proof.
intros N40 N48 R Bound Pos Links Tags Ll Nr Nx M Alloc i v I Tag Val.
assert(Ij:w2n i<=cap)by lia.
unfold YfZ in Tag,Val;rewrite M in Tag,Val.
rewrite Ycyw in Tag by exact(YeHJ _ tab leaf nodes order cap root bits live tag i 24 N40 N48 R Bound Pos Links Tags Ll Nr Ij ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intro E;discriminate E)).
rewrite Ycyw in Val by exact(YeHJ _ tab leaf nodes order cap root bits live tag i 8 N40 N48 R Bound Pos Links Tags Ll Nr Ij ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros _;exact Tag)).
exact(Alloc i v I Tag Val).
Qed.
  Import Qjj QaBy QQO Qam QaK QaBz.
  Lemma YeHL {F}(s t:state 64 F)nodes idx(w:word 64)ret:eval s(Ye9 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(ValWord w) ->evaluate(YQf,s)=(Some(panSem.Return ret),t) ->memory t(Yb6 nodes idx(n2w 8))=Word w.
Proof.
intros Nodes Leaf V Run.
change(evaluate(Seq(Store Ybbh(Var Local(strlit "value"))) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Write&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
assert(A:eval s Ybbh=Some(ValWord(Yb6 nodes idx(n2w 8)))).
{ unfold Ybbh;cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
exact(proj1(proj2(YbT s u _ _ _ _ A V Write))).
Qed.
Theorem YeHM {F}(s t:state 64 F)tab nodes order cap idx(w:word 64)bits next owns ret:Ynf tab nodes order cap ->w2n idx<=cap ->w2n next<=cap+1 ->eval s(Ye9 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(ValWord w) ->owns w ->evaluate(YQf,s)=(Some(panSem.Return ret),t) ->Yvv s nodes bits next owns ->Yvv t nodes bits next owns.
Proof.
intros R Ix Nx Nodes Leaf V Own Run Alloc i v I Tag Val.
destruct(Ybbk s t nodes idx(Word w)ret Nodes Leaf V Run)as(_&Mem).
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold YfZ in Tag,Val.
rewrite Mem in Tag by exact(YeH7 nodes i idx 24 8 ltac:(lia)ltac:(lia)ltac:(lia)).
destruct(classical_dec(i=idx))as[->|Ne].
- rewrite(YeHL s t nodes idx w ret Nodes Leaf V Run)in Val;injection Val as<-;exact Own.
- rewrite Mem in Val by(intro E;exact(Ne(YeH8 nodes i idx 8 cap Room ltac:(lia)Ix ltac:(lia)E))).
exact(Alloc i v I Tag Val).
Qed.
End QaxE.
Module QaxF.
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
Import QN QT QU Qaa Qad Qae Qfg Qaa1 Qbg Qiy QqF QaxC QTh QaAV QEB QaL Qjj QaaF Q5a Q6I QAI.
Open Scope N_scope.
  Lemma YeHN nodes idx bit:initialized_word YbWd nodes idx bit(Yb6 nodes idx(n2w 24))=fun old=>Word bit.
Proof.
apply functional_extensionality;intro old;cbn[initialized_word YbWd].
match goal with|-context[decide(?a= ?a)]=>destruct(decide(a=a))as[_|Nq];[reflexivity|contradiction(Nq eq_refl)]end.
Qed.
  Theorem YeHO {F}(s t:state 64 F)tab nodes order cap free successor bit bits next owns ret:Ynf tab nodes order cap ->w2n free<=cap ->w2n next<=cap+1 ->bit<>bits ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Yan s tab 72 free ->free<>n2w 0 ->YkV s nodes free 0 successor ->Yan s tab 40 nodes ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->Yvv s nodes bits next owns ->Yvv t nodes bits next owns/\ memory t(Yb6 nodes free(n2w 24))=Word bit/\ (forall i o,w2n i<=cap ->i<>free ->o<32 ->memory t(Yb6 nodes i(n2w o))=memory s(Yb6 nodes i(n2w o))) /\ (forall off,off<72 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
Proof.
intros R Ix Nx NB C T Bit Head NZ Link Ns Run Alloc.
destruct(Yd0t s t tab nodes free successor bit ret C T Bit Head NZ Link Ns Run)as(_&_&Mem).
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Tag24:memory t(Yb6 nodes free(n2w 24))=Word bit)by(rewrite Mem,YeHN;reflexivity).
assert(Keep:forall a,~YY0 nodes free a ->a<>(tab+n2w 72)%w ->memory t a=memory s a).
{ intros a Na Nh;rewrite Mem,YXg by exact Na;destruct(decide(a=(tab+n2w 72)%w));[contradiction|reflexivity]. }
assert(Others:forall i o,w2n i<=cap ->i<>free ->o<32 ->memory t(Yb6 nodes i(n2w o))=memory s(Yb6 nodes i(n2w o))).
{ intros i o Ib Ne O;apply Keep.
- intros(k&In&E);cbn in In.
assert(Kb:k<32)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(N.eq_dec o k)as[->|D].
+exact(Ne(YeH8 nodes i free k cap Room Ib Ix Kb E)).
+exact(YeH7 nodes i free o k O Kb D E).
- intro E;exact(YeH9 tab nodes order cap 72 i o R ltac:(lia)Ib O(eq_sym E)). }
assert(Hdr:forall off,off<72 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Off;apply Keep.
- intros(k&In&E);cbn in In.
assert(Kb:k<32)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
exact(YeH9 tab nodes order cap off free k R ltac:(lia)Ix Kb E).
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|exact(conj Tag24(conj Others Hdr))].
intros i v I Tag Val.
destruct(classical_dec(i=free))as[->|Ne].
- exfalso;unfold YfZ in Tag;rewrite Tag24 in Tag;injection Tag as E;exact(NB E).
- unfold YfZ in Tag,Val;rewrite Others in Tag,Val by(first[lia|exact Ne]).
exact(Alloc i v I Tag Val).
Qed.
  Lemma YeHP tab nodes order cap ni nl n p(i w:word 64)o:Ynf tab nodes order cap ->w2n i<=cap ->o<32 ->o<>0 ->o<>16 ->List.In(Yb6 nodes i(n2w o),w)(YTo tab nodes ni nl n p) ->o=8/\(Yb6 nodes ni(n2w 8)=Yb6 nodes i(n2w 8) \/Yb6 nodes p(n2w 8)=Yb6 nodes i(n2w 8)).
Proof.
intros R Ib O O0 O16 H;unfold YTo in H;cbn[List.In]in H.
assert(D0:forall x,Yb6 nodes x(n2w 0)<>Yb6 nodes i(n2w o))by(intros x;exact(YeH7 nodes x i 0 o ltac:(lia)O ltac:(lia))).
assert(D16:forall x,Yb6 nodes x(n2w 16)<>Yb6 nodes i(n2w o))by(intros x;exact(YeH7 nodes x i 16 o ltac:(lia)O ltac:(lia))).
assert(D8:forall x,o<>8 ->Yb6 nodes x(n2w 8)<>Yb6 nodes i(n2w o))by(intros x Ne;exact(YeH7 nodes x i 8 o ltac:(lia)O ltac:(lia))).
assert(H56:(tab+n2w 56)%w<>Yb6 nodes i(n2w o))by exact(YeH9 tab nodes order cap 56 i o R ltac:(lia)Ib O).
destruct H as[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]];apply(f_equal fst)in H;cbn[fst]in H;rename H into E.
- contradiction(D0 _ E).
- contradiction(D0 _ E).
- contradiction(D0 _ E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|left;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|left;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
- contradiction(H56 E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|right;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
Qed.
Theorem YeHQ {F}(s t:state 64 F)tab nodes order cap ni nl n p bits next owns ret:Ynf tab nodes order cap ->w2n next<=cap+1 ->w2n ni<=cap ->w2n p<=cap ->memory s(Yb6 nodes ni(n2w 24))<>Word bits -> (p=n2w 0 \/memory s(Yb6 nodes p(n2w 24))<>Word bits) ->Ya s(strlit "t")tab ->eval s(Ye9 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvo,s)=(Some(panSem.Return ret),t) ->Yvv s nodes bits next owns ->Yvv t nodes bits next owns.
Proof.
intros R Nx Bi Bp Ni Pp T Read I L N P Run Alloc i v Iv Tag Val.
pose proof(YbYW s t tab nodes ni nl n p ret T Read I L N P Run)as Foot.
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Ib:w2n i<=cap)by lia.
unfold YfZ in Tag,Val.
assert(T24:memory s(Yb6 nodes i(n2w 24))=Word bits).
{ destruct(Foot(Yb6 nodes i(n2w 24)))as[Same|(w&_&In)];[rewrite<-Same;exact Tag|].
destruct(YeHP tab nodes order cap ni nl n p i w 24 R Ib ltac:(lia)ltac:(lia)ltac:(lia)In)as(E&_);discriminate E. }
apply(Alloc i v Iv T24);unfold YfZ.
destruct(Foot(Yb6 nodes i(n2w 8)))as[Same|(w&_&In)];[rewrite<-Same;exact Val|].
destruct(YeHP tab nodes order cap ni nl n p i w 8 R Ib ltac:(lia)ltac:(lia)ltac:(lia)In)as(_& [E|E]).
- pose proof(YeH8 nodes ni i 8 cap Room Bi Ib ltac:(lia)E)as<-;contradiction(Ni T24).
- pose proof(YeH8 nodes p i 8 cap Room Bp Ib ltac:(lia)E)as<-.
destruct Pp as[->|Pp];[change(w2n(n2w 0:word 64))with 0 in Iv;lia|contradiction(Pp T24)].
Qed.
End QaxF.
Module QaxG.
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
Import QT QU QN Qax QBQ QQ Qjj QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QgI QeE Qfg QaL QdH QCx Qbg Qiy Qt2 QqF QaEQ QEB QwX QabM QAI QaaF QaxF.
  Theorem YeHR {F}(s t:state 64 F)tab nodes order cap stride frontier rest nl n p d bits owns ret:let ni:=YUU frontier rest in Ynf tab nodes order cap ->Yan s tab 40 nodes ->Ydd s tab(YrD rest)frontier cap stride ->Forall(fun j:word 64=>0<w2n j<w2n frontier)rest ->pool_links s nodes rest -> (forall j,w2n j<=cap ->memaddrs s(Yb6 nodes j(n2w 0))) ->w2n frontier<=cap ->w2n(YVd frontier rest)<=cap+1 ->w2n ni<=cap ->w2n p<=cap ->d<>bits -> (p=n2w 0 \/(p<>ni/\memory s(Yb6 nodes p(n2w 24))<>Word bits)) ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->Yvv s nodes bits frontier owns ->Yvv t nodes bits(YVd frontier rest)owns.
Proof.
intros ni R Ns Head Inside Links NodeDom Max Max' Bi Bp NB Pc C T D L N P Run Alloc.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,D in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
assert(Be:Ya entry(strlit "bit")d)by reflexivity.
assert(Ce:code entry=Yi)by exact C.
assert(Ae:Yvv entry nodes bits frontier owns)by exact Alloc.
assert(Ne:Yan entry tab 40 nodes)by exact Ns.
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Step:id=ValWord ni/\Yvv z nodes bits(YVd frontier rest)owns/\ memory z(Yb6 nodes ni(n2w 24))=Word d/\ (forall i o,w2n i<=cap ->i<>ni ->o<32 ->memory z(Yb6 nodes i(n2w o))=memory s(Yb6 nodes i(n2w o))) /\ Yan z tab 40 nodes).
{ destruct(evaluate_invariants _ _ _ _ Call)as(Dz&_).
destruct rest as[|j tail].
- assert(UH:YEg entry tab frontier(n2w cap)).
{ intros off w Case;apply Head;destruct Case as[E|[E|E]];[left|right;left|right;right;left];exact E. }
destruct(YbYR entry z tab nodes order frontier cap d id R Max Ce Te Be UH Ne Call)as(-> &TagL&HK&Old&_).
split;[reflexivity|split;[exact(YbnJ entry z tab nodes order frontier cap d bits _ owns R Max Ce Te Be UH Ne Ae NB Call)|]].
split;[exact TagL|split;[intros i o Ib Nei O;exact(Old i o Ib Nei O)|]].
destruct Ns as(Nd&Nv);split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact Nd|rewrite(HK 40 ltac:(lia));exact Nv].
- inversion Inside as[|? ? Jb _];subst.
destruct Links as(Jl&_).
assert(Jnz:j<>n2w 0)by(intro E;rewrite E in Jb;change(0<0<w2n frontier)in Jb;lia).
assert(Vf:YkV entry nodes j 0(YrD tail))by(split;[exact Jl|exact(NodeDom j ltac:(lia))]).
assert(S72:Yan entry tab 72 j)by exact(Head 72 j(or_introl eq_refl)).
destruct(Yd0t entry z tab nodes j(YrD tail)d id Ce Te Be S72 Jnz Vf Ne Call)as(-> &_&_).
destruct(YeHO entry z tab nodes order cap j(YrD tail)d bits frontier owns _ R ltac:(lia)ltac:(cbn in Max';lia)NB Ce Te Be S72 Jnz Vf Ne Call Ae)as(Az&Tz&Oz&Hz).
split;[reflexivity|split;[exact Az|split;[exact Tz|split;[exact Oz|]]]].
destruct Ns as(Nd&Nv);split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact Nd|unfold Yl;rewrite(Hz 40 ltac:(lia));exact Nv]. }
destruct Step as(-> &Az&Tz&Oz&Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by apply YaS.
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yat;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Read:eval pre(Ye9 40)=Some(ValWord nodes))by exact(YdB pre tab 40 nodes Tp(proj1 Sz)(proj2 Sz)).
assert(NiT:memory pre(Yb6 nodes ni(n2w 24))<>Word bits)by(change(memory z(Yb6 nodes ni(n2w 24))<>Word bits);rewrite Tz;intro E;injection E as E;exact(NB E)).
assert(PT:p=n2w 0 \/memory pre(Yb6 nodes p(n2w 24))<>Word bits).
{ destruct Pc as[Z|(Pn&Pt)];[left;exact Z|right].
change(memory z(Yb6 nodes p(n2w 24))<>Word bits);rewrite Oz by(first[exact Bp|exact Pn|lia]);exact Pt. }
exact(YeHQ pre fin tab nodes order cap ni nl n p bits(YVd frontier rest)owns ret R Max' Bi Bp NiT PT Tp Read Ip Lp Np Pp Tail Az).
Qed.
Import QZb QabK QaxB QND Q4a Qat Qa9 QQ Q30.
Import Parameters.
Import alignment.
  Theorem YeHS {F}(s t:state 64 F)r pos frontier live tag i rest root n p d w ret owns:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->Yvv s ns bits frontier owns ->Yvv t ns bits(YVd frontier rest)owns.
Proof.
intros a ns tab size ord cap bits Low Al Pos Row Sub Path Cut M T D V Own N P Run Alloc.
pose proof Row as(Lay&Head& (Free&ND&All&Links) &Bal&Nx&Bound& (Index&_) &_).
inversion All as[|? ? [Ix Dead]Others];subst;change(0<w2n frontier<=cap)in Nx.
destruct Links as(Link&RestLinks).
pose proof Index as(R&_&_&_&_&_&_& (Ord&_) &_).
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n pos<cap)by(unfold YuK in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(Bi:w2n i<=cap)by lia.
assert(Inz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(Tn:w2n(tag n)<=w2n bits)by exact(proj1(proj2(Ord n Sub))).
assert(NB:d<>bits)by(intro E;rewrite E in Cut;lia).
assert(Bp:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
assert(Vf:YkV s ns i 0(YrD rest))by(split;[exact Link|exact(Yd50 s r i M Low Al R Bi)]).
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Me:mapped entry)by exact M.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(ValWord w))by reflexivity.
destruct(YbZB entry z tab i(YrD rest)frontier size(Qat.table_stride r)(array_keys a)ns ord pos cap(Word w)id Me Te Ve Head Inz Vf Bi Room Lay Call)as(-> &_&Hz&Layz).
destruct(Yd4y entry z tab i(YrD rest)frontier size(Qat.table_stride r)(array_keys a)ns ord pos cap(Word w)_ Me Te Ve Head Inz Vf Bi Room Lay Call)as(Old&_).
pose proof(YeH6 entry z tab i(YrD rest)frontier size(Qat.table_stride r)(array_keys a)ns ord pos cap w _ owns Me Te Ve Own Head Inz Vf Bi Room ltac:(lia)Lay Call)as Leafed.
rewrite<-word_mul_n2w in Leafed;specialize(Leafed Alloc).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Mp:mapped pre)by exact(YI _ entry _ _ Call Me).
assert(Low1:forall j,w2n j<=cap ->j<>i ->forall o,o<32 ->memory pre(Yb6 ns j(n2w o))=memory s(Yb6 ns j(n2w o)))by(intros j Jb Jn o O;exact(Old j o Jb Jn O)).
assert(Ins:Forall(fun j:word 64=>0<w2n j<w2n frontier)rest)by(eapply Forall_impl;[|exact Others];intros j(J&_);exact J).
assert(LinksP:pool_links pre ns rest).
{ apply(YcUP s pre ns rest RestLinks);intros j J;rewrite Forall_forall in Others;destruct(Others j J)as(Jb&JD).
assert(Jn:j<>i)by(intro E;subst j;inversion ND as[|? ? Fresh _];subst;exact(Fresh J)).
assert(Jc:w2n j<=cap)by lia.
exact(Low1 j Jc Jn 0 ltac:(lia)). }
assert(Max':w2n(YVd frontier rest)<=cap+1).
{ destruct rest as[|j tail];unfold YVd.
- assert(F1:w2n frontier<=cap)by(destruct Nx;lia).
assert(F2:w2n frontier+1<dimword 64)by(unfold cap,a in*;change(dimword 64)with 18446744073709551616;lia).
rewrite(Yq frontier 1 F2);lia.
- destruct Nx as(_&Nx2);lia. }
assert(Bni:w2n(YUU frontier rest)<=cap)by(destruct rest as[|j tail];[unfold YUU;destruct Nx;lia|inversion Ins as[|? ? Jb _];subst;unfold YUU;destruct Nx;lia]).
assert(NotLiveNi:~live(YUU frontier rest)).
{ destruct rest as[|j tail];cbn[YUU];[intro J;pose proof(Bound _ J);lia|inversion Others as[|? ? [_ JD]_];subst;exact JD]. }
assert(Pc:p=n2w 0 \/(p<>YUU frontier rest/\memory pre(Yb6 ns p(n2w 24))<>Word bits)).
{ destruct Path as[(-> &_)|(Alive&Less&_)];[left;reflexivity|right].
split;[intro E;apply NotLiveNi;rewrite<-E;exact Alive|].
assert(Pi:p<>i)by(intro E;apply Dead;rewrite<-E;exact Alive).
assert(E1:memory pre(Yb6 ns p(n2w 24))=memory s(Yb6 ns p(n2w 24)))by exact(Low1 p Bp Pi 24 ltac:(lia)).
destruct(Ord p Alive)as((Tp&_) &_);unfold YfZ in Tp.
assert(E2:memory s(Yb6 ns p(n2w 24))=Word(tag p))by exact Tp.
rewrite E1,E2.
intro E;injection E as E;rewrite E in Less;lia. }
assert(Np:Yan pre tab 40 ns)by exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layz))))))))).
assert(NodeDom:forall j,w2n j<=cap ->memaddrs pre(Yb6 ns j(n2w 0)))by(intros j Jb;exact(Yd50 pre r j Mp Low Al R Jb)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Lp:Ya pre(strlit "nl")i)by apply YaS.
assert(Nq:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pq:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
assert(Cp:code pre=Yi)by exact(proj1 Mp).
exact(YeHR pre fin tab ns ord cap(Qat.table_stride r)frontier rest i n p d bits owns ret R Np Hz Ins LinksP NodeDom Fc Max' Bni Bp NB Pc Cp Tp Dp Lp Nq Pq Tail Leafed).
Qed.
Import QCx QaBK.
  Theorem YeHT {F}(s t:state 64 F)r pos frontier live tag root n p d w ret owns:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag[]root ->w2n frontier+1<=cap ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->Yvv s ns bits frontier owns ->Yvv t ns bits((frontier+n2w 1)+n2w 1)%w owns.
Proof.
intros a ns tab size ord cap bits Low Al Pos Row Pair Sub Path Cut M T D V Own N P Run Alloc.
pose proof Row as(Lay&Head&_&Bal&Nx&Bound& (Index&_) &_).
change(0<w2n frontier<=cap)in Nx.
pose proof Index as(R&_&_&_&_&_&_& (Ord&_) &_).
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n pos<cap)by(unfold YuK in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
assert(Tn:w2n(tag n)<=w2n bits)by exact(proj1(proj2(Ord n Sub))).
assert(NB:d<>bits)by(intro E;rewrite E in Cut;lia).
assert(Bp:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
assert(F1:w2n(frontier+n2w 1)%w=w2n frontier+1)by(apply Yq;unfold cap,a in*;change(dimword 64)with 18446744073709551616;lia).
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Me:mapped entry)by exact M.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(ValWord w))by reflexivity.
assert(We:Ya entry(strlit "value")w)by reflexivity.
destruct(Y7P entry z tab frontier size(Qat.table_stride r)(array_keys a)ns ord pos cap(Word w)id Me Te Ve Head Fc Room Lay Call)as(-> &_&Hz&Layz).
destruct(Yba7 entry z tab frontier size(Qat.table_stride r)(array_keys a)ns ord pos cap(Word w)_ Me Te Ve Head Fc Room Lay Call)as(Old&_).
pose proof(YbnH entry z tab frontier size(Qat.table_stride r)(array_keys a)ns ord pos cap w(ValWord frontier)owns Me Te We Head Fc Room Lay)as Leafed.
rewrite<-word_mul_n2w in Leafed;specialize(Leafed Alloc Own Call).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Mp:mapped pre)by exact(YI _ entry _ _ Call Me).
assert(Max':w2n(YVd(frontier+n2w 1)%w[])<=cap+1)by(unfold YVd;rewrite Yq by(rewrite F1;unfold cap,a in*;change(dimword 64)with 18446744073709551616;lia);rewrite F1;lia).
assert(Bni:w2n(YUU(frontier+n2w 1)%w[])<=cap)by(unfold YUU;lia).
assert(Pc:p=n2w 0 \/(p<>YUU(frontier+n2w 1)%w[] /\memory pre(Yb6 ns p(n2w 24))<>Word bits)).
{ destruct Path as[(-> &_)|(Alive&Less&_)];[left;reflexivity|right].
pose proof(Bound _ Alive)as Pb.
split;[unfold YUU;intro E;rewrite E,F1 in Pb;lia|].
assert(Pf:p<>frontier)by(intro E;rewrite E in Pb;lia).
assert(E1:memory pre(Yb6 ns p(n2w 24))=memory s(Yb6 ns p(n2w 24)))by exact(Old p 24 Bp Pf ltac:(lia)).
destruct(Ord p Alive)as((Tp&_) &_);unfold YfZ in Tp.
assert(E2:memory s(Yb6 ns p(n2w 24))=Word(tag p))by exact Tp.
rewrite E1,E2;intro E;injection E as E;rewrite E in Less;lia. }
assert(Np:Yan pre tab 40 ns)by exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layz))))))))).
assert(NodeDom:forall j,w2n j<=cap ->memaddrs pre(Yb6 ns j(n2w 0)))by(intros j Jb;exact(Yd50 pre r j Mp Low Al R Jb)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Lp:Ya pre(strlit "nl")frontier)by apply YaS.
assert(Nq:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pq:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Fc1:w2n(frontier+n2w 1)%w<=cap)by lia.
assert(Cp:code pre=Yi)by exact(proj1 Mp).
exact(YeHR pre fin tab ns ord cap(Qat.table_stride r)(frontier+n2w 1)%w[]frontier n p d bits owns ret R Np Hz(Forall_nil _)I NodeDom Fc1 Max' Bni Bp NB Pc Cp Tp Dp Lp Nq Pq Tail Leafed).
Qed.
End QaxG.
Module QaxH.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI QAI QdH.
Import Q6R Q4a Q30.
Import alignment.
Import Parameters.
Import Q8B QaBh Qab QND Qat Qa9 QqF QaxG Q1P Q30 Q4a.
  Theorem YeHU {F}(s t:state 64 F)r pos frontier live tag slots root n p d w ret owns:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let cap:=Yde a in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->Yvv s ns bits frontier owns ->Yvv t ns bits(Yd5P frontier slots)owns.
Proof.
intros a ns tab size cap bits Low Al Pos Row Room Sub Path Cut M T D V Own N P Run Alloc.
destruct slots as[|i rest].
- assert(Pair:w2n frontier+1<=cap)by(pose proof(Room eq_refl)as R2;lia).
exact(YeHT s t r pos frontier live tag root n p d w ret owns Low Al Pos Row Pair Sub Path Cut M T D V Own N P Run Alloc).
- exact(YeHS s t r pos frontier live tag i rest root n p d w ret owns Low Al Pos Row Sub Path Cut M T D V Own N P Run Alloc).
Qed.
  End QaxH.
Module QaxI.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh Qab Q2m QND QEe Qat Qa9 QqF Qpa.
Definition YeHV {F}(s:state 64 F)r pos frontier live tag slots root owns:=Yd5U s r pos frontier live tag slots root/\Yhr s(Yo r)(n2w(Yaw r)*n2w 8)%w owns.
Lemma YeHW {F}(s t:state 64 F)r pos frontier live tag slots root owns:Yj t=Yj s ->YeHV s r pos frontier live tag slots root owns ->YeHV t r pos frontier live tag slots root owns.
Proof.
intros Fr[N O];split;[destruct N as[Old|(p&d&New)]|].
- left;exact(YMe s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Old).
- right;exists p,d;exact(YMe s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)New).
- change(Yhr(Yj t)(Yo r)(n2w(Yaw r)*n2w 8)%w owns);rewrite Fr;exact O.
Qed.
Lemma YeHX {F}(s:state 64 F)r pos next live tag slots root bits owns:YsP s r pos next live tag slots root ->Yvv s(array_nodes(table_arrays_at r))bits next owns ->Yhr s(Yo r)bits owns.
Proof.
intros Row A;pose proof Row as(Lay&Head&_);pose proof Lay as(_&_&_&_&_&_&_&_&Ns&_).
exists(array_nodes(table_arrays_at r)),next;split;[exact Ns|split;[exact(Head 64 next(or_intror(or_introl eq_refl)))|exact A]].
Qed.
    End QaxI.
Module Q7H.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QYL Qhl QND QqF Qpa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YeHY {F}(s:state 64 F)r pos next live tag slots root bits owns:YsP s r pos next live tag slots root ->Yhr s(Yo r)bits owns ->Yvv s(array_nodes(table_arrays_at r))bits next owns.
Proof.
intros Row(ns0&next0& [_ A40] & [_ A64] &Rows);pose proof Row as(Lay&Head&_);pose proof Lay as(_&_&_&_&_&_&_&_& [_ N40] &_).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as[_ N64].
rewrite N40 in A40;rewrite N64 in A64;injection A40 as<-;injection A64 as<-;exact Rows.
Qed.
  End Q7H.
Module Qyg.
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
Import Qa9 Qat QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import Qdr QiN QaQ.
Import QcU Q7H Qpa.
Definition YgF(sources:list table_instance) (v:word64):=exists src,List.In src sources/\Yo src=v/\Yaw src=32.
Lemma YeHZ {F}(s:state 64 F)hp r sources:YaT s hp r ->Yhr s(Yo r)(n2w(Yaw r)*n2w 8)%w(YgF sources) ->YYY s r sources.
Proof.
intros(Ready&Shape)Owned i count leaf v Count Lt Slot Value.
destruct Shape as[Empty|(pos&next&live&tag&slots&root&Pos&Row)].
- destruct Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&_&_&_&_&Bound&Rows).
destruct Lay as(_&_&_&_&_&_&_&_&_& (_&C) &_);rewrite(proj2 Count)in C;injection C as<-.
destruct Rows as[(E&_)|(Pos&root&tag&Index&_)];[rewrite E in Lt;change(w2n i<0)in Lt;lia|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Live&_) &_).
unfold YeB in Empty;rewrite Empty in Root;injection Root as<-;specialize(Bound _ Live);change(0<0<w2n next)in Bound;lia.
- pose proof(YeHY s r pos next live tag slots root _ _ Row Owned)as Records.
destruct Row as(_&_&_&_&_&Bound& (Index&_&Entries) &_).
destruct Index as(_&_&_& (_&C) &_&_&_& (Tree&_) &_).
rewrite(proj2 Count)in C;injection C as<-.
destruct(Entries i Lt)as(j&Select&Live&Tag&_);rewrite Slot in Select;injection Select as<-.
apply(Records leaf v(Bound _ Live));[rewrite<-Tag;exact(proj1(proj1(Tree _ Live)))|exact Value].
Qed.
End Qyg.
Module QYt.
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
Import QN QT QJ Qab QaQ Qde QhU QgU Qpa QHH.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition storage_table_state {F}(s:state 64 F)heap tab(regions:word 64->N->Prop):=YBI s heap tab 32 32 regions \/ (YJk s heap tab 32 32(Yxb regions tab 32) /\ Yhr s tab(n2w 32*n2w 8)%w(fun l=>regions l 24)).
Definition YeHa(regions:word 64->N->Prop)(heap:word 64):=forall base bytes,regions base bytes ->88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n heap.
Definition YeHb {F}(s:state 64 F)out(regions:word 64->N->Prop):=forall l data used slots,regions l 24 ->YLA s out l data used slots 40 ->regions data(slots*40).
    End QYt.
Module QaxJ.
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
Import QN QT Qau QgU Qnl QdQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma YeHc {F}(s:state 64 F)tab ks ns ord pos size stride cap(heap:word 64)(R R':word 64->N->Prop):YdN s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->Yxb R tab stride ks ns ord cap ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->Yxb R' tab stride ks ns ord cap.
Proof.
intros L E S W b len Rb;destruct(W b len Rb)as[Old|High];[exact(S b len Old)|].
pose proof(table_segments_fit s tab ks ns ord pos size stride cap heap L E)as Fit.
unfold YoY,YU.
pose proof(Fit tab 88(or_introl(conj eq_refl eq_refl))).
pose proof(Fit ks((cap+1)*stride)(or_intror(or_introl(conj eq_refl eq_refl)))).
pose proof(Fit ns((cap+1)*32)(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
pose proof(Fit ord((cap+1)*8)(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))).
repeat split;right;lia.
Qed.
End QaxJ.
Module QaxK.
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
Import QN QT QZ Qaa QaQ Qgw.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YXs(R:word 64->N->Prop)(l data:word 64):word 64->N->Prop:=fun b len=>R b len \/(b=l/\len=24) \/(b=data/\len=2*40).
Lemma YeHd {F}(s t:state 64 F)l data used slots:w2n l+24<=dimword 64 ->(forall a,w2n a+8<=w2n l+24 ->memory t a=memory s a) ->YeR t l data used slots ->YeR s l data used slots.
Proof.
intros Room Same(V0&V8&V16);unfold YeR,Yl in*.
rewrite !Same in V0,V8,V16 by(rewrite Yq by lia;lia);auto.
Qed.
End QaxK.
Module QZ7.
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
Import QN QT QZ Qaa QaQ Qgw QuT Qde Qau QdQ Qdr QaL QYt QaxK.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition regions_disjoint(R:word 64->N->Prop):=forall b len b' len',R b len ->R b' len' -> (b=b' /\len=len') \/YU b len b' len'.
Definition outside_regions(R:word 64->N->Prop)(a:word 64):=forall b len,R b len ->outside_bytes a b len.
Lemma YeHe b len seg sl(a:word 64):YU b len seg sl ->w2n seg<=w2n a ->w2n a+8<=w2n seg+sl ->outside_bytes a b len.
Proof. unfold YU,outside_bytes;lia. Qed.
Lemma YeHf {F}(s t:state 64 F)(hp stop tab:word 64)size stride owns:YBI s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s -> (forall a,w2n tab<=w2n a ->w2n a+8<=w2n tab+88 ->memory t a=memory s a) ->YBI t stop tab size stride owns.
Proof.
intros(ks&ns&ord&h&Layout&Head&Empty&Min&Ak&An&Ao&End&Sep)Grows Dom Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Cell:forall off,off<=80 ->Yl t tab off=Yl s tab off).
{ intros off O;unfold Yl;apply Same;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout)as Range;unfold YdN;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold YeB;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.
  Ltac hcw In:=first[cbn in In;lia|change(dimword 64)with 18446744073709551616;lia].
Lemma YeHg(l:word 64)off:off<=16 ->w2n l+24<=dimword 64 ->w2n(l+n2w off)%w=w2n l+off.
Proof. intros O R;apply Yq;lia. Qed.
Lemma YeHh {F}(s t:state 64 F)l data used slots:w2n l+24<=dimword 64 ->(forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->YeR t l data used slots ->YeR s l data used slots.
Proof.
intros Room Same(V0&V8&V16);unfold YeR,Yl in*.
rewrite !Same in V0,V8,V16 by(cbn;auto);auto.
Qed.
Lemma YeHi {F}(t:state 64 F)l data used slots data' used' slots':YeR t l data used slots ->YeR t l data' used' slots' ->w2n data'+slots'*40<=dimword 64 ->slots<dimword 64 ->data'=data/\slots'=slots.
Proof.
intros(A0&_&A16)(B0&_&B16)Fit Small;rewrite A0 in B0;rewrite A16 in B16.
injection B0 as ->;split;[reflexivity|].
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in B16;cbn beta iota in B16.
rewrite !w2n_n2w in B16;rewrite !N.mod_small in B16 by lia;lia.
Qed.
  Definition YeHj(R:word 64->N->Prop)(heap base:word 64)slots:word 64->N->Prop:=fun b len=>R b len \/(b=base/\len=slots*40/\w2n heap<=w2n base).
Lemma YeHk R heap data:regions_disjoint R ->YeHa R heap ->w2n heap+24<=w2n data ->regions_disjoint(YXs R heap data).
Proof.
intros Disj Below Head b len b' len' Hb Hb'.
destruct Hb as[Hb|[(-> & ->)|(-> & ->)]];destruct Hb' as[Hb'|[(-> & ->)|(-> & ->)]];try(left;split;reflexivity);try exact(Disj _ _ _ _ Hb Hb');unfold YU.
all:try(destruct(Below _ _ Hb));try(destruct(Below _ _ Hb'));lia.
Qed.
  Lemma YeHl {F}(s t:state 64 F)out R heap:YeHa R heap ->YeHb s out R -> (forall base bytes a,R base bytes ->YD base bytes a ->memory t a=memory s a) ->YeHb t out R.
Proof.
intros Below Data Keep l data used slots Rl(V&Rest).
destruct(Below l 24 Rl)as(_&_&L3);pose proof(w2n_lt heap)as Hh.
apply(Data l data used slots Rl);split;[|exact Rest].
assert(B3:w2n l+24<=dimword 64)by lia.
apply(YeHh s t l data used slots B3);[|exact V].
intros off In;apply(Keep l 24 _ Rl);unfold YD;rewrite YeHg by hcw In;cbn in In;lia.
Qed.
End QZ7.
Module QWO.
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
Import QN QT Qad Qae QaQ QHH Qau QYt QZ7.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YeHm {F}(s:state 64 F)out(R:word 64->N->Prop):=forall l,R l 24 ->exists data used slots,YLA s out l data used slots 40.
Definition YeHn {F}(s:state 64 F)heap tab R out:=storage_table_state s heap tab R/\YeHa R heap/\YeHb s out R/\regions_disjoint R/\ YeHm s out R/\R out 96/\Yn s heap/\aligned 3 heap/\w2n heap<=w2n Yy.
Lemma YeHo {F}(s t:state 64 F)out l data used slots:w2n l+24<=dimword 64 ->(forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->YLA s out l data used slots 40 ->YLA t out l data used slots 40.
Proof.
intros Room Same(V&Rest);split;[|exact Rest].
apply(YeHh t s l data used slots Room);[intros off In;symmetry;exact(Same off In)|exact V].
Qed.
Lemma YeHp(l:word 64)off:List.In off[0;8;16] ->w2n l+24<=dimword 64 ->YD l 24(l+n2w off)%w.
Proof. intros In Room;unfold YD;rewrite YeHg by hcw In;cbn in In;lia. Qed.
  End QWO.
Module Q0p.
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
Import QN QT Qad Qae QJ QaQ QYt QZ7 QWO.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition Y8X {F}(s:state 64 F)heap R out:=YeHa R heap/\YeHb s out R/\regions_disjoint R/\YeHm s out R/\R out 96/\ Yn s heap/\aligned 3 heap/\w2n heap<=w2n Yy.
    End Q0p.
Module QaxL.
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
Import QN QT Qbe Qf0 Qag QaQ QZ7.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YeHq f:=bool_decide(f=strlit "memcpy").
Example remove_keeps_heap:forallb(Qag.entry_ok(strlit "heap_ptr")YeHq)(functions guestAst)=true/\ keeps_key(strlit "heap_ptr")YeHq(Yh guestFn_bal_list_remove_idx)=true.
Proof. vm_compute;split;reflexivity. Qed.
  End QaxL.
Module QNP.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import QYL Qhl.
Import Qat Qa9 QcU Qpl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ysp {F}(s:state 64 F)hp next r:YaT s hp r ->w2n hp<=w2n next ->YaT s next r.
Proof.
intros((Base&Wi&Str&Rep) &Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Wi|split;[exact Str|]]].
exact(Ymt s s hp next _ _ _(table_lanes r)_ Rep Le Wi eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
  End QNP.
Module Q2z.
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
Import QT QU QN QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qad QN QT Qa7 Qbg QaZ Qap Qbe QgI Qfg QaL QsX Qab.
Import Parameters.
Import QXl QDj QwX Qa9.
Import alignment.
Import QYL Qhl QwX.
Import Qat Qa9 QcU Qsd Qpa Q7H.
Import QaxI QaZn QEe QXl QabE QaxE QsX QaJg QDj Qa7 Qbv Qbg QaK1 Qfg QaxC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YeHr {F}(s:state 64 F)tab off v:Yan s tab off v ->load_table(memory s)tab off=v.
Proof. intros[_ G];unfold load_table;unfold Yl in G;rewrite G;reflexivity. Qed.
  Theorem YeHs {F}(s t:state 64 F)hp r ret owns:let tab:=Yo r in let bits:=(n2w(Yaw r)*n2w 8)%w in YaT s hp r ->Yhr s tab bits owns ->code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YaT t hp r/\Yhr t tab bits owns.
Proof.
intros tab bits(Ready&Shape)Owned C T Run;unfold tab in*.
destruct(Yd4j s t hp r ret Ready Shape C T Run)as(Rep' &Shape').
split;[pose proof Ready as(Base&Width&Wide&_);exact(conj(conj Base(conj Width(conj Wide Rep')))Shape')|].
destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
2:{ pose proof(YaXm s t ret C Run Miss)as Eq.
change(Yhr(Yj t)tab bits owns);rewrite Eq;exact Owned. }
subst ret;destruct Shape as[Empty|(pos&next&live&tag&slots&root&P&Row)].
{ pose proof(YcBb s t _ _ C T Empty Run)as Z;discriminate Z. }
pose proof(YeHY s r pos next live tag slots root bits owns Row Owned)as Alloc.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound& (Index&Links&Entries) &_).
set(ns:=array_nodes(table_arrays_at r))in*;set(ord:=array_order(table_arrays_at r))in*;set(cap:=Yde(table_arrays_at r))in*.
change(0<w2n next<=cap)in Nx.
pose proof Lay as(R&_&_&_&_&Len&_&_&Ns&Count&Ord48).
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Sep:Yw4 tab ns cap)by(unfold Yw4,tab;change(dimword 64)with 18446744073709551616;lia).
assert(S64:Yan s tab 64 next)by exact(Head 64 next(or_intror(or_introl eq_refl))).
destruct(classical_dec(w2n pos=1))as[One|Many].
- assert(E:pos=n2w 1)by(rewrite<-(n2w_w2n pos),One;reflexivity);subst pos.
destruct(Yd4i s r next live tag slots root Row)as(root' &next' &slots' &Layout' &Head' &Pool' &Bal' &Rg&Lim&Root' &Tree&Back).
pose proof Layout' as(_&_&_&_&_&Len' &_&_&Ns' &Count' &_).
destruct(YbXg s t tab ns root'(n2w(Yaw r))(YrD slots')cap C T Sep ltac:(lia)Len' Ns' Root' Count'(proj1 Pool')Tree Back Run)as(_&_&_&_&Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Rb:w2n root'<=cap)by lia.
assert(KeepSlot:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yan s tab off v ->Yan t tab off v).
{ intros off v Low D24 D56 D72[Valid Old];split;[rewrite Dom;exact Valid|unfold Yl;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply YdI in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia].
exact(YBb tab ns cap root'(n2w 0)off Sep Rb ltac:(reflexivity)Low). }
exists ns,next;split;[exact(KeepSlot 40 ns ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ns)|split;[exact(KeepSlot 64 next ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)S64)|]].
intros i v I Tag Val;assert(Ib:w2n i<=cap)by lia.
assert(Away:forall o,o<32 ->o<>0 ->memory t(Yb6 ns i(n2w o))=memory s(Yb6 ns i(n2w o))).
{ intros o O O0;apply Frame.
- intro E;exact(YBb tab ns cap i(n2w o)24 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia])ltac:(lia)(eq_sym E)).
- intro E;exact(YBb tab ns cap i(n2w o)56 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia])ltac:(lia)(eq_sym E)).
- intro E;exact(YBb tab ns cap i(n2w o)72 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia])ltac:(lia)(eq_sym E)).
- intro E;exact(YeH7 ns i root' o 0 O ltac:(lia)O0 E). }
unfold YfZ in Tag,Val;rewrite Away in Tag,Val by lia.
exact(Alloc i v I Tag Val).
- assert(Many':1<w2n pos)by lia.
destruct(Ycz6 s t tab ns ord root(n2w(Yaw r))pos cap live tag Index C T Run)as(leaf&L&Tg&_&M).
assert(D:leaf<>root)by(intro E;apply(Yd4c _ _ _ _ _ _ _ _ _ _(conj Index(conj Links Entries))Many');now rewrite<-E).
pose proof Index as(_&_&_&_&_&_&_& (Ordered&_&BoundLive&Leaves) &_).
assert(Pos16:w2n(YgE(memory s)ns leaf 16)<=cap)by exact(proj1(Leaves leaf L Tg)).
assert(Tags:forall i,live i ->memory s(Yb6 ns i(n2w 24))=Word(tag i))by(intros i Li;exact(proj1(proj1(Ordered i Li)))).
pose proof(YeHK s t tab leaf ns ord cap root bits live tag next owns(YeHr s tab 40 ns Ns)(YeHr s tab 48 ord Ord48)R BoundLive Pos16 Links Tags L D ltac:(lia)M Alloc)as At.
pose proof Ready as(_&_&_&_&Ak&_).
destruct(Yd4g s t r pos next live tag slots root Ak Many' Row C T Run)as(leaf' &_&_&_&Post).
exact(YeHX t r _ _ _ _ _ _ _ owns Post At).
Qed.
End Q2z.
Module Qks.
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
Import QN QT Qaa Qbe Qf0 QaZ QZ Qae Qad QaQ Qau QWO Q0p QZ7.
Import alignment.
Import Qat QcU Qpa Q7H QNP Qfu Qvg Qkk Qa9 Qau Qbg Qfg Qaa QaL QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YeHt {F}(s:state 64 F)heap r(R:word 64->N->Prop):=Yaw r=32/\YaT s heap r/\Yau R r/\Yhr s(Yo r)(n2w 32*n2w 8)%w(fun l=>R l 24).
Lemma YeHu b len b' len'(a a':word 64):YU b len b' len' ->YD b len a ->YD b' len' a' ->a<>a'.
Proof. unfold YU,YD;intros Ap C C' ->;lia. Qed.
Lemma regions_kept {F}(s t:state 64 F)heap stop R out:Y8X s heap R out ->Yn t stop ->aligned 3 stop ->w2n heap<=w2n stop<=w2n Yy -> (forall b len a,R b len ->YD b len a ->memory t a=memory s a) ->Y8X t stop R out.
Proof.
intros(Below&Data&Disj&Formed&Ro&_&_&_)Ht At Bound Keep.
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
split;[intros b len H;destruct(Below b len H);lia|split;[exact(YeHl s t out R heap Below Data Keep)|]].
split;[exact Disj|split;[|split;[exact Ro|split;[exact Ht|split;[exact At|lia]]]]].
intros l Rl;destruct(Formed l Rl)as(d&u&c&Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_&_&L3).
assert(Room:w2n l+24<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
apply(YeHo s t out l d u c Room);[|exact Sl].
intros off In;exact(Keep l 24 _ Rl(YeHp l off In Room)).
Qed.
  Lemma YXk {F}(s:state 64 F)hp r bits owns:bits=(n2w(Yaw r)*n2w 8)%w ->YaT s hp r ->Yhr s(Yo r)bits owns ->YmE s(Yo r)owns.
Proof.
intros -> (Ready& [Empty|(pos&next&live&tag&slots&root&P&Row)])Owned;[left;exact Empty|right].
pose proof(YeHY s r pos next live tag slots root _ owns Row Owned)as Alloc.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound& (Index&_) &_).
pose proof Lay as(_&_&_&_&_&Len&_&_&Ns&_).
pose proof Index as(_&_&_&_&_&_&Root& (Ordered&Top&_) &_).
exists(n2w(Yaw r)),(array_nodes(table_arrays_at r)),root,live,tag.
split;[exact Len|split;[exact Ns|split;[exact Root|split;[exact Ordered|split;[exact Top|split]]]]].
- intros i Li E;pose proof(Bound i Li)as B;rewrite E in B;change(0<0<w2n next)in B;lia.
- intros i v Li Ti Val;apply(Alloc i v(Bound i Li));[|exact Val].
destruct(Ordered i Li)as((Tg&_) &_);unfold YfZ in*;rewrite Tg,Ti;reflexivity.
Qed.
  Lemma Y0q {F}(s t:state 64 F)hp r bits owns:YaT s hp r ->memaddrs t=memaddrs s -> (forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->Yhr s(Yo r)bits owns ->Yhr t(Yo r)bits owns.
Proof.
intros((_&_&_& (_&_&_&_&_&pos&next&live&slots&Lay&Head&_&_&Nx&_)) &_)Dom Same(ns0&nx0&S40&S64&Rows).
pose proof Lay as((TR&NR&OR) &_&_&_&_&_&_&_&Ns&_).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as H64.
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(E40:ns0=array_nodes(table_arrays_at r))by(destruct Ns as[_ N];destruct S40 as[_ A];unfold Yl in*;rewrite N in A;injection A as<-;reflexivity).
assert(E64:nx0=next)by(destruct H64 as[_ N];destruct S64 as[_ A];unfold Yl in*;rewrite N in A;injection A as<-;reflexivity).
subst ns0 nx0.
assert(Hdr:forall off(x:word 64),off+8<=88 ->Yan s(Yo r)off x ->Yan t(Yo r)off x).
{ intros off x O[D G];split;[rewrite Dom;exact D|unfold Yl in*;rewrite Same with(b:=Yo r)(len:=88);[exact G|unfold YV,YIi,Yr5;left;split;reflexivity|]].
unfold YD;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists(array_nodes(table_arrays_at r)),next;split;[exact(Hdr 40 _ ltac:(lia)Ns)|split;[exact(Hdr 64 next ltac:(lia)H64)|]].
intros i v I Tag Val;change(0<w2n next<=Yde(table_arrays_at r))in Nx.
set(ns:=array_nodes(table_arrays_at r))in*;set(cap:=Yde(table_arrays_at r))in*.
assert(Ib:w2n i<=cap)by lia.
assert(Room:w2n ns+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Cell:forall o,o+8<=32 ->memory t(Yb6 ns i(n2w o))=memory s(Yb6 ns i(n2w o))).
{ intros o O8;assert(Ow:w2n(n2w o:word 64)=o)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(o<18446744073709551616);lia]).
apply Same with(b:=ns)(len:=(cap+1)*32);[unfold YV,YIi,Yr5;right;right;left;split;reflexivity|].
unfold YD;rewrite(YsI ns i(n2w o)cap Room Ib)by lia;rewrite Ow;lia. }
unfold YfZ in Tag,Val;rewrite Cell in Tag,Val by lia;exact(Rows i v I Tag Val).
Qed.
Lemma YeHv {F}(s:state 64 F)tab bits(owns owns':word 64->Prop): (forall v,owns v ->owns' v) ->Yhr s tab bits owns ->Yhr s tab bits owns'.
Proof. intros W(ns&nx&A&B&Rows);exists ns,nx;split;[exact A|split;[exact B|intros i v I T V;exact(W _(Rows i v I T V))]]. Qed.
  Lemma Yjz {F}(s:state 64 F)hp r c k:YaT s hp r ->YV r c k ->w2n c+k<=w2n hp.
Proof.
intros((_&_&Wide& (_&_&_&_&End&pos&next&live&slots&Lay&_)) &_)Seg.
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YV,YIi,Yr5 in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Qat.table_stride in*;lia.
Qed.
  Lemma YeHw {F}(s t:state 64 F)heap stop r(R R':word 64->N->Prop):YeHt s heap r R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) -> (forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->YeHt t stop r R'.
Proof.
intros(B32&Row&Apart&Owned)Le Dom Be Keep Ext Mono.
assert(Same:forall c k a,YV r c k ->YD c k a ->memory t a=memory s a).
{ intros c k a Seg Ca;pose proof(Yjz s heap r c k Row Seg)as Below.
apply Keep;[|unfold YD in Ca;lia].
intros b len Rb;exact(YeHe b len c k a(Apart b len c k Rb Seg)(proj1 Ca)(proj2 Ca)). }
split;[exact B32|split;[exact(Ysp t heap stop r(Yfc s t heap r Row Dom Be Same)Le)|split]].
- intros b len c k R'b Seg;destruct(Ext b len R'b)as[Rb|High];[exact(Apart b len c k Rb Seg)|].
pose proof(Yjz s heap r c k Row Seg);right;lia.
- exact(YeHv t _ _ _ _ Mono(Y0q s t heap r _ _ Row Dom Same Owned)).
Qed.
      End Qks.
Module QaxM.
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
Import QT QN QFU QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaZp QaM QaX QaE QaQ Qx2 Qarv Qat Qyg.
Definition Yzi {F}(s:state 64 F)log count outer prior:=forall i,w2n i<count ->Yl s(YhU log i)0=Word(Yo outer) ->Yl s(YhU log i)16<>Word(n2w 0) ->exists ptr,Yl s(YhU log i)24=Word ptr/\YgF prior ptr.
Lemma YeHx {F}(s:state 64 F)log count outer prior row sources:Yzi s log count outer prior ->Yo row=Yo outer -> (forall ptr,YgF prior ptr ->YgF sources ptr) ->Yzi s log count row sources.
Proof.
intros Old Id Grow i In T Flag;rewrite Id in T;destruct(Old i In T Flag)as(ptr&V&Own);exists ptr;auto.
Qed.
Theorem YeHy {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret outer prior:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->w2n log+YP<=dimword 64 ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->Yzi s log(w2n n)outer prior -> (table=Word(Yo outer) ->Ye31 deleting flag<>Word(n2w 0) ->exists ptr,old=Word ptr/\YgF prior ptr) ->reached root start(Ye33 deleting tail)s ->evaluate(Ye33 deleting tail,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ Yzi z log(w2n n+1)outer prior.
Proof.
intros J N Room Fit T K O Past New At Run.
destruct(Ye34 root start s t deleting tail log n table copy flag old ret J N Room Fit T K O At Run)as(z&fin&Next&Eval&Exit&_& (Target&_&Present&Value) &Keep).
exists z,fin;refine(conj Next(conj Eval(conj Exit _))).
intros i Below Tab Has;destruct(N.lt_ge_cases(w2n i)(w2n n))as[L|H].
- rewrite(Keep i 0 L ltac:(lia))in Tab;rewrite(Keep i 16 L ltac:(lia))in Has;rewrite(Keep i 24 L ltac:(lia)).
exact(Past i L Tab Has).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i.
destruct(New ltac:(congruence)ltac:(congruence))as(ptr&V&Own);exists ptr;split;[congruence|exact Own].
Qed.
Import Qvg Qpa QFU Qks QcU.
Theorem YeHz {F}(en z:state 64 F)hp outer prior tab addr oldflag oldvalue deleting:code en=Yi ->Ya en(strlit "t")tab ->Ya en(strlit "key")addr ->YaT en hp outer ->Yhr en(Yo outer)(n2w(Yaw outer)*n2w 8)%w(YgF prior) ->evaluate(Yh guestFn_htab_get,en)=(Some(panSem.Return(panSem.RStruct[ValWord oldflag;ValWord oldvalue])),z) -> (deleting=true ->oldflag<>n2w 0) ->Word tab=Word(Yo outer) ->Ye31 deleting(Word oldflag)<>Word(n2w 0) ->exists ptr,Word oldvalue=Word ptr/\YgF prior ptr.
Proof.
intros C T K Row Owned Get Guard Id Nonzero;injection Id as ->.
destruct(YHP en z _ Get)as[Missing|(u&x&_&_&Found)].
- injection Missing as F0 V0;subst oldflag;destruct deleting;[exfalso;exact(Guard eq_refl eq_refl)|exfalso;exact(Nonzero eq_refl)].
- injection Found as F1 V1;subst oldflag;exists oldvalue;split;[reflexivity|].
exact(YJ0 en z(Yo outer)addr oldvalue _ C T K(YXk en hp outer _ _ eq_refl Row Owned)Get).
Qed.
End QaxM.
Module QRv.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QU QN QT QJ Qx2 QaxM Qyg Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YeI0 off:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "r");Const(n2w off)]).
Definition YeI1:=Cmp asm.NotEqual(YeI0 16)(Const(n2w 0)).
Definition YeI2:=[Var Local(strlit "t");Var Local(strlit "key");YeI0 24].
Definition YeI3:=Call(Some(None,None))(strlit "htab_set")YeI2.
Lemma YeI4 {F}(s:state 64 F)r off x:Ya s(strlit "r")r ->eval s(YeI0 off)=Some x ->x=Val(Yl s r off).
Proof.
intros R E;cbn[YeI0 eval extra.OPT_MMAP]in E;rewrite R in E.
change(mem_load One(r+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some x)in E.
rewrite(proj1 WORD_ADD_0)in E;cbn[mem_load mem_load_f]in E;destruct(classical_dec _)in E;[now injection E|discriminate E].
Qed.
Theorem YeI5 {F}(s:state 64 F)log count i outer prior test bd ls rt:code s=Yi ->w2n i<count ->Yzi s log count outer prior ->Ya s(strlit "r")(YhU log i) ->Ya s(strlit "t")(Yo outer) ->Yl s(YhU log i)0=Word(Yo outer) ->eval s YeI1=Some(ValWord test) ->test<>n2w 0 ->QJ.entry_call s(strlit "htab_set")YeI2 bd ls rt ->let en:=set_locals ls(dec_clock s)in bd=Yh guestFn_htab_set/\Ya en(strlit "t")(Yo outer) /\ exists ptr,Ya en(strlit "value")ptr/\YgF prior ptr.
Proof.
intros C Below Hist R T Target Guard Live(vs&Args&Lookup&Clock).
assert(Flag:Yl s(YhU log i)16<>Word(n2w 0)).
{ intro Zero;change(eval s(Cmp asm.NotEqual(YeI0 16)(Const(n2w 0)))=Some(ValWord test))in Guard.
cbn[eval]in Guard;fold(eval s(YeI0 16))in Guard.
destruct(eval s(YeI0 16))as[x|]eqn:E in Guard;[|discriminate Guard].
rewrite(YeI4 s _ _ x R E),Zero in Guard;injection Guard as<-;apply Live;reflexivity. }
destruct(Hist i Below Target Flag)as(ptr&Old&Own).
unfold YeI2 in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "t")))with(FLOOKUP(locals s)(strlit "t"))in Args;rewrite T in Args.
destruct(eval s(Var Local(strlit "key")))as[k|]eqn:K in Args;destruct(eval s(YeI0 24))as[v|]eqn:E in Args;try discriminate Args.
rewrite(YeI4 s _ _ v R E),Old in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
split;[reflexivity|split;[reflexivity|exists ptr;split;[reflexivity|exact Own]]].
Qed.
End QRv.
Module QN0.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QU QN QT QJ Qx2 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRv QnT QaC QaZ Qab.
Definition YeI6:=Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]:prog 64.
Definition YeI7:=If YeI1 YeI3 YeI6.
Definition undo_key:=Dec(strlit "key")One(YeI0 8)YeI7.
Definition YeI8:=Dec(strlit "t")One(panLang.Load One(Var Local(strlit "r")))undo_key.
Definition YeI9:=Dec(strlit "r")One Yd33 YeI8.
Lemma YeIA:journal_body=Seq(Assign Global journal_key(Op asm.Sub[Var Global journal_key;Const(n2w 1)]))YeI9.
Proof. reflexivity. Qed.
Theorem YeIB {F}(s t:state 64 F)log n:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n ->evaluate(journal_body,s)=(None,t) ->let i:=(n-n2w 1)%w in let slot:=YhU log i in exists en fin,w2n i+1=w2n n/\Ya en(strlit "r")slot/\ FLOOKUP(locals en)(strlit "t")=Some(Val(Yl s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(Yl s slot 8)) /\ memory en=memory s/\code en=code s/\Yj en=Yj(set_global journal_key(ValWord i)s) /\globals en=globals s|+(journal_key,ValWord i) /\ reached journal_body s YeI7 en/\evaluate(YeI7,en)=(None,fin) /\Yj t=Yj fin.
Proof.
intros J N Pos Run;cbn zeta;rewrite YeIA in Run.
destruct(Ya5 _ _ _ _ Run)as(mid&Dec&Tail).
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
pose proof Dec as Step;rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as<-|discriminate Dec].
set(i:=(n-n2w 1)%w)in*;set(u:=set_global journal_key(ValWord i)s)in*.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact J).
assert(Nu:FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord i))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yd3 _ _ _ _ _ _ Tail)as(r&after&Er&Tr& ->);rewrite(Yd35 u log i Ju Nu)in Er;injection Er as<-.
set(slot:=YhU log i)in*;set(a:=set_var(strlit "r")(ValWord slot)u)in*.
destruct(Yd3 _ _ _ _ _ _ Tr)as(tab&endtab&Et&Tt& ->).
assert(R:Ya a(strlit "r")slot)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof Et as LoadTable;cbn[eval]in Et;rewrite R in Et;change(mem_load One slot(memaddrs a)(memory a)(structs a)=Some tab)in Et.
cbn[mem_load mem_load_f]in Et;destruct(classical_dec _)in Et;[injection Et as<-|discriminate Et].
set(b:=set_var(strlit "t")(Val(memory a slot))a)in*.
destruct(Yd3 _ _ _ _ _ _ Tt)as(key&fin&Ek&Tk& ->).
assert(Rb:Ya b(strlit "r")slot)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
rewrite(YeI4 b slot 8 key Rb Ek)in Tk.
exists(set_var(strlit "key")(Val(Yl b slot 8))b),fin.
split;[unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1+1=w2n n);lia|].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Rb|split;[unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold Yl;rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|exact(conj Tk eq_refl)]]]]]].
rewrite YeIA;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Step]|apply dec_run;[exact(Yd35 u log i Ju Nu)|reflexivity]]|apply dec_run;[exact LoadTable|reflexivity]]|].
apply dec_run;[rewrite<-(YeI4 b slot 8 key Rb Ek);exact Ek|reflexivity].
Qed.
End QN0.
Module QaxN.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QU QN QT QJ Qx2 QaxM Qyg Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QN0 QRv QnT Qab QaA Qdi.
Theorem YeIC {F}(s t:state 64 F)log n outer prior key:code s=Yi ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n ->Yzi s log(w2n n)outer prior ->let slot:=YhU log(n-n2w 1)%w in Yl s slot 0=Word(Yo outer) ->Yl s slot 8=Word key ->evaluate(journal_body,s)=(None,t) ->exists en fin rv,Ya en(strlit "t")(Yo outer) /\Ya en(strlit "key")key/\Yj en=Yj(set_global journal_key(ValWord(n-n2w 1)%w)s) /\Yj t=Yj fin/\ ((reached journal_body s(Yh guestFn_htab_del)en/\evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) \/ (reached journal_body s(Yh guestFn_htab_set)en/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\ exists ptr,Yl s slot 24=Word ptr/\Ya en(strlit "value")ptr/\YgF prior ptr)).
Proof.
intros C J N Pos Past slot Tab Key Run.
destruct(YeIB s t log n J N Pos Run)as(st&last&Below&R&T&K&Mem&Code&Initial&G&At&Choice&Exit).
fold slot in R,T,K;rewrite Tab in T;rewrite Key in K.
rewrite evaluate_eqn in Choice;cbn[YeI7 evaluate_body]in Choice;destruct(eval st YeI1)as[[[test]| |]|]eqn:Guard in Choice;try discriminate Choice.
pose proof(branch_run YeI1 YeI3 YeI6 st test Guard)as Branch.
destruct(negb(bool_decide(test=n2w 0)))eqn:Flag in Branch,Choice.
- destruct(YbP _ _ _ _ _ Choice Logic.I)as(vs&body&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(Enter:QJ.entry_call st(strlit "htab_set")YeI2 body ls rt)by(exists vs;exact(conj Args(conj Look(YkD _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
assert(History:Yzi st log(w2n n)outer prior)by(unfold Yzi,Yl;rewrite Mem;exact Past).
assert(Tgt:Yl st slot 0=Word(Yo outer))by(unfold Yl;rewrite Mem;exact Tab).
apply Bool.negb_true_iff in Flag;assert(Live:test<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(YeI5 st log(w2n n)(n-n2w 1)%w outer prior test body ls rt ltac:(congruence)ltac:(lia)History R T Tgt Guard Live Enter)as(-> &Targ&ptr&V&Own).
unfold YeI2 in Args;cbn[extra.OPT_MMAP]in Args;change(eval st(Var Local(strlit "t")))with(FLOOKUP(locals st)(strlit "t"))in Args;change(eval st(Var Local(strlit "key")))with(FLOOKUP(locals st)(strlit "key"))in Args;rewrite T,K in Args.
destruct(eval st(YeI0 24))as[v|]eqn:Loaded in Args;[|discriminate Args];rewrite(YeI4 st slot 24 v R Loaded)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;refine(conj Targ(conj _(conj Initial(conj Exit(or_intror(conj Site(conj Ev(ex_intro _ ptr(conj _(conj V Own))))))))));[reflexivity|].
change(Some(Val(Yl st slot 24))=Some(ValWord ptr))in V;unfold Yl in V;rewrite Mem in V;now injection V.
- destruct(YbP _ _ _ _ _ Choice Logic.I)as(vs&body&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(Enter:QJ.entry_call st(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]body ls rt)by(exists vs;exact(conj Args(conj Look(YkD _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;refine(conj _(conj _(conj Initial(conj Exit(or_introl(conj Site Ev))))));reflexivity.
Qed.
End QaxN.
Module QVI.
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
Import Parameters SourceSemantics.
Import alignment.
Import QN QT Qab QgM Qjy QJ QaQ QZ7 QWO.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Local Definition loc x:=Var Local(strlit x):exp 64.
Definition YeID:prog 64:=Seq(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)]) (Call(Some(None,None))(strlit "htab_set")[loc "t";loc "slot";loc "l"]).
Definition YeIE:prog 64:=Assign Local(strlit "l")(RField 1(loc "m")).
Definition YeIF:prog 64:=If(Cmp Equal(RField 0(loc "m"))(Const(n2w 0)))YeID YeIE.
Definition YeIG:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[loc "l";Const(n2w 40);loc "idx"] (Seq(Store(Op Add[loc "e";Const(n2w 8)])(loc "new_value"))(panLang.Return(Const(n2w 0)))).
Definition YU6:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[loc "t";loc "slot"] (Dec(strlit "l")One(Const(n2w 0))(Seq YeIF YeIG)).
Example write_body_shape:Yh guestFn_add_storage_write=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Dec(strlit "t")One(panLang.Load One(Op Add[loc "ad";Const(n2w 0)]))YU6).
Proof. vm_compute;reflexivity. Qed.
Lemma inv_frame {F}(s t:state 64 F)heap tab R out:Yj t=Yj s ->YeHn s heap tab R out ->YeHn t heap tab R out.
Proof. intros Fr I;change(YeHn(Yj t)heap tab R out);rewrite Fr;exact I. Qed.
Lemma Yke {F}(s:state 64 F)x v k:k<>x ->FLOOKUP(locals(set_var x v s))k=FLOOKUP(locals s)k.
Proof. intro N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YnZ {F}(s:state 64 F)x v:FLOOKUP(locals(set_var x v s))x=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Example new_decl:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)).
Proof. vm_compute;reflexivity. Qed.
Example YeIH:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Example upsert_decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)).
Proof. vm_compute;reflexivity. Qed.
      End QVI.
Module QaxO.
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
Import QN QT Qbe Qf0 Q1d QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition remove_guard:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))panLang.Skip.
Definition YeII:prog 64:=If(Cmp Equal(panLang.Load One(Op Add[RField 1(Var Local(strlit "sl"));Const(n2w 8)]))(Const(n2w 0))) (Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "slot")])panLang.Skip.
Definition YeIJ:prog 64:=Call(Some(None,None))(strlit "bal_list_remove_idx")[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")].
Definition YeIK:prog 64:=DecCall(strlit "sl")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")] (Seq remove_guard(Seq YeIJ(Seq YeII(panLang.Return(Const(n2w 0)))))).
Example remove_decl:FLOOKUP Yi(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_list_remove_idx,One)).
Proof. vm_compute;reflexivity. Qed.
Example del_decl:exists ps,FLOOKUP Yi(strlit "htab_del")=Some(ps,(Yh guestFn_htab_del,One)) /\ ps=[(strlit "t",One);(strlit "key",One)].
Proof. eexists;split;[vm_compute;reflexivity|reflexivity]. Qed.
Lemma YeIL {F}(s t:state 64 F)e:evaluate(panLang.Return e,s)<>(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];discriminate. Qed.
Lemma YeIM {F}(s t:state 64 F)e r:evaluate(panLang.Return e,s)=(r,t) ->Yj t=Yj s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];intro E;injection E as _<-;reflexivity. Qed.
End QaxO.
Module QR8.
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
Import QN QT Qbe Qf0 QaQ Qau Q0p QZ7.
Import alignment.
Import Qat QcU QNP Qfu Qa9.
Import Qkk Qpa.
Import Qks.
Import QN QT Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qks Qjy.
Import QaxO.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YeIN {F}(s:state 64 F)heap(rows:word 64->table_instance->Prop)(R:word 64->N->Prop):= (forall rec r,rows rec r ->memory s rec=Word(Yo r) /\memaddrs s rec/\YeHt s heap r R/\ outside_regions R rec/\88<=w2n rec/\w2n rec+24<=w2n heap) /\ (forall rec r rec' r',rows rec r ->rows rec' r' ->(forall c k,YV r c k ->YU rec' 24 c k) /\ (Yo r=Yo r' ->rec=rec' /\r=r') /\(Yo r<>Yo r' ->Yau(YV r')r)).
Definition YeIO {F}(s:state 64 F)heap rows R out:=YeIN s heap rows R/\Y8X s heap R out.
Definition Y2f(rows:word 64->table_instance->Prop)rec0 r1:word 64->table_instance->Prop:=fun rec r=>(rec<>rec0/\rows rec r) \/(rec=rec0/\r=r1).
Lemma YCN {F}(s:state 64 F)hp r c k:YaT s hp r ->YV r c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(Yjz s hp r c k Row Seg)as B.
destruct Row as((Base&_&Wide& (Min&_&_&_&End&pos&next&live&slots&Lay&_)) &_).
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YV,YIi,Yr5 in Seg;unfold sourceBase in Base;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yde,Qat.table_stride in*;nia.
Qed.
Lemma YeIP {F}(s t:state 64 F)heap stop rows(R R':word 64->N->Prop):YeIN s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) -> (forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->YeIN t stop rows R'.
Proof.
intros(Rows&Pairs)Le Dom Be Keep Ext Mono;split;[|exact Pairs].
intros rec r H;destruct(Rows rec r H)as(G&Ma&St&Out&B1&B2).
split;[rewrite Keep by(first[exact Out|lia]);exact G|split;[rewrite Dom;exact Ma|split;[exact(YeHw s t heap stop r R R' St Le Dom Be Keep Ext Mono)|]]].
split;[|lia].
intros b len R'b;destruct(Ext b len R'b)as[Rb|High];[exact(Out b len Rb)|left;lia].
Qed.
  Lemma YeIQ {F}(s t:state 64 F)heap stop rows R rec0 r0 r1:let a0:=table_arrays_at r0 in YeIN s heap rows R ->rows rec0 r0 ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->YoY base bytes(Yo r0)(array_keys a0)(array_nodes a0)(array_order a0)(Yde a0)(Qat.table_stride r0) ->YD base bytes x ->memory t x=memory s x) ->YeHt t stop r1 R ->Yo r1=Yo r0 -> (forall c k,YV r1 c k ->YV r0 c k \/w2n heap<=w2n c) ->YeIN t stop(Y2f rows rec0 r1)R.
Proof.
intros a0(Rows&Pairs)H0 Le Dom Be Frame St1 Addr Segs.
destruct(Rows rec0 r0 H0)as(G0&M0& (_&Row0&_) &_&_&_).
assert(RecKeep:forall rec r,rows rec r ->memory t rec=memory s rec).
{ intros rec r H;destruct(Rows rec r H)as(_&_&_&_&B1&B2).
apply(Frame rec 24 rec B1 ltac:(lia)B2);[|unfold YD;lia].
apply(proj1(YfV(fun b n=>b=rec/\n=24)r0));[|split;reflexivity].
intros b n c k(-> & ->)Seg;exact(proj1(Pairs rec0 r0 rec r H0 H)c k Seg). }
split.
- intros rec r[(Ne&H)|(-> & ->)].
+destruct(Rows rec r H)as(G&Ma& (B32&Row&Ap&Ow) &Out&B1&B2).
assert(Na:Yo r0<>Yo r)by(intro E;destruct(proj1(proj2(Pairs rec0 r0 rec r H0 H))E)as(E1&_);exact(Ne(eq_sym E1))).
assert(Same:forall c k x,YV r c k ->YD c k x ->memory t x=memory s x).
{ intros c k x Seg Cx;destruct(YCN s heap r c k Row Seg)as(C1&C2&C3).
apply(Frame c k x C1 C2 C3);[|exact Cx].
exact(proj1(YfV(YV r)r0)(proj2(proj2(Pairs rec0 r0 rec r H0 H))Na)c k Seg). }
split;[rewrite(RecKeep rec r H);exact G|split;[rewrite Dom;exact Ma|split;[|split;[exact Out|lia]]]].
split;[exact B32|split;[exact(Ysp t heap stop r(Yfc s t heap r Row Dom Be Same)Le)|split;[exact Ap|]]].
exact(Y0q s t heap r _ _ Row Dom Same Ow).
+destruct(Rows rec0 r0 H0)as(_&_&_&Out&B1&B2).
split;[rewrite(RecKeep rec0 r0 H0),G0,Addr;reflexivity|split;[rewrite Dom;exact M0|split;[exact St1|split;[exact Out|lia]]]].
- assert(Hi:forall rec r c k,rows rec r ->YV r c k ->w2n c+k<=w2n heap).
{ intros rec r c k H Seg;destruct(Rows rec r H)as(_&_& (_&Row&_) &_);exact(proj2(proj2(YCN s heap r c k Row Seg))). }
assert(Rb:forall rec r,rows rec r ->w2n rec+24<=w2n heap)by(intros rec r H;destruct(Rows rec r H)as(_&_&_&_&_&B);exact B).
intros rec r rec' r'[(Ne&H)|(-> & ->)][(Ne' &H')|(-> & ->)].
+exact(Pairs rec r rec' r' H H').
+destruct(Pairs rec r rec0 r0 H H0)as(P1&P2&P3).
split;[exact P1|split;[intro E;rewrite Addr in E;destruct(P2 E)as(E1&_);contradiction|]].
intros Na b n c k Sb Sc;rewrite Addr in Na;destruct(Segs b n Sb)as[S0|High];[exact(P3 Na b n c k S0 Sc)|].
pose proof(Hi rec r c k H Sc);right;lia.
+destruct(Pairs rec0 r0 rec' r' H0 H')as(P1&P2&P3).
split;[intros c k Sc;destruct(Segs c k Sc)as[S0|High];[exact(P1 c k S0)|pose proof(Rb rec' r' H');left;lia]|].
split;[intro E;rewrite Addr in E;destruct(P2 E)as(E1&_);exfalso;exact(Ne'(eq_sym E1))|].
intros Na b n c k Sb Sc;rewrite Addr in Na;destruct(Segs c k Sc)as[S0|High];[exact(P3 Na b n c k Sb S0)|].
pose proof(Hi rec' r' b n H' Sb);left;lia.
+destruct(Pairs rec0 r0 rec0 r0 H0 H0)as(P1&_&_).
split;[intros c k Sc;destruct(Segs c k Sc)as[S0|High];[exact(P1 c k S0)|pose proof(Rb rec0 r0 H0);left;lia]|].
split;[intros _;split;reflexivity|intros Na;contradiction].
Qed.
Lemma YeIR {F}(s:state 64 F)heap rows R rec r r':YeIN s heap rows R ->rows rec r ->rows rec r' ->r=r'.
Proof.
intros(Rows&Pairs)H H';destruct(Rows rec r H)as(G&_);destruct(Rows rec r' H')as(G' &_).
rewrite G in G';injection G' as E;exact(proj2(proj1(proj2(Pairs rec r rec r' H H'))E)).
Qed.
Lemma YeIS {F}(s:state 64 F)heap rows rows' R: (forall rec r,rows' rec r ->rows rec r) ->(forall rec r,rows rec r ->rows' rec r) ->YeIN s heap rows R ->YeIN s heap rows' R.
Proof.
intros A B(Rows&Pairs);split;[intros rec r H;exact(Rows rec r(A _ _ H))|intros rec r rec' r' H H';exact(Pairs rec r rec' r'(A _ _ H)(A _ _ H'))].
Qed.
Lemma YeIT {F}(s t:state 64 F)heap rows R out:Yj t=Yj s ->YeIO s heap rows R out ->YeIO t heap rows R out.
Proof.
intros Fr((Rows&Pairs) &Reg);split;[split;[|exact Pairs]|change(Y8X(Yj t)heap R out);rewrite Fr;exact Reg].
intros rec r H;destruct(Rows rec r H)as(G&Ma& (B&Row&Ap&Ow) &Rest).
split;[change(memory(Yj t)rec=Word(Yo r));rewrite Fr;exact G|split;[change(memaddrs(Yj t)rec);rewrite Fr;exact Ma|split;[|exact Rest]]].
split;[exact B|split;[exact(YiZ s t heap r Fr Row)|split;[exact Ap|]]].
change(Yhr(Yj t)(Yo r)(n2w 32*n2w 8)%w(fun l=>R l 24));rewrite Fr;exact Ow.
Qed.
  Example remove_body_exact:Yh guestFn_remove_storage_write=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))panLang.Skip) (Dec(strlit "t")One(panLang.Load One(Op Add[RField 1(Var Local(strlit "m"));Const(n2w 0)]))YeIK)).
Proof. vm_compute;reflexivity. Qed.
  End QR8.
Module QaxP.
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
Import QN QT QU Qix Qaa Qa1 QaA Qbe Qf0 QaZ QZ Qae Qad QaQ QZ7.
Import alignment.
Import Qat QgR Qa9 QND Qiy QlW.
Import Qfg Qbg QdQ QeE QaL QHF.
Import QN QT QU QZ Qaa Qad QQ Qae Qab Qa1 Qax QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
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
Import alignment.
Import Parameters.
Import QT QU QN Qax Qay QBQ QQ QZ Qae QiF Qaa Qad Qa1 QaA Qix Qt2 Qa7 Qbg QaZ Qap Qbe QqT QgI QeE QAI Qfg Qe6 QaL QtZ QdQ QdH QEB Qm8 Q6U QaB0 Q7T QnW QaAv QbT Qr7 QlW Q6R Qiy QlA QQM Q8I Q9j QRn Q55 QoS Q4a Q30 QaCI QpY QnD QaCL Q8N QQl QaBo Q8B QaaF QaaG QaCM QCx QaBK QaCP QaCV QabV QabK QabW QY2 QabY QaAe QaBL QZb Qab QDu QgR QwX Qa9 Qat QYL Qhl QND QabM QabT QabU QaCc QaaI QaBk QaBh QBn Q1P QEe QhM QHF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YeIU tab keys nodes order cap stride key size:Ynf tab nodes order cap ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->forall j,j<size ->let a:=byte_align(byte_offset key j)in(Yxq a keys((cap+1)*stride) /\Yxq a tab 88) /\ YbYl tab nodes cap a/\forall pos,w2n pos<=cap ->a<>Yf8 order pos.
Proof.
intros(Header&Room&Lim)(_&Q)Fit j J a.
destruct(Q a(ex_intro _ j(conj J eq_refl)))as(OH&OK&ON&OO).
split;[exact(conj OK OH)|split;[split|]].
- intros off O Eq;rewrite Eq in OH;unfold Yxq in OH;rewrite Yq in OH by(pose proof(w2n_lt nodes);lia);lia.
- intros idx off Bd O Eq;rewrite Eq in ON;unfold Yxq in ON.
assert(Ow:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(YsI nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia)Bd ltac:(lia))in ON;lia.
- intros pos Pos Eq;rewrite Eq in OO;unfold Yxq in OO;rewrite(YPT _ _ _ Lim Pos)in OO;lia.
Qed.
Lemma YeIV(a keys idx:word 64)stride size cap:Yxq a keys((cap+1)*stride) ->w2n idx<=cap ->size<=stride ->w2n a+8<=w2n keys+w2n idx*stride \/w2n keys+w2n idx*stride+size<=w2n a.
Proof. unfold Yxq;intros[L|H]I W;[left;nia|right;nia]. Qed.
Lemma YeIW {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size:code s=Yi ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 32)%w ->Yl s tab 32=panSem.Word keys ->Ya s(strlit "n") (n2w idx) ->Ya s(strlit "stride") (n2w stride) ->Ya s(strlit "klen") (n2w size) ->w2n tab+88<=w2n keys ->w2n keys+idx*stride+size<=w2n nodes ->w2n keys+idx*stride<dimword 64 ->size+32<dimword 64 ->evaluate(YaZ4,s)=(None,t) ->locals t=locals s/\ (forall off,off+8<=88 ->Yl t tab off=Yl s tab off) /\ (forall a,w2n a+8<=w2n keys+idx*stride \/w2n keys+idx*stride+size<=w2n a ->memory t a=memory s a) /\ QbT.Ybq s YaZ4(49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s Y3z=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold Y3z;cbn[eval extra.OPT_MMAP];rewrite(YdB _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t Y3z(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc&O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,Yq by(pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;rewrite Address;lia.
- pose proof(YaZ3 s Y3z(Var Local(strlit "key")) (Var Local(strlit "klen"))size C Len Fit)as Price.
replace(49+96*(size/8+size mod 8))with(11+(38+96*(size/8+size mod 8)))by lia;exact Price.
Qed.
Lemma YeIX {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->Yy9 s tab idx size stride keys nodes order pos cap ->evaluate(Y3y,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n keys+w2n idx*stride \/w2n keys+w2n idx*stride+size<=w2n a ->~YY0 nodes idx a ->a<>Yf8 order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(YdB _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(YdO _ _ _ _ _(YnG YaZ4 eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YeIW two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&Upper&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact(YbYT u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
Lemma YeIY {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n a ->~YY0 nodes next a ->a<>Yf8 order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1G in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YEg entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ2 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply YdI in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdN pre tab keys nodes order pos size stride cap).
{ unfold YdN;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YeIX pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp(Y1N pre tab keys nodes order pos size stride cap next LayoutP Ix)Tail a Above Out Entry CountDist).
Qed.
Theorem YeIZ {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value key ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall d,w2n d<size*8 ->Ydj t key d=Ydj s key d.
Proof.
intros M T V Head Next Pos Layout Above Fit Run d Width.
set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YeIU _ _ _ _ _ _ _ _(proj1 Layout)Above Fit j J)as((KO&_) & (Header&Nodes) &Ord).
pose proof Layout as(_&_&_&_&Wd&_).
pose proof(YeIV _ keys next stride size cap KO Next Wd)as Lo.
pose proof(YeIY _ _ _ _ _ _ _ _ _ _ _ _ _ M T V Head Next Pos Layout Run)as Frame.
unfold Ydj;fold j;f_equal;apply(YbYn _ _ _ _ _ Run);apply Frame;[exact Lo| |apply Ord;lia|apply Header;lia|apply Header;lia].
intros(off&In&Eq);apply(Nodes next off Next ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
Lemma YeIa tab keys nodes order cap stride key size j:Ynf tab nodes order cap ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->j<size ->Yd5E tab nodes cap(byte_align(byte_offset key j)).
Proof.
intros R S Fit J;destruct(YeIU tab keys nodes order cap stride key size R S Fit j J)as((_&Loc) &Away&_).
split;[exact Away|intro E;rewrite E in Loc;unfold Yxq in Loc;rewrite Yq in Loc by(destruct R as(Floor&_);pose proof(w2n_lt nodes);lia);lia].
Qed.
Theorem YeIb {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl successor frontier n witness d key side live tag value ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->Ydd s tab nl frontier cap stride ->nl<>n2w 0 ->YkV s nodes nl 0 successor ->YLx s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YWu t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head NZ NextLink Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges&Low&Room&_&Width&_);pose proof Ranges as(_&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite YA7 by(pose proof(w2n_lt nodes);nia);pose proof(proj1 Above)as KR;nia. }
assert(H72:forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w).
{ intros j J Eq;pose proof(proj2(proj1(YeIU tab keys nodes order cap stride key size Ranges Above SR j J)))as Where.
rewrite Eq in Where;unfold Yxq in Where;rewrite Yq in Where by(pose proof(w2n_lt keys);destruct Ranges as(Floor&_);lia);lia. }
pose proof(Yd5B s t tab nl frontier size stride keys nodes order pos cap value key ret K SR Sep H72 M T V Head NZ B Pos Lay Run)as Copy.
destruct(Yd4y s t tab nl successor frontier size stride keys nodes order pos cap value ret M T V Head NZ NextLink B Pos Lay Run)as(Keep&_).
pose proof Tree as(O&_&Bound&_).
assert(Field:forall i off,live i ->off<32 ->memory t(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite<-E;exact L|exact J]).
assert(Tr:YLx t nodes root bits cap live tag).
{ apply(Y4g s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold Ylv;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->Ydj t(stored i)q=Ydj s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite<-Eq;exact L|exact(Bound i L)]. }
split;[exact(YbcJ s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
assert(Qsame:Ydj t key d=Ydj s key d).
{ set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YeIU tab keys nodes order cap stride key size Ranges Above SR j J)as((Loc&_) & (Hdr&Node) &Ord).
unfold Ydj;fold j;f_equal;apply(YbYn _ _ _ _ _ Run).
apply(Yd5C s t tab nl frontier size stride keys nodes order pos cap value ret M T V Head NZ B Pos Lay Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n nl*stride \/w2n keys+w2n nl*stride+size<=w2n(byte_align(byte_offset key j))).
exact(YeIV _ keys nl stride size cap Loc B Width).
- intros(off&In&Eq);apply(Node nl off B ltac:(cbn[List.In]in In;lia));exact Eq.
- apply Ord;lia.
- apply Hdr;lia.
- apply H72;exact J. }
split;[now rewrite Qsame|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path&Leaf&_);destruct(Ybbn s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid&_).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
Theorem YeIc {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->Ydd s tab(n2w 0)nl cap stride ->YLx s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YWu t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges&Low&Room&_&Width&_);pose proof Ranges as(_&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite YA7 by(pose proof(w2n_lt nodes);nia);pose proof(proj1 Above)as KR;nia. }
pose proof(YbcO s t tab nl size stride keys nodes order pos cap value key ret K SR Sep ltac:(intros j J;apply(proj1(proj1(proj2(YeIU tab keys nodes order cap stride key size Ranges Above SR j J)))64);lia)M T V Head B Pos Lay Run)as Copy.
destruct(Yba7 s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run)as(Keep&_).
pose proof Tree as(O&_&Bound&_).
assert(Field:forall i off,live i ->off<32 ->memory t(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite<-E;exact L|exact J]).
assert(Tr:YLx t nodes root bits cap live tag).
{ apply(Y4g s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold Ylv;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->Ydj t(stored i)q=Ydj s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite<-Eq;exact L|exact(Bound i L)]. }
split;[exact(YbcJ s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
split;[rewrite(YeIZ s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above SR Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path&Leaf&_);destruct(Ybbn s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid&_).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
Theorem YeId {F} (s t:state 64 F)tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YbcM s tab keys nodes order root size stride pos ni nl n p d cap live tag -> (forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->YNi s nodes live tag stored bits ->YSk s nodes live tag stored bits ->Ydj s key d=Some side ->Ydj s(stored nl)d=Some side -> (forall q,w2n q<w2n d ->Ydj s(stored nl)q=Ydj s(stored witness)q) -> (forall x,tag x=bits ->below s nodes tag bits n x ->Ydj s(stored x)d=Some(negb side)) ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->evaluate(Yvo,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size(pos+n2w 1)%w cap(Ylh live ni nl)(YmI tag ni nl d bits)stored.
Proof.
intros bits stored(Layout& (Root&Tree&TL&Back&Entries) &Parent&TI&D8&D16)NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(Ylv s nodes nl 16)<=cap)by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(YbaP s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run)as Done.
pose proof Layout as(Ranges&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Tree as(Ordered&_&Bounds&_);pose proof Done as(_&_&_&_&_&_&_& (NewTree&_) &_).
pose proof Ranges as(Hdr&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap)by(destruct Parent as[(-> &_)|(V&_)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p)by(destruct Parent as[(-> &_)|(V&_)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->Ymz s nodes p n)by(intro V;destruct Parent as[(Z&_)|(_&_&H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->YbYl tab nodes cap(YbcY(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YA7;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j)by(apply YA7;pose proof(w2n_lt nodes);nia).
change(YbYl tab nodes cap(byte_align(byte_offset(stored i)j)));apply(YbYm _ _ _ _ _ Ranges);lia. }
assert(Away:YbYl tab nodes cap(YbcY key d)).
{ pose proof(proj1(proj2(Ordered n Sub)))as Bound;change(w2n(tag n)<=w2n bits)in Bound.
assert(B:w2n d/8<size)by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(YeIU tab keys nodes order cap stride key size Ranges Above SR(w2n d/8)B))). }
split;[exact Done|rewrite<-word_mul_n2w;exact(Ybcp s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T(YdB _ _ _ _ T(proj1 Ns)(proj2 Ns))I L N P K D Run)].
Qed.
Theorem YeIe {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in Yy9 s tab ni size stride keys nodes order count cap ->YLD s tab nodes order root(n2w size)pos nl cap live tag -> (forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YWu s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->YEg s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size count cap(Ylh live ni nl)(YmI tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root&Tree&TL&Back&Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts&Query&NewBit&Earlier)Room Width Above SR Head Code Bit T L N P K Run.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&Low&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yy)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(Yb6 nodes ni(n2w off))).
{ intros off Test;apply(Yba6 entry z tab nodes ni(n2w cap)d id Code eq_refl eq_refl Head Ix Ns Call);cbn[List.In];intuition congruence. }
destruct(YbYR entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yy9 pre tab ni size stride keys nodes order count cap)by exact(YacS s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YbcM pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yl z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val&DomL);split;[unfold YfZ;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold YfZ;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v&E&Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(YbYo entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call)as Bytes.
pose proof Ranges as(_&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->Ydj pre(stored i)q=Ydj s(stored i)q).
{ intros i q B Q;change(Ydj pre)with(Ydj z);unfold Ydj;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YA7;pose proof(w2n_lt nodes);nia).
apply(YbYm _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YA7 by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold Ylv;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(YbcJ s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located&Leaf&Part&Prefix&Opp).
assert(Witness:live witness)by(exact(proj1(Ybbn pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(Ywt fin tab nodes order(Yrn p ni root)size count cap(Ylh live ni nl)(YmI tag ni nl d bits)stored).
apply(YeId pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(Ydj z key d=Some side);unfold Ydj;rewrite Bytes;[exact Query|apply(proj1(proj2(YeIU tab keys nodes order cap stride key size Ranges Above SR(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(Ydj pre(stored nl)q=Ydj pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact K].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
Theorem YeIf {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side successor ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in Yy9 s tab ni size stride keys nodes order count cap ->YLD s tab nodes order root(n2w size)pos nl cap live tag -> (forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YWu s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Yan s tab 72 ni ->YkV s nodes ni 0 successor ->code s=Yi ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size count cap(Ylh live ni nl)(YmI tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root&Tree&TL&Back&Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts&Query&NewBit&Earlier)Room Width Above SR Head Link Code Bit T L N P K Run.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&Low&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yy)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(Yb6 nodes ni(n2w off))).
{ intros off Test;destruct(Yd0t entry z tab nodes ni successor d id Code eq_refl eq_refl Head IZ Link Ns Call)as(_&Dom&_);apply Dom;cbn[List.In];intuition congruence. }
destruct(Yd0u entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl Head IZ Link Ns Call)as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yy9 pre tab ni size stride keys nodes order count cap)by exact(YacS s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YbcM pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yl z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val&DomL);split;[unfold YfZ;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold YfZ;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v&E&Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(Yd5H entry z tab nodes ni successor cap d _ BI Code eq_refl eq_refl Head IZ Link Ns Call)as Bytes.
pose proof Ranges as(_&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->Ydj pre(stored i)q=Ydj s(stored i)q).
{ intros i q B Q;change(Ydj pre)with(Ydj z);unfold Ydj;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YA7;pose proof(w2n_lt nodes);nia).
apply(Yd5F _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YA7 by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold Ylv;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(YbcJ s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located&Leaf&Part&Prefix&Opp).
assert(Witness:live witness)by(exact(proj1(Ybbn pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(Ywt fin tab nodes order(Yrn p ni root)size count cap(Ylh live ni nl)(YmI tag ni nl d bits)stored).
apply(YeId pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(Ydj z key d=Some side);unfold Ydj;rewrite Bytes;[exact Query|apply(YeIa tab keys nodes order cap stride key size(w2n d/8)Ranges Above SR ltac:(apply N.Div0.div_lt_upper_bound;lia))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(Ydj pre(stored nl)q=Ydj pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact K].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
Theorem YeIg {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in Yy9 s tab ni size stride keys nodes order count cap ->YLD s tab nodes order root(n2w size)pos nl cap live tag -> (forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YWu s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 -> (YEg s tab ni(n2w cap) \/(Yan s tab 72 ni/\exists successor,YkV s nodes ni 0 successor)) ->code s=Yi ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size count cap(Ylh live ni nl)(YmI tag ni nl d bits)stored.
Proof.
intros bits stored count Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Mode Code Bit T L N P K Run.
destruct Mode as[Head|(Head&succ&Next)].
- exact(YeIe s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Code Bit T L N P K Run).
- exact(YeIf s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side succ ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Next Code Bit T L N P K Run).
Qed.
Theorem YeIh {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7P entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbXL entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(Yba7 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YEg pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YLD pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(Yba8 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(YeIc entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&_&KeyRoom&_&Width&_).
change(Ywt fin tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored).
exact(YeIe pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret(Y1N pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)ltac:(intro Eq;rewrite Eq in IS;lia)ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1)in IS;lia)LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact Bit])ltac:(apply Yat;[discriminate|exact T]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact K])Tail).
Qed.
Theorem YeIi {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag key witness side value ret:let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab next frontier cap stride ->YkV s nodes next 0 successor -> ((successor=n2w 0/\ni=frontier) \/(successor=ni/\exists tail,YkV s nodes ni 0 tail)) ->w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored.
Proof.
intros count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Link Mode B BI Dist IZ Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(YbZB entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(Yd4K entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Tag&E1&Back&KeepHeader&_).
destruct(Yd4y entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YEg pre tab ni(n2w cap) \/ (Yan pre tab 72 ni/\ exists tail,YkV pre nodes ni 0 tail)).
{ destruct Mode as[(-> & ->)|(-> &tail&Val)].
- left;intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as(Read&D);split;[unfold YfZ;change(memory pre)with(memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YLD pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(KeepHeader 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(YeIb entry z tab keys nodes order pos size stride cap root next successor frontier n witness d key side live tag value(ValWord next)Lay Head LZ Link Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&_&KeyRoom&_&Width&_).
change(Ywt fin tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored).
exact(YeIg pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret(Y1N pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)Dist IZ LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact Bit])ltac:(apply Yat;[discriminate|exact T]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact K])Tail).
Qed.
Theorem YeIj {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>QnD.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag[]root ->w2n frontier+2<=cap ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->YEQ s ns bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YSK tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YsP t r(pos+n2w 1)%w((ni+n2w 1)%w)(Ylh live ni frontier)(YmI tag ni frontier d bits)[](Yrn p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_&NR&OR) &_);change(w2n Yy)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yq by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yq by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold YuK in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> &_)|(J&_)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(Ybd0 s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt&Ht).
pose proof(Yd0x s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(YeIh s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&Pt&St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YcUW t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold YuK;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
Theorem YeIk {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=YUU frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>QnD.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->YEQ s ns bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YSK tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YsP t r(pos+n2w 1)%w(YVd frontier rest)(Ylh live ni i)(YmI tag ni i d bits)(tl rest)(Yrn p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct(Yd59 s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(LayT&HT&PoolT&LinkedT&BalanceT&MaxT).
destruct(Yd5A s r pos frontier live tag i rest root Row)as(NxT&BoundT).
destruct Row as(Lay&Head& (Free&ND&All&Link&More) &Bal&Nx&Bound&Linked&Part&Prefix).
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead]Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:Ynf tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_&Nodes&End);change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:YkV s ns i 0(YrD rest))by(split;[exact Link|exact(Yd50 s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold YuK in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((YrD rest=n2w 0/\ni=frontier) \/ (YrD rest=ni/\exists tail,YkV s ns ni 0 tail)) /\ w2n ni<=cap/\ni<>i/\ni<>n2w 0/\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap/\frontier<>i/\frontier<>n2w 0/\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ]Later];subst;destruct More as(JLink&Links);unfold ni,YUU;split.
+right;split;[reflexivity|exists(YrD rest);split;[exact JLink|exact(Yd50 s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode&IB&Dist&IZ&NotLive).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct(YeIi s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(YrD rest)frontier ni n p d live tag key witness side value ret Lay(proj1 Linked)Head L Mode ltac:(lia)IB Dist IZ Room Nz NZ NotLive Dead Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&PT&ST).
split;[exact LayT|split;[exact HT|split;[exact PoolT|split;[exact BalanceT|split;[exact(conj NxT MaxT)|split;[exact BoundT|exact(conj LinkedT(conj PT ST))]]]]]].
Qed.
Theorem YeIl {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let i:=Yd5N frontier slots in let ni:=Yd5O frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>QnD.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->YEQ s ns bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YSK tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YsP t r(pos+n2w 1)%w(Yd5P frontier slots)(Ylh live ni i)(YmI tag ni i d bits)(tl(tl slots))(Yrn p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(YeIj s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(YeIk s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
Theorem YeIm {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let i:=Yd5N frontier slots in let ni:=Yd5O frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->YSK tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->Ydj s key d=Some side ->Ydj s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored leaf)q) ->lookup_path(Yvz s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->exists p,YsP t r(pos+n2w 1)%w(Yd5P frontier slots)(Ylh live ni i)(YmI tag ni i d bits)(tl(tl slots))(Yrn p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YNi s ns live tag stored(n2w(size*8)))in Parts;change(YSk s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbbE s t YjD ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(YdB s tab 40 ns T ND NV)(YdB s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEQ s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:YsP u r pos frontier live tag slots root).
{ apply(YMe s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YEQ u ns bits live tag stored n leaf d side)by(change(YEQ(Yj u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(Ymz u ns)root d p n)by(change(insertion_parent live tag(Ymz(Yj u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:Ydj u key d=Some side)by(change(Ydj(Yj u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->Ydj u key q=Ydj u(stored leaf)q)by(change(forall q,w2n q<w2n d ->Ydj(Yj u)key q=Ydj(Yj u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
pose proof(YeIl u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YMe fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.
End QaxP.
Module Q79.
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
Import QN QT QU Qaa Qa1 Qbe Qf0 Qae Qad QaQ QZ7.
Import alignment.
Import Qat QcU Q7H Qa9 QND.
Import Qbg Qeg Qpa QqF QaL.
Import QN QT QU Qaa Qad QQ Qae Qab Qa1 Qax QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QuP.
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
Import alignment.
Import Parameters.
Import QT QU QN Qax QQ Qjj Qae QiF Qaa Qad Qa1 Qt2 Qa7 Qbg Qap Qbe QgI QAI Qe6 QaL QdH Q7T QnW Qr7 Q6R QRn Q55 Q4a Q30 QnD Q8B Qy1 QsX Qab QDu QwX Qa9 Qat QYL Qhl QND QaBk QaBh Q1P QEe QhM QpN.
Import QaxP QaxI Q7H.
Import QOC QQO QaCH QVX QaxH Qabf QaxE QIc Q9c QaxD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YeIn {F}(s t:state 64 F)r pos frontier live tag slots root w key leaf ret owns:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->YSK tab(array_keys a)nodes order cap(table_stride r)key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YlI size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yps=Some(ValWord(stored leaf)) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->Yvv s nodes bits frontier owns ->YeHV t r pos frontier live tag slots root owns.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Own Key Len Width Leaf Live Tag A Path Run Alloc.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&Links&Orders) &Parts&Prefix).
change(0<w2n frontier<=cap)in Nx.
pose proof Index as(R&_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
destruct(YbcA s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w' &fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:YsP pre r pos frontier live tag slots root)by(exact(YMe s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(ValWord w))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Read:eval pre(Ye9 40)=Some(ValWord nodes))by exact(YdB pre tab 40 nodes Tu ND NV).
assert(Lb:w2n leaf<=cap)by(pose proof(Before leaf Live);lia).
assert(Nb:w2n frontier<=cap+1)by lia.
pose proof(YeHM pre fin tab nodes order cap leaf w bits frontier owns ret R Lb Nb Read Iu Vu Own Up Alloc)as Af.
pose proof(proj1(Yd5T pre fin r pos frontier live tag slots root leaf(Word w)ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
assert(Lt:YsP t r pos frontier live tag slots root).
{ apply(YMe fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post]. }
assert(At:Yvv t nodes bits frontier owns)by(change(Yvv(Yj t)nodes bits frontier owns);rewrite Frame;exact Af).
split;[left;exact Lt|exact(YeHX t r _ _ _ _ _ _ _ owns Lt At)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Kp:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(ValWord w))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Dp:Ya pre(strlit "d")d)by apply YaS.
assert(Ru:YsP pre r pos frontier live tag slots root)by(exact(YMe s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
destruct(YeIm pre fin r pos frontier live tag slots root d(Word w)key side leaf ret Low Al Pos Ru Room Above SR M Tp Dp Vp Kp Cut Tag Side Opp Earlier Path New)as(p0&PostL).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
change(YNi s nodes live tag stored(n2w(size*8)))in Parts;rewrite<-word_mul_n2w in Parts;fold bits in Parts.
assert(Dist:Ydj pre key d<>Ydj pre(stored leaf)d)by(change(Ydj s key d<>Ydj s(stored leaf)d);rewrite Side,Opp;destruct side;discriminate).
destruct(YbbE pre fin YjD nodes root bits live tag d key stored leaf ret NZ Tree Top Dp Cut Kp Tag Parts Dist Path(YdB pre tab 40 nodes Tp ND NV)(YdB pre tab 56 root Tp RD RV)New)as(u&fin2& (n&p&I&L&P&Par&Strict&_) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Tp).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Dp).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(ValWord w))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Vp).
assert(Ru2:YsP u r pos frontier live tag slots root).
{ apply(YMe s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(Ymz u nodes)root d p n)by(change(insertion_parent live tag(Ymz(Yj u)nodes)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
assert(Au:Yvv u nodes bits frontier owns)by(change(Yvv(Yj u)nodes bits frontier owns);rewrite Fr;exact Alloc).
pose proof(YeHU u fin2 r pos frontier live tag slots root n p d w ret owns Low Al Pos Ru2 Room L Ju Strict Mu Tu Du Vu Own I P Tail Au)as Af.
assert(At:Yvv t nodes bits(Yd5P frontier slots)owns).
{ change(Yvv(Yj t)nodes bits(Yd5P frontier slots)owns);rewrite Frame,<-Final;exact Af. }
assert(Lt:YsP t r(pos+n2w 1)%w(Yd5P frontier slots)(Ylh live(Yd5O frontier slots)(Yd5N frontier slots)) (YmI tag(Yd5O frontier slots)(Yd5N frontier slots)d bits)(tl(tl slots))(Yrn p0(Yd5O frontier slots)root)).
{ apply(YMe fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact PostL]. }
split;[right;exists p0,d;exact Lt|exact(YeHX t r _ _ _ _ _ _ _ owns Lt At)].
Qed.
Theorem YeIo {F}(s t:state 64 F)r pos frontier live tag slots root w key ret owns:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Ya s(strlit "key")key ->YlI size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yvv s nodes(n2w size*n2w 8)%w frontier owns ->YeHV t r pos frontier live tag slots root owns.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V Own K Width Run Alloc.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbcI entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbY2 entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmZ=Some(ValWord(n2w 0))).
{ cbn[YmZ eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yps=Some(ValWord(stored leaf))).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
assert(Rst:YsP st0 r pos frontier live tag slots root)by(apply(YMe s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row]).
assert(Mst:mapped st0)by exact(YI _ entry _ _ Call M).
assert(Tst:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl).
assert(Vst:FLOOKUP(locals st0)(strlit "value")=Some(ValWord w))by(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Kst:Ya st0(strlit "key")key)by(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
assert(Lst:Ya st0(strlit "klen")(n2w size))by(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Pst:lookup_path(Yvz st0 nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf)by(change(lookup_path(Yvz(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path).
assert(Ast:Yvv st0 nodes(n2w size*n2w 8)%w frontier owns)by(change(Yvv(Yj st0)nodes(n2w size*n2w 8)%w frontier owns);rewrite F0;exact Alloc).
apply(YeHW last);[reflexivity|].
exact(YeIn st0 last r pos frontier live tag slots root w key leaf ret owns Low Al Pos Rst Room Above SR Mst Tst Vst Own Kst Lst Width L Valid Tag Adr Pst End Ast).
Qed.
Theorem YeIp {F}(s t:state 64 F)hp r key w ret owns:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in let bits:=(n2w size*n2w 8)%w in YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpU tab hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(Qat.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Yhr s tab bits owns ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(QuP.relocated_row r hp nodes order)) /\ Yhr t tab bits owns.
Proof.
intros a tab size bits(Ready&Shape)Heap Al Lim Q M T K V Own Owned Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
pose proof(proj2(proj2 Q))as Sep.
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_&Bound&_);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ split;[left;exact(proj2(Yd4u s t hp r(Word w)ret Ready Empty M T V Run))|].
exact(YeHG s t hp r w ret owns Ready Empty M T V Own Owned Run). }
set(cap:=Yde a).
pose proof(YeHY s r pos frontier live tag slots root bits owns Row Owned)as Alloc.
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- split;[exact(Yd4x s t hp r pos frontier live tag root key(Word w)ret Ready Pos Row Full Heap Al Lim Q M T K V Run)|].
exact(YeHI s t hp r pos frontier live tag root key w ret owns Ready Pos Row Full Heap Lim M T K V Own Run Alloc).
- pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd5Q frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YuK in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,Yde in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(YeIo s t r pos frontier live tag slots root w key ret owns Base An Pos Row Room Sep KeyFit M T V Own K Width Run Alloc)as([Old|(p&d&New)] &Out).
+split;[left|exact Out].
split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+split;[left|exact Out].
pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Q79.
Module QaxQ.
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
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import Qdr QiN QaQ.
Import QcU Qpa Qyg QuP Q79 Q2z QpN QIc Q9c.
Theorem YeIq {F}(s t:state 64 F)hp outer src prior key ret:let a:=table_arrays_at outer in let bits:=(n2w(Yaw outer)*n2w 8)%w in YaT s hp outer ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yo src) ->Yaw src=32 ->Yhr s(Yo outer)bits(YgF prior) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top row,(row=outer/\top=hp \/exists nodes order,row=relocated_row outer hp nodes order/\Yn t top/\aligned 3 top) /\ YaT t top row/\Yhr t(Yo row)bits(YgF(src::prior)) /\YYY t row(src::prior).
Proof.
intros a bits Ready H Al Fit Key M T K V Width(ns&next&N&End&Rows)Run.
assert(Old:Yhr s(Yo outer)bits(YgF(src::prior))).
{ exists ns,next;refine(conj N(conj End _));intros i v I Tag Val;destruct(Rows i v I Tag Val)as(r&In&Ptr&Wide);exists r;exact(conj(or_intror In)(conj Ptr Wide)). }
assert(New:YgF(src::prior)(Yo src))by(exists src;exact(conj(or_introl eq_refl)(conj eq_refl Width))).
destruct Key as[Empty|Key].
{ destruct(Yd4u s t hp outer(Word(Yo src))ret(proj1 Ready)Empty M T V Run)as(_&R).
pose proof(YeHG s t hp outer _ ret _(proj1 Ready)Empty M T V New Old Run)as Post.
exists hp,outer;exact(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post(YeHZ t hp outer _ R Post)))). }
destruct(YeIp s t hp outer key(Yo src)ret(YgF(src::prior))Ready H Al Fit Key M T K V New Old Run)as([R|(nodes&order&top&P&A&R)] &Post).
- exists hp,outer;refine(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post _)));exact(YeHZ t hp outer _ R Post).
- exists top,(relocated_row outer hp nodes order);split;[right;exists nodes,order;auto|].
refine(conj R(conj Post _));exact(YeHZ t top _ _ R Post).
Qed.
Theorem YeIr {F}(s t:state 64 F)hp outer sources ret:let bits:=(n2w(Yaw outer)*n2w 8)%w in YaT s hp outer ->Yhr s(Yo outer)bits(YgF sources) ->code s=Yi ->Ya s(strlit "t")(Yo outer) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YaT t hp outer/\Yhr t(Yo outer)bits(YgF sources) /\YYY t outer sources.
Proof.
intros bits Row Values C T Run;destruct(YeHs s t hp outer ret _ Row Values C T Run)as(R&V).
exact(conj R(conj V(YeHZ t hp outer sources R V))).
Qed.
End QaxQ.
Module QJO.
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
Import Qa9 Qat Qbj QT QU QQ QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef QEH.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Definition YeIs target query val:prog 64:=Call(Some(None,None))(strlit "jset")[Var Local target;Var Local query;Var Local val].
Lemma YeIt {F}(s t:state 64 F)r value key target query val:mapped s ->Ya s target(Yo r) ->Ya s query key ->Ya s val value ->evaluate(YeIs target query val,s)=(None,t) ->exists en fin rv,Yj en=Yj s/\Yj t=Yj fin/\ Ya en(strlit "t")(Yo r) /\Ya en(strlit "key")key/\Ya en(strlit "value")value/\ evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin).
Proof.
intros M T K V Run.
destruct(Ydh s t None _ _ Run)as(body&ls&rt&rv&fin&Entry&Body&Frame&_).
pose proof Entry as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,K,V;rewrite T,K,V in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin,rv;exact(conj eq_refl(conj Frame(conj eq_refl(conj eq_refl(conj eq_refl Body))))).
Qed.
End QJO.
Module QLs.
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
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef QEH.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QaWh QJO QdV QaO QaB Qax.
Definition YeIu:=YeIs(strlit "inner")(strlit "key")(strlit "v").
Definition value_store:prog 64:=Store(Var Local(strlit "v"))(Var Local(strlit "value")).
Definition YKg:prog 64:=DecCall(strlit "v")One(strlit "alloc")[panLang.Const(n2w 32)] (Seq value_store(Seq YeIu(panLang.Return(panLang.Const(n2w 0))))).
Lemma YeIv {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->exists en fin,mapped en/\locals en=locals s|+(strlit "v",ValWord hp) /\globals en=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\memaddrs en=memaddrs s/\be en=be s/\ (forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(YeIu,en)=(None,fin) /\Yj t=Yj fin.
Proof.
intros M H Fit Run;unfold YKg in Run.
destruct(YTq _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&val&z&last& [= <-] &Look&_&Call&_&Body& ->).
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(Yd8 entry z(n2w 32)val(proj1 M)eq_refl Call)as(p&P&Room&Limit& -> &Mem&G).
change(Yn s p)in P;unfold Yn in H,P;rewrite H in P;injection P as<-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaG value_store _ _ _ _ eq_refl Body)as(en&Store&Rest).
destruct(YaG YeIu _ _ _ _ eq_refl Rest)as(fin&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybr _ _ _ _ Store)as(L&Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&Byte&_);destruct(evaluate_invariants _ _ _ _ Call)as(D' &_&Byte' &_).
exists en,fin;split;[exact(YI _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(YtE b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
End QLs.
Module QaxR.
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
Import Qa9 Qat QaJ Qbh Qad QT QU QQ QN Qha Qab QaT QJ Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import QlH QiN QaE QaQ.
Import QcU Qpa Qyg Qks Qfu QNP QjR Qac QCK Qpl.
Theorem YeIw {F}(s t:state 64 F)hp log outer inner prior key value ret:let bits:=(n2w(Yaw outer)*n2w 8)%w in YaT s hp outer ->Ybl s hp inner ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer ->Yau(fun b n=>b=log/\n=YP)inner ->Yau(YV outer)inner ->mapped s ->Ya s(strlit "t")(Yo inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yhr s(Yo outer)bits(YgF prior) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YaT t top outer/\ Yhr t(Yo outer)bits(YgF prior) /\YYY t outer prior.
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K V Owned Run.
destruct(Y2i _ s s t hp log _ key value ret M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall r,Ybl s hp r ->Yau(fun b n=>b=log/\n=YP)r ->forall b len x,YV r b len ->YD b len x ->memory en x=memory s x).
{ intros r(B&W&Wide&Rep)Away b len x Seg Cell;pose proof(YcE s hp _ _ _ _ Rep B Wide b len Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg);apply Mem;unfold YD in Cell;unfold YU in*;lia. }
assert(Ready:Ybl en next inner).
{ pose proof Inner as(B&W&Wide&Rep);refine(conj B(conj W(conj Wide _)));exact(Ymt s en hp next _ _ _(table_lanes inner)_ Rep(proj1 Grow)W eq_refl Dom Byte(Old inner Inner Inside)). }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Keep:forall b n x,YV outer b n ->YD b n x ->memory t x=memory s x).
{ intros b len x Seg Cell;change(memory(Yj t)x=memory s x);rewrite Frame;transitivity(memory en x);[|exact(Old outer(proj1 Row)Outside b len x Seg Cell)].
apply(YJv en fin next inner key value rv x Ready P(proj2 Grow)Me Te Ke Ve SetRun).
pose proof(proj1 Row)as(Base&Width&Wide&Rep);destruct(YcE s hp _ _ _ _ Rep Base Wide b len Seg)as(L&Size&High);exists b,len.
refine(conj L(conj Size(conj _(conj(proj1(YfV _ _)Apart b len Seg)Cell))));lia. }
destruct(YIQ(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y2t en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq);rewrite Pt in Pq;injection Pq as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(Ysp t hp top outer(Yfc s t hp outer Row D B Keep)ltac:(lia))as R.
pose proof(Y0q s t hp outer bits _ Row D Keep Owned)as O.
exists top;split;[change(Yn(Yj t)top);rewrite Frame;exact Pt|].
assert(Span:w2n hp<=w2n top<=w2n Yy)by lia;exact(conj Aq(conj Span(conj R(conj O(YeHZ t top outer prior R O))))).
Qed.
End QaxR.
Module QKw.
Import Base.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import QT Q79 Qpa QcU QuP Qat QpN QQ Qad Qae Qa9 QU.
Open Scope N_scope.
Theorem YeIx {F}(s t:state 64 F)hp row key value ret:let a:=table_arrays_at row in let tab:=Yo row in let bytes:=Yaw row in YaT s hp row ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpU tab hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride row)key bytes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp row \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row row hp nodes order).
Proof.
intros a tab bytes R H Al Hi Q M T K V Run.
assert(Values:Yhr s tab(n2w bytes*n2w 8)%w(fun _=>True)).
{ destruct(proj1 R)as(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&Head&_).
pose proof Lay as(_&_&_&_&_&_&_&_&Nodes&_).
exists(array_nodes a),next;split;[exact Nodes|split;[apply Head;right;left;reflexivity|intros i v Low Tag Val;exact Logic.I]]. }
exact(proj1(YeIp s t hp row key value ret(fun _=>True)R H Al Hi Q M T K V Logic.I Values Run)).
Qed.
End QKw.
Module QaxS.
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
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdr QlH QiN QaE QZ QaQ.
Import QcU QuP QpN QIc Qks Qfu QNP QjR Qac QKw.
Theorem YeIy {F}(s t:state 64 F)hp log outer key value ret:let a:=table_arrays_at outer in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yo row=Yo outer/\ Yaw row=Yaw outer/\YaT t top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(Y2i _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YV outer b len ->YD b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjz s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YD in Cell;unfold YU in*;lia. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:YeB en(Yo outer) \/YpU(Yo outer)next(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)).
{ destruct Query as[Empty|Query].
- left;unfold YeB,Yl in*;rewrite(Old(Yo outer)88);[exact Empty|left;auto|].
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:YaT en next outer)by exact(Ysp en hp next outer(Yfc s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YIQ(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y2t en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(After:exists r,Yo r=Yo outer/\Yaw r=Yaw outer/\YaT fin top r).
{ destruct Q as[Z|Res].
- exists outer;split;[reflexivity|split;[reflexivity|]];apply(Ysp fin next top outer);[exact(proj2(Yd4u en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia].
- destruct(YeIx en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Same|(ns&ord&ht&Ht&_&Moved)].
+exists outer;exact(conj eq_refl(conj eq_refl(Ysp fin next top outer Same More))).
+unfold Yn in Ht,Pt;rewrite Pt in Ht;injection Ht as<-.
exists(relocated_row outer next ns ord);exact(conj eq_refl(conj eq_refl Moved)). }
destruct After as(r&Id&Width&Done);exists top,r;split;[change(Yn(Yj t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(YiZ fin t top r Frame Done)))));lia.
Qed.
End QaxS.
Module QaxT.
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
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import Qdr QiN QaE QaQ.
Import QcU Qpa Qyg QpN Qks QaxR QaxS.
Theorem YeIz {F}(s t:state 64 F)hp log outer inner pre post key value ret:let bits:=(n2w(Yaw outer)*n2w 8)%w in YaT s hp outer ->YaT s hp inner ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer ->Yau(fun b n=>b=log/\n=YP)inner ->Yau(YV outer)inner ->mapped s ->Ya s(strlit "t")(Yo inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> (YeB s(Yo inner) \/YpU(Yo inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(Yde(table_arrays_at inner))(table_stride inner)key(Yaw inner)) ->Yhr s(Yo outer)bits(YgF(List.app pre(inner::post))) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top updated,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YaT t top outer/\ Yo updated=Yo inner/\Yaw updated=Yaw inner/\YaT t top updated/\ Yhr t(Yo outer)bits(YgF(List.app pre(updated::post))) /\YYY t outer(List.app pre(updated::post)).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K V Q Owned Run.
destruct(YeIw s t hp log outer inner(List.app pre(inner::post))key value ret Row(proj1 Inner)H Fit Bound J Cap Outside Inside Apart M T K V Owned Run)as(top&Pt&Al&Size&R&O&I).
destruct(YeIy s t hp log inner key value ret Inner H Fit Bound J Cap Inside Q M T K V Run)as(endp&updated&P&_&_&Addr&Width&Done).
unfold Yn in P,Pt;rewrite Pt in P;injection P as<-.
assert(Change:forall v,YgF(List.app pre(inner::post))v ->YgF(List.app pre(updated::post))v).
{ intros v(src&In&Id&W);apply List.in_app_iff in In as[L|[E|Rest]].
- exists src;split;[apply List.in_or_app;left;exact L|auto].
- subst src;exists updated;split;[apply List.in_or_app;right;left;reflexivity|split;congruence].
- exists src;split;[apply List.in_or_app;right;right;exact Rest|auto]. }
pose proof(YeHv t(Yo outer)bits _ _ Change O)as Registry.
exists top,updated;exact(conj Pt(conj Al(conj Size(conj R(conj Addr(conj Width(conj Done(conj Registry(YeHZ t top outer _ R Registry))))))))).
Qed.
End QaxT.
Module QaxU.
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
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdr QlH QiN QaE QZ QaQ.
Import QcU QuP QpN QIc Qks Qfu QNP QjR Qac QKw Q3R QCK.
Theorem YeJ0 {F}(s t:state 64 F)hp log outer key value ret:let a:=table_arrays_at outer in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yo row=Yo outer/\ Yaw row=Yaw outer/\YaT t top row/\(forall b n,w2n b+n<=w2n hp ->Yau(fun c len=>c=b/\len=n)outer ->Yau(fun c len=>c=b/\len=n)row) /\ (forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YU b n log YP ->Yau(fun c len=>c=b/\len=n)outer ->YD b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(Y2i _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YV outer b len ->YD b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjz s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YD in Cell;unfold YU in*;lia. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:YeB en(Yo outer) \/YpU(Yo outer)next(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)).
{ destruct Query as[Empty|Query].
- left;unfold YeB,Yl in*;rewrite(Old(Yo outer)88);[exact Empty|left;auto|].
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:YaT en next outer)by exact(Ysp en hp next outer(Yfc s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YIQ(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y2t en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(After:exists r,Yo r=Yo outer/\Yaw r=Yaw outer/\YaT fin top r/\(forall b n,w2n b+n<=w2n hp ->Yau(fun c len=>c=b/\len=n)outer ->Yau(fun c len=>c=b/\len=n)r)).
{ destruct Q as[Z|Res].
- exists outer;split;[reflexivity|split;[reflexivity|split;[|auto]]];apply(Ysp fin next top outer);[exact(proj2(Yd4u en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia].
- destruct(YeIx en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Same|(ns&ord&ht&Ht&_&Moved)].
+exists outer;exact(conj eq_refl(conj eq_refl(conj(Ysp fin next top outer Same More)(fun b n _ D=>D)))).
+unfold Yn in Ht,Pt;rewrite Pt in Ht;injection Ht as<-.
exists(relocated_row outer next ns ord);refine(conj eq_refl(conj eq_refl(conj Moved _)));intros b len Below D.
apply(Yd61 fin outer next ns ord top b len(proj1 Moved));[lia|exact(D _ _ _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))]. }
destruct After as(r&Id&Width&Done&Disjoint);exists top,r;split;[change(Yn(Yj t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(conj(YiZ fin t top r Frame Done)(conj Disjoint _))))));[lia|].
intros b len x Low Size Top ApartLog Outer Cell.
change(memory(Yj t)x=memory s x);rewrite Frame;transitivity(memory en x).
- apply(YJv en fin next outer key value rv x(proj1 R)P(proj2 Grow)Me Te Ke Ve SetRun).
exists b,len;refine(conj Low(conj Size(conj _(conj _ Cell))));[lia|].
exact(proj1(YfV _ _)Outer b len(conj eq_refl eq_refl)).
- apply Mem;unfold YD in Cell;unfold YU in ApartLog;lia.
Qed.
End QaxU.
Module QaxV.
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
Import Qa9 Qat Qbh Qad QT QU QQ QN Qha Qab QaT QJ Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdr QiN QaE QaQ.
Import QcU QpN Qks Qfu QNP QaxU.
Theorem YeJ1 {F}(s t:state 64 F)hp log outer key value ret:let a:=table_arrays_at outer in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yo row=Yo outer/\ Yaw row=Yaw outer/\YaT t top row/\ (forall peer,YaT s hp peer ->Yau(fun b n=>b=log/\n=YP)peer ->Yau(YV peer)outer ->YaT t top peer/\Yau(YV peer)row).
Proof.
intros a R H Fit Bound J Cap Outside Q M T K V Run.
destruct(YeJ0 s t hp log outer key value ret R H Fit Bound J Cap Outside Q M T K V Run)as(top&row&P&A&Size&Id&Width&Done&Sep&Keep).
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj Width(conj Done _)))))).
intros peer Peer Inside Apart.
assert(Single:forall b n,YV peer b n ->Yau(fun c len=>c=b/\len=n)outer).
{ intros b n Seg c len d k[-> ->]D;exact(Apart b n d k Seg D). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Ysp t hp top peer);[|exact(proj1 Size)].
apply(Yfc s t hp peer Peer D B);intros b n x Seg Cell.
pose proof(proj1 Peer)as(Base&Wd&Wide&Rep);destruct(YcE s hp _ _ _ _ Rep Base Wide b n Seg)as(Low&Len&High).
apply(Keep b n x Low Len High);[specialize(Inside _ _ _ _(conj eq_refl eq_refl)Seg);unfold YU in*;lia|exact(Single b n Seg)|exact Cell].
- intros b n c k Seg Target;exact(Sep b n(Yjz s hp peer b n Peer Seg)(Single b n Seg)b n c k(conj eq_refl eq_refl)Target).
Qed.
End QaxV.
Module QaxW.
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
Import Qa9 Qat QaJ Qbh Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdr QiN QaE QZ QaQ.
Import QcU QpN Qks Qfu QNP QLs QJO QaxU.
Lemma YeJ2 {F}(s:state 64 F)hp r(b:word64)n:YaT s hp r ->w2n b+n<=w2n(Yo r) ->Yau(fun c len=>c=b/\len=n)r.
Proof.
intros((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Bound c len d k[-> ->]Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia.
Qed.
Theorem YeJ3 {F}(s t:state 64 F)hp log inner key ret b n:YaT s hp inner ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun c len=>c=log/\len=YP)inner ->mapped s ->Ya s(strlit "inner")(Yo inner) ->Ya s(strlit "key")key -> (YeB s(Yo inner) \/YpU(Yo inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(Yde(table_arrays_at inner))(table_stride inner)key(Yaw inner)) ->88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yo inner) ->YU b n log YP ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->forall x,YD b n x ->memory t x=memory s x.
Proof.
intros Inner H Fit Bound J Cap Inside M T K Q Low Len Prefix LogApart Run.
destruct(YeIv s t hp ret M H Fit Run)as(u&last&Mu&Loc&Gl&Span&Dom&Byte&Old&Write&End).
set(next:=Yac hp(n2w 32))in*.
destruct(YeIt u last inner hp key(strlit "inner")(strlit "key")(strlit "v")Mu ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Words:forall r,Ybl s hp r ->forall b len x,YV r b len ->YD b len x ->memory en x=memory s x).
{ intros r(Base&W&Wide&Rep)c len x S Cell.
change(memory(Yj en)x=memory s x);rewrite Entry;apply Old;pose proof(YcE s hp _ _ _ _ Rep Base Wide c len S);unfold YD in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
assert(Names:globals en=globals s|+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal(@globals 64 F)Entry)Gl).
assert(Ri:YaT en next inner)by exact(Ysp en hp next inner(Yfc s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:YeB en(Yo inner) \/YpU(Yo inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(Yde(table_arrays_at inner))(table_stride inner)key(Yaw inner)).
{ destruct Q as[Z|Res].
- left;unfold YeB,Yl in*;rewrite(Words inner(proj1 Inner)(Yo inner)88);[exact Z|left;auto|].
pose proof(Yjz s hp inner(Yo inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc&Fit' &Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(YeJ0 en fin next log inner key hp rv Ri ltac:(unfold Yn;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe ltac:(change(mapped(Yj en));rewrite Entry;exact Mu)Te Ke Ve Body)as(stop&target&_&_&_&_&_&_&_&Keep).
pose proof(Yjz s hp inner(Yo inner)88 Inner(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(Yj t)x=memory s x);rewrite End,Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(YeJ2 en next inner b n Ri Prefix)Cell).
- change(memory(Yj en)x=memory s x);rewrite Entry;apply Old;unfold YD in Cell;lia.
Qed.
End QaxW.
Module QQ3.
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
Import Qcq Qa9 Qat Qbj QaL Qad QT QQ QN Qha Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QPc.
Lemma YeJ4 {F}(s t:state 64 F)name hp:mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->evaluate(YeGr name,s)=(None,t) ->Yan t hp 24(n2w 0).
Proof.
intros M H Base Fit Al Run.
destruct(Ydh s t(Some name)_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
destruct(Y6v en mid hp 32 32 4 rv M H Base Fit Al ltac:(vm_compute;reflexivity)eq_refl eq_refl Body)as(-> &top&New).
assert(After:Yzs t hp top 32 32)by(change(Yzs(Yj t)hp top 32 32);rewrite Frame;exact New).
destruct After as(Ptr&A&Span&Empty).
destruct Empty as(ks&ns&ord&half& (_&_&_&_&_&_&_&_&_&Count&_) &_);exact Count.
Qed.
End QQ3.
Module QH6.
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
Import Qa9 Qat QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QLs QHq.
Definition YFV:exp 64:=Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition YCp:prog 64:=If YFV Yq6(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m")))).
Definition YrQ:=Seq YCp YKg.
End QH6.
Module QaxX.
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
Import Qa9 Qat QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QH6.
Definition YeJ5:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")] (Dec(strlit "inner")One(panLang.Const(n2w 0))YrQ).
End QaxX.
Module QaxY.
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
Import Qa9 Qat QT QU QQ QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import Qvg SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import Qic QH6 Qa1 QaxX Qyg QcU Qks Qpa QFU QbX.
Lemma YeJ6 {F}(s t:state 64 F)hp outer prior addr ret:mapped s ->YaT s hp outer ->Yhr s(Yo outer)(n2w(Yaw outer)*n2w 8)%w(YgF prior) ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")addr ->evaluate(YeJ5,s)=(Some(panSem.Return ret),t) ->exists en fin,Yj en=Yj s/\Yj t=Yj fin/\ (forall k,k<>strlit "inner" ->k<>strlit "m" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ evaluate(YrQ,en)=(Some(panSem.Return ret),fin) /\ (eval en YFV=Some(ValWord(n2w 1)) \/exists src,List.In src prior/\Yaw src=32/\ FLOOKUP(locals en)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yo src)])).
Proof.
intros M Row Owned T Addr Run;unfold YeJ5 in Run.
destruct(YMU _ s s t _ _ _ _ _ ret(reached_root _ s)Run)as(vs&b&ls&rt&val&z&last&Args&Look&_&Get&_&Rest&Exit).
assert(Sh:shape_of val=Comb[One;One]).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate,Get in Run;destruct(_&&_)%bool eqn:G in Run;[|discriminate Run];apply Bool.andb_true_iff in G as[G1 G2];apply bool_decide_spec in G1,G2;congruence. }
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,Addr;rewrite T,Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(start:=x)in Get end.
pose proof(Ysl start z _(proj1 M)Get)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&fin&V&Body& ->);injection V as<-.
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin;refine(conj Frame(conj Exit(conj _(conj Body _)))).
- intros k N1 N2;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- assert(Name:FLOOKUP(locals en)(strlit "m")=Some val)by(unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YHP start z val Get)as[E|(u&x&_&_&E)].
+left;cbn[YFV eval];rewrite Name,E;reflexivity.
+right;destruct(YIa val Sh)as(flag&value&Pair);pose proof E as Both;rewrite Pair in Both;injection Both as Flag Value;subst x.
assert(Found:evaluate(Yh guestFn_htab_get,start)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),z))by(rewrite<-E;exact Get).
destruct(YJ0 start z(Yo outer)addr value _(proj1 M)eq_refl eq_refl(YXk s hp outer _ _ eq_refl Row Owned)Found)as(src&I&Id&Width).
exists src;split;[exact I|split;[exact Width|rewrite Name,Id;congruence]].
Qed.
End QaxY.
Module QaxZ.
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
Import Qa9 Qat QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QaxX QbX.
Definition YeJ7:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]).
Definition YeJ8:exp 64:=Cmp asm.Equal(Var Local(strlit "a"))(panLang.Const(n2w 1)).
Definition YeJ9:prog 64:=Seq(If YeJ8(Raise(strlit "StateErr")(panLang.Const(n2w 3)))Skip) (Dec(strlit "outer")One YeJ7 YeJ5).
End QaxZ.
Module Qaxa.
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
Import Qa9 Qat QaJ QaL Qad QT QN Qha Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdr QiN QaE QaQ.
Import QcU Qpa Qyg QpN.
Definition YPd {F}(s:state 64 F)hp r key:=YeB s(Yo r) \/YpU(Yo r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(table_stride r)key(Yaw r).
Lemma YeJA {F}(s t:state 64 F)hp r key:Yj t=Yj s ->YPd s hp r key ->YPd t hp r key.
Proof. intros E[Z|Q];[left;change(YeB(Yj t)(Yo r));rewrite E;exact Z|right;exact Q]. Qed.
Definition YeJB {F}(s:state 64 F)ts hp log outer prior addr key owns peers:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\Yan s ts 32(Yo outer) /\ sourceBase<=w2n hp/\aligned 3 hp/\Ydn s hp owns(outer::peers) /\(forall b n,owns b n ->w2n b+n<=w2n hp) /\owns log YP/\ YPd s hp outer addr/\YaT s hp outer/\Yn s hp/\w2n hp<=w2n Yy/\w2n log+YP<=dimword 64/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ (forall src,List.In src prior ->YaT s hp src/\Yau(fun b n=>b=log/\n=YP)src/\Yau(YV outer)src/\YPd s hp src key) /\ Yhr s(Yo outer)(n2w(Yaw outer)*n2w 8)%w(YgF prior).
End Qaxa.
Module Qaxb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN.
Open Scope N_scope.
Import QaM Qd0.
Fixpoint normal_tail_target(mark:prog 64->bool) (keys:list mlstring) (p:prog 64) :option(prog 64) :=if mark p then Some p else match p with|Dec k _ _ b|DecCall k _ _ _ b=>if existsb(fun x=>bool_decide(x=k))keys then None else normal_tail_target mark keys b|Seq a b=>if ordinary_with_bytes a&&forallb(fun x=>framed x a)keys then normal_tail_target mark keys b else None|_=>None end.
Lemma YeJC {F} mark keys p target:normal_tail_target mark keys p=Some target ->forall(root:prog 64) (start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,caller_path mark target u p s/\ reached root start target u/\ YCO keys s u/\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Q root start st t ret Reach E;cbn[normal_tail_target]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection Q as<-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption||reflexivity]];try discriminate Q.
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as ->_.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ _ R Tail)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H);exact(unshadowed keys m st st val Keys k H).
- destruct(_&&_)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+injection E as -> ->;exfalso;exact(YfU p1 No _ _ _ A).
+pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ _ R E)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply Yxi;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H).
apply forallb_forall with(x:=k)in Fr;[exact(Ybg _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as ->_.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ _ R Tail)as(u&last&Path&Target&Slots&Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite(Slots k H);eapply unshadowed;eassumption.
Qed.
End Qaxb.
Module QZl.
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
Import alignment.
Import QT QN Qae Qad QcB QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qdc ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qar QzR Qab Qaf QcA QJD Qaxb Qji Qbl.
Definition YeE:=strlit "evm_key_buf".
Definition YeJD(p:prog 64):=match p with Seq(Call(Some(Some(Global,g),None))_ _)_=>bool_decide(g=YeE)|_=>false end.
Definition YeJE:=Seq(Ymm YeE 32)(Seq(Ymm(strlit "pre_hdr_buf")96)(panLang.Return(panLang.Const(n2w 0)))).
Lemma YeJF:normal_tail_target YeJD[](Yh guestFn_evm_init)=Some YeJE/\marked_check YA8[](before_mark YeJD(Yh guestFn_evm_init))=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeJG {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(Yh guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->exists key hp,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals t)YeE=Some(ValWord key) /\Yn t hp/\ w2n key+32+96<=w2n hp<=w2n Yy.
Proof.
intros M A Run;destruct YeJF as(Checked&Good).
destruct(YeJC _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u&last&Path&At&_&Tail).
destruct(Ykq _ _ _ _ _ Path _ _ Tail)as(z&Same&Exit);rewrite Run in Same;injection Same as<-.
destruct(YfS _ _ _ _ _ Path)as(c&Prefix&SameGlobals).
destruct(Yag4 YA8 YK5 _[]Good s c None M A(fun k I=>False_rect _ I)Prefix Logic.I)as(key&fp&sp& (H&_) &Base&Limit&_&_&_&Al&_).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YaG(Ymm YeE 32)_ u last ret eq_refl Tail)as(b&Key&Rest).
destruct(Ytu u b YeE 32 key C H Limit eq_refl Key)as(Grow&High&_&G).
set(next:=Yac key(n2w 32))in*.
destruct(YaG(Ymm(strlit "pre_hdr_buf")96)_ b last ret eq_refl Rest)as(y&Header&End).
assert(P:Yn b next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ytu b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' &High' &_&G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exists key,(Yac next(n2w 96));refine(conj Base(conj Al(conj _(conj _ _))));[| |lia].
- change(FLOOKUP(globals(Yj t))YeE=Some(ValWord key));rewrite Exit;change(FLOOKUP(globals y)YeE=Some(ValWord key));rewrite G',G,!FLOOKUP_UPDATE;reflexivity.
- change(Yn(Yj t)(Yac next(n2w 96)));rewrite Exit;change(Yn y(Yac next(n2w 96)));unfold Yn;rewrite G',!FLOOKUP_UPDATE;reflexivity.
Qed.
End QZl.
Module Qaxc.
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
Import alignment.
Import QT QN Qae Qad QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY.
Import list.
Import QJ Qag Qav Qqp Qdc Qce QaS QbH Qaq Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import QkH Qar QaY Qak.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QZl Qab.
Definition YeJH(f:funname):=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "evm_init")).
Definition YeJI(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")||bool_decide(f=strlit "htab_new")|Call _ f _=>bool_decide(f=strlit "state_fresh_tx")||bool_decide(f=strlit "htab_new")|_=>false end.
Definition Y5C(f:funname):=existsb(fun k=>bool_decide(f=k))(List.map strlit["alloc";"blake2_init";"bls_consts_init";"bls_g1_accel_init";"bls_lib_init";"bls_precompiles_init";"bn254_accel_init";"bn254_accel_modmul";"bn254_init";"evm_init";"fp2_accel_init";"fp_accel_init";"fq_mul";"fq_neg";"header_init";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"keccak_init";"mem_init";"memcpy";"memzero";"mpt_init";"ripemd160_init";"secp256k1_init";"secp_accel_init_block";"sha256_init";"ssz_init";"trap_with";"u256_lt";"u256_is_zero";"u256_sub";"u256_ws_init"]).
Fixpoint past_calls(n:nat)(p:prog 64):prog 64:=match n,p with S j,Seq _ b=>past_calls j b|_,_=>p end.
Definition YGq:=past_calls 13(Yh guestFn_main).
Definition YT6:=discard "evm_init" [].
Example evm_startup_checks:forallb(YaD YeJI Y5C)(functions guestAst)=true/\ forallb(YaD YeJI writer_family)(functions guestAst)=true/\ forallb(entry_ok YeE YeJH)(functions guestAst)=true/\keeps_key YeE YeJH YGq=true/\ excludes_site YcFk YcFj YGq=true/\check_marks[]YGq=true/\Yg8 YGq=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeJJ {F}(s t:state 64 F):mapped s ->YZ s ->evaluate(YT6,s)=(None,t) ->exists key hp,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals t)YeE=Some(ValWord key) /\Yn t hp/\w2n key+128<=w2n hp<=w2n Yy.
Proof.
intros M A Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&z&Args&Look&Ev&_& ->).
assert(Fn:FLOOKUP Yi(strlit "evm_init")=Some([],(Yh guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YeJG(set_locals ls(dec_clock s))z v M A Ev)as(key&hp&B&Al&K&P&Range);exists key,hp;refine(conj B(conj Al(conj K(conj P _))));lia.
Qed.
Theorem YeJK {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YT6,s)=(None,t) ->reached YGq t p u ->YeJI p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeJJ s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Yom YGq t(w2n key+128)Ct _ YeJI Obs Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaR _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
End Qaxc.
Module Qaxd.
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
Import alignment.
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY.
Import list.
Import QJ Qag Qav Qdc QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qmo Qbq Qar QzR Qbs QG QaY.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QZl Qab Qaxc.
Definition YeJL:=List.map(fun f=>discard f[])["sha256_init";"keccak_init";"ssz_init";"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init"].
Definition YS1(xs:list(prog 64)):=List.fold_right(@Seq 64)(Seq YT6 YGq)xs.
Lemma YeJM {F} p q(e u:state 64 F)target:code e=Yi ->excludes_site YeJI Y5C p=true ->YeJI target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 evm_startup_checks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Definition YVV {F}(en:state 64 F)xs:=List.fold_left(fun(s:state 64 F)(p:prog 64)=>snd(evaluate(p,s)))xs en.
Lemma YeJN {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YeJI Y5C a&&arena_check YA8 a)xs=true ->mapped e ->YZ e ->YeJI p=true ->reached(YS1 xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\ FLOOKUP(globals(YVV e(List.app xs[YT6])))YeE=Some(ValWord key) /\ FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YeJM YT6 YGq e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(YeJK e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YVV;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yaf _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YeJM a(YS1 rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YI _ _ _ _ Run M)(YwS YA8 YK5 _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YVV;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Definition Y7U {F}(start:state 64 F):=YVV(set_locals FEMPTY(dec_clock start))(YgO::List.app YeJL[YT6]).
Theorem YJc {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YeJI p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y7U start))YeE=Some(ValWord key) /\ FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgO(YS1 YeJL))en p u)in Tail.
destruct(YeJM YgO _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(YeJN YeJL mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yzy en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y7U,YVV;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qaxd.
Module Qaxe.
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
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import Qdr QlH QiN QaE QZ QaQ.
Import QcU Qpa Qyg QpN QaxQ Qks Qfu QNP QjR Qac.
Theorem YeJO {F}(s t:state 64 F)hp log outer src prior key ret:let a:=table_arrays_at outer in let bits:=(n2w(Yaw outer)*n2w 8)%w in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yo src) ->Yaw src=32 ->Yhr s(Yo outer)bits(YgF prior) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yo row=Yo outer/\ YaT t top row/\Yhr t(Yo row)bits(YgF(src::prior)) /\YYY t row(src::prior).
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Run.
destruct(Y2i _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YV outer b len ->YD b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjz s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YD in Cell;unfold YU in*;lia. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:YeB en(Yo outer) \/YpU(Yo outer)next(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)).
{ destruct Query as[Empty|Query].
- left;unfold YeB,Yl in*;rewrite(Old(Yo outer)88);[exact Empty|left;auto|].
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YeIq en fin next outer src prior key rv(Ysp en hp next outer(Yfc s en hp outer Row Dom Byte Old)(proj1 Grow))P A(proj2 Grow)Q Me Te Ke Ve W(Y0q s en hp outer _ _ Row Dom Old Values)SetRun)as(stop&r&Choice&Ready&Own&Index).
destruct(YIQ(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y2t en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(Order:w2n stop<=w2n top/\Yo r=Yo outer).
{ destruct Choice as[(-> & ->)|(ns&ord& -> &Ps&_)];[auto|unfold Yn in Ps;rewrite Pt in Ps;injection Ps as<-;split;[lia|reflexivity]]. }
exists top,r;split;[change(Yn(Yj t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(YiZ fin t top r Frame);exact(Ysp fin stop top r Ready(proj1 Order))|].
change(Yhr(Yj t)(Yo r)bits(YgF(src::prior)) /\YYY(Yj t)r(src::prior));rewrite Frame;exact(conj Own Index).
Qed.
End Qaxe.
Module Qaxf.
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
Import Qa9 Qat QaL QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdr QiN QaQ.
Import QcU Qpa Qyg QcC.
Lemma YeJP {F}(s:state 64 F)hp r:YaB s hp r ->Yan s(Yo r)24(n2w 0) ->YaT s hp r/\YeB s(Yo r) /\ Yhr s(Yo r)(n2w(Yaw r)*n2w 8)%w(YgF[]).
Proof.
intros R Z;pose proof R as(B&W&Wide&Min&Ak&An&Ao&End&Shape).
destruct Shape as[(Lay&Head&Empty)|(pos&next& ((Lay&_) &_) &Range&Twice)].
2:{ destruct Lay as(_&_&_&_&_&_&_&_&_& (_&Count) &_);rewrite(proj2 Z)in Count;injection Count as<-;change(w2n next=2*0)in Twice;lia. }
split;[exact(conj(YaQ s hp r R)(or_introl Empty))|split;[exact Empty|]].
exists(array_nodes(table_arrays_at r)),(n2w 1).
destruct Lay as(_&_&_&_&_&_&_&_&Nodes&_);refine(conj Nodes(conj(Head 64 _(or_intror(or_introl eq_refl)))_)).
intros i v Bound;change(0<w2n i<1)in Bound;lia.
Qed.
End Qaxf.
Module Qaxg.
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
Import Qa9 Qat Qbh Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import Qdr QiN QaE QZ QaQ.
Import QHq QcU Qpa Qyg QpN Qks Qfu QNP Qaxe QJO QaxU Qapu.
Theorem YeJQ {F}(s t:state 64 F)hp log outer src prior key:let a:=table_arrays_at outer in let bits:=(n2w(Yaw outer)*n2w 8)%w in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")(Yo src) ->YaT s hp src ->YeB s(Yo src) ->Yau(YV src)outer ->Yau(fun b n=>b=log/\n=YP)src ->w2n log+YP<=w2n hp ->Yaw src=32 ->Yhr s(Yo outer)bits(YgF prior) ->evaluate(YeH3,s)=(None,t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yo row=Yo outer/\ YaT t top row/\Yhr t(Yo row)bits(YgF(src::prior)) /\YYY t row(src::prior) /\ Yaw row=Yaw outer/\YaT t top src/\YeB t(Yo src) /\ Yau(fun b n=>b=log/\n=YP)row/\Yau(YV row)src.
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(YeIt s t outer(Yo src)key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:YeB en(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)).
{ destruct Query as[Z|Q];[left;change(YeB(Yj en)(Yo outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YeJO en fin hp log outer src prior key rv(YiZ s en hp outer Entry Row)ltac:(unfold Yn;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q ltac:(change(mapped(Yj en));rewrite Entry;exact M)Te Ke Ve W ltac:(change(Yhr(Yj en)(Yo outer)bits(YgF prior));rewrite Entry;exact Owned)Body)as(top&row&P&A&Size&Id&R&O&I).
destruct(YeJ0 en fin hp log outer key(Yo src)rv(YiZ s en hp outer Entry Row)ltac:(unfold Yn;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q ltac:(change(mapped(Yj en));rewrite Entry;exact M)Te Ke Ve Body)as(stop&target&Hp&_&_&Id2&Width&Shape&Sep&Keep).
assert(Eq:target=row)by exact(Ydw8 fin stop top target row(proj1 Shape)(proj1 R)ltac:(congruence));subst target.
assert(Words:forall b n x,YV src b n ->YD b n x ->memory t x=memory s x).
{ intros b n x S Cell;pose proof(Yjz s hp src b n Peer S)as Bounds.
pose proof(proj1 Peer)as(Base&Wd&Wide&Rep);pose proof(YcE s hp _ _ _ _ Rep Base Wide b n S)as(Low&Len&High).
change(memory(Yj t)x=memory(Yj s)x);rewrite Exit,<-Entry.
apply(Keep b n x);try lia;try exact Cell.
- specialize(Inside _ _ _ _(conj eq_refl eq_refl)S);unfold YU in*;lia.
- intros c len d size[-> ->]D;exact(Apart b n d size S D). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Linked:YaT t top src)by exact(Ysp t hp top src(Yfc s t hp src Peer D B Words)(proj1 Size)).
assert(Z:YeB t(Yo src)).
{ unfold YeB,Yl in*;rewrite(Words(Yo src)88);[exact Empty|left;auto|].
pose proof(Yjz s hp src(Yo src)88 Peer(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists top,row;split;[change(Yn(Yj t)top);rewrite Exit;exact P|].
refine(conj A(conj Size(conj Id(conj(YiZ fin t top row Exit R)_)))).
split;[change(Yhr(Yj t)(Yo row)bits(YgF(src::prior)));rewrite Exit;exact O|].
split;[change(YYY(Yj t)row(src::prior));rewrite Exit;exact I|].
refine(conj Width(conj Linked(conj Z(conj(Sep log YP LogTop Outside)_)))).
intros b n c len Rseg Sseg.
assert(Away:Yau(fun d k=>d=c/\k=len)row).
{ apply Sep;[pose proof(Yjz s hp src c len Peer Sseg);lia|].
intros d k y size[-> ->]Target;exact(Apart c len y size Sseg Target). }
specialize(Away _ _ _ _(conj eq_refl eq_refl)Rseg);unfold YU in*;lia.
Qed.
End Qaxg.
Module Qaxh.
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
Import Qa9 Qat QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QcU Qxy.
Import Qaxa.
Definition YeJR key r:=Yaw r=32/\w2n(key:word 64)+128<=w2n(Yo r).
Lemma YeJS {F}(s:state 64 F)hp key r:aligned 3 hp ->YaT s hp r ->YeJR key r ->YPd s hp r key.
Proof.
intros Al(Ready&_) (Width&Low).
destruct Ready as(_&_&_&_&_&_&_&End&pos&z&ls&free&Lay&_).
right;eapply YdBd;[exact Lay|exact End|exact Al|left;lia].
Qed.
End Qaxh.
Module QDL.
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
Import Qa9 Qat QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaE QaQ.
Import QcU Qaxh.
Definition YeJT {F}(s:state 64 F)hp(log key:word64)outer prior:=YaT s hp outer/\w2n log+YP<=w2n(Yo outer) /\ (forall r,List.In r prior ->YaT s hp r/\YeJR key r/\w2n log+YP<=w2n(Yo r) /\Yau(YV outer)r) /\ (forall r q,List.In r prior ->List.In q prior ->Yo r<>Yo q ->Yau(YV r)q).
Lemma YLf {F}(s:state 64 F)hp(log:word64)r:YaT s hp r ->w2n log+YP<=w2n(Yo r) ->Yau(fun b n=>b=log/\n=YP)r.
Proof.
intros((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Bound b n c k[-> ->]Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia.
Qed.
Definition YeJU updated(prior:list table_instance):=List.filter(fun r=>negb(N.eqb(w2n(Yo r))(w2n(Yo updated))))prior.
Lemma YeJV updated prior r:List.In r(YeJU updated prior) <->List.In r prior/\Yo r<>Yo updated.
Proof.
unfold YeJU;rewrite List.filter_In,negb_true_iff,N.eqb_neq;split;intros(I&D);split;try assumption.
- congruence.
- intro E;apply D;rewrite<-(n2w_w2n(Yo r)),<-(n2w_w2n(Yo updated));rewrite E;reflexivity.
Qed.
Theorem YeJW {F}(s t:state 64 F)hp top log key outer prior src updated:YeJT s hp log key outer prior ->List.In src prior ->Yo updated=Yo src ->Yaw updated=32 ->YaT t top outer ->YaT t top updated -> (forall peer,YaT s hp peer ->Yau(fun b n=>b=log/\n=YP)peer ->Yau(YV peer)src ->YaT t top peer/\Yau(YV peer)updated) ->YeJT t top log key outer(updated::YeJU updated prior).
Proof.
intros(R&OL&Old&Pair)In Id Width Row Done Frame.
destruct(Old src In)as(Src& (_&KL) &JL&Sep).
assert(Each:forall q,List.In q(YeJU updated prior) ->YaT t top q/\YeJR key q/\w2n log+YP<=w2n(Yo q) /\Yau(YV outer)q/\Yau(YV q)updated).
{ intros q I;apply YeJV in I as(I&Neq);destruct(Old q I)as(Q&K&L&D).
destruct(Frame q Q(YLf s hp log q Q L)(Pair q src I In ltac:(congruence)))as(Qf&Df);auto. }
refine(conj Row(conj OL(conj _ _))).
- intros r[<-|I].
+refine(conj Done(conj(conj Width _)(conj _ _)));[congruence|congruence|exact(proj2(Frame outer R(YLf s hp log outer R OL)Sep))].
+destruct(Each r I)as(Q&K&L&D&_);auto.
- intros r q[<-|I][<-|J]Neq;[congruence|exact(YCx _ _(proj2(proj2(proj2(proj2(Each q J))))))|exact(proj2(proj2(proj2(proj2(Each r I)))))|].
apply YeJV in I,J;exact(Pair r q(proj1 I)(proj1 J)Neq).
Qed.
End QDL.
Module Qaxi.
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
Import Qa9 Qat QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaE QaQ.
Import QcU Qyg Qks Qaxh QDL.
Lemma YeJX {F}(s t:state 64 F)hp log key outer prior:Yj t=Yj s ->YeJT s hp log key outer prior ->YeJT t hp log key outer prior.
Proof.
intros Frame(R&L&Old&Apart);refine(conj(YiZ s t hp outer Frame R)(conj L(conj _ Apart))).
intros q In;destruct(Old q In)as(Q&Tail);exact(conj(YiZ s t hp q Frame Q)Tail).
Qed.
Lemma YeJY pre src post updated v:Yaw updated=32 ->YgF(List.app pre(updated::post))v ->YgF(updated::YeJU updated(List.app pre(src::post)))v.
Proof.
intros Width(q&In&Ptr&Wide);destruct(classic(Yo q=Yo updated))as[E|D].
- exists updated;repeat split;[left;reflexivity|congruence|exact Width].
- exists q;split;[right;apply YeJV;split;[|exact D]|auto].
apply List.in_app_iff in In as[I|[<-|I]];[apply List.in_or_app;left;exact I|congruence|apply List.in_or_app;right;right;exact I].
Qed.
Theorem YeJZ {F}(s t:state 64 F)hp top log key outer prior row src:YeJT s hp log key outer prior ->w2n key+128<=w2n hp ->Yo src=hp ->Yaw src=32 ->Yo row=Yo outer ->YaT t top row ->YaT t top src ->Yau(YV row)src -> (forall peer,YaT s hp peer ->Yau(fun b n=>b=log/\n=YP)peer ->Yau(YV peer)outer ->YaT t top peer/\Yau(YV peer)row/\Yau(YV peer)src) ->YeJT t top log key row(src::prior).
Proof.
intros(R&OL&Old&Pair)Low Id Width RowPtr RR Fresh Sep Frame.
pose proof(Yjz s hp outer(Yo outer)88 R(or_introl(conj eq_refl eq_refl)))as OuterEnd.
assert(Each:forall peer,List.In peer prior ->YaT t top peer/\YeJR key peer/\w2n log+YP<=w2n(Yo peer) /\Yau(YV row)peer/\Yau(YV peer)src).
{ intros q I;destruct(Old q I)as(Q&K&L&D).
destruct(Frame q Q(YLf s hp log q Q L)(YCx _ _ D))as(Qf&D1&D2).
exact(conj Qf(conj K(conj L(conj(YCx _ _ D1)D2)))). }
refine(conj RR(conj _(conj _ _)));[congruence| |].
- intros r[<-|I].
+refine(conj Fresh(conj(conj Width _)(conj _ Sep)));rewrite Id;lia.
+destruct(Each r I)as(Q&K&L&D&_);auto.
- intros r q[<-|I][<-|J]Neq;[congruence|exact(YCx _ _(proj2(proj2(proj2(proj2(Each q J))))))|exact(proj2(proj2(proj2(proj2(Each r I)))))|exact(Pair r q I J Neq)].
Qed.
End Qaxi.
Module QBA.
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
Import Qa9 Qat QaL Qad QT QN Qha Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaE QaQ.
Import Qpa Qyg.
Import QDL.
Definition YnR {F}(s:state 64 F)tx hp log key outer prior:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yan s tx 32(Yo outer) /\ sourceBase<=w2n hp/\aligned 3 hp/\Yn s hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ YeJT s hp log key outer prior/\Yhr s(Yo outer)(n2w(Yaw outer)*n2w 8)%w(YgF prior).
End QBA.
Module QN8.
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
Import Qa9 Qat QaJ Qbh QaL Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QZ QaQ.
Import Qks Qfu QNP QCK.
Import QDL QBA QsA QeA Qag.
Definition YeJa tx outer prior b n:= (b=tx/\n=72) \/YV outer b n \/exists r,List.In r prior/\YV r b n.
Theorem YeJb {F}(s t:state 64 F)tx hp top log key outer prior:YnR s tx hp log key outer prior ->w2n tx+72<=w2n hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall b n a,YeJa tx outer prior b n ->YD b n a ->memory t a=memory s a) ->YnR t tx top log key outer prior.
Proof.
intros(Ts& (Slot&Tab) &Base&Align&H&Fit&J&Cap&Dir&Owned)Tx Pt A Range G Dom Byte Keep.
destruct Dir as(Row&L&Old&Pair).
assert(Word:forall b n x,YV outer b n ->YD b n x ->memory t x=memory s x)by(intros;apply(Keep b n);[right;left;assumption|assumption]).
assert(New:YeJT t top log key outer prior).
{ refine(conj(Ysp t hp top outer(Yfc s t hp outer Row Dom Byte Word)(proj1 Range))(conj L(conj _ Pair))).
intros r I;destruct(Old r I)as(Q&Tail);split;[|exact Tail].
apply(Ysp t hp top r);[|lia];apply(Yfc s t hp r Q Dom Byte);intros b n x Seg Cell.
apply(Keep b n x);[right;right;exists r;auto|exact Cell]. }
assert(Field:Yan t tx 32(Yo outer)).
{ split;[rewrite Dom;exact Slot|unfold Yl in*;rewrite(Keep tx 72);[exact Tab|left;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Range)(conj _(conj _(conj New(Y0q s t hp outer _ _ Row Dom Word Owned))))))))));try lia;rewrite G by(cbn;tauto);assumption.
Qed.
Theorem YeJc {F}(s t:state 64 F)tx hp log key outer prior target addr value rv:YnR s tx hp log key outer prior ->88<=w2n tx ->w2n tx+72<=w2n hp ->Ybl s hp target ->Yau(YeJa tx outer prior)target ->mapped s ->Ya s(strlit "t")(Yo target) ->Ya s(strlit "key")addr ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->exists top,w2n hp<=w2n top/\YnR t tx top log key outer prior.
Proof.
intros Dir Base Tx Target Apart M T K V Run;pose proof Dir as(_&_&_&Align&H&Fit&_&_& (R&_&Rows&_) &_).
destruct(YqA s t hp rv M H Align Fit Run)as(Names&top&Pt&Al&Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exists top;split;[lia|].
apply(YeJb s t tx hp top log key outer prior Dir Tx Pt Al Size);[|exact D|exact B|].
- intros k[<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js&Jt)(Cs&Ct)]; [exact(Yao _ _ Jt(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _ Ct(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)].
- intros b n x Seg Cell;apply(YJv s t hp target addr value rv x Target H Fit M T K V Run).
exists b,n;assert(Sz:88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ destruct Seg as[(-> & ->)|[O|(r&I&S)]];[lia| |].
- destruct(proj1 R)as(L&W&Wide&Rep);exact(YcE s hp _ _ _ _ Rep L Wide b n O).
- destruct(proj1(proj1(Rows r I)))as(L&W&Wide&Rep);exact(YcE s hp _ _ _ _ Rep L Wide b n S). }
destruct Sz as(L&N&End);exact(conj L(conj N(conj End(conj(proj1(YfV _ _)Apart b n Seg)Cell)))).
Qed.
End QN8.
Module Qaxj.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QN QT QJ Qyg Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QcU Qpa Qad Qaa QaQ Qa9 Qae Qks Qab QuP Qbh QaxW Qau QDL QBA QaL Q3R QNP Qfu.
Definition YeJd {F}(s t:state 64 F)(hp:word 64)outer:=forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->Yau(fun c len=>c=b/\len=n)outer ->YD b n x ->memory t x=memory s x.
Definition YeJe outer row(hp:word 64):=row=outer \/exists ns ord,row=QuP.relocated_row outer hp ns ord.
Theorem YeJf {F}(s t:state 64 F)tx hp top log buf outer row prior:YnR s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yo outer) ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->YeJd s t hp outer ->YeJe outer row hp ->YaT t top row ->Yhr t(Yo row)(n2w(Yaw row)*n2w 8)%w(YgF prior) ->YnR t tx top log buf row prior.
Proof.
intros(Ts& (Slot&Tab) &Base&Align&H&Fit&J&Cap& (R&L&Old&Pair) &Owned)Tx Order Pt A Size G Dom Byte Keep Form New Values.
assert(Id:Yo row=Yo outer)by(destruct Form as[->|(ns&ord& ->)];reflexivity).
assert(TxEnd:w2n tx+72<=w2n hp)by(pose proof(Yjz s hp outer _ _ R(or_introl(conj eq_refl eq_refl)));lia).
assert(Field:Yan t tx 32(Yo row)).
{ split;[rewrite Dom;exact Slot|unfold Yl in*;rewrite Id,(Keep tx 72);[exact Tab|exact Tx|lia|exact TxEnd|exact(YeJ2 s hp outer tx 72 R Order)|]].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Dir:YeJT t top log buf row prior).
{ refine(conj New(conj _(conj _ Pair)));[rewrite Id;exact L|].
intros peer I;destruct(Old peer I)as(P&K&Before&Apart).
assert(Other:Yau(YV peer)outer)by(exact(YCx _ _ Apart)).
assert(Fr:YaT t top peer).
{ apply(Ysp t hp top peer);[|lia];apply(Yfc s t hp peer P Dom Byte);intros b n x Seg Cell.
destruct(proj1 P)as(Low&Width&Wide&Rep);destruct(YcE s hp _ _ _ _ Rep Low Wide b n Seg)as(B&N&End).
apply(Keep b n x B N End);[intros c len d k[-> ->]D;exact(Other b n d k Seg D)|exact Cell]. }
refine(conj Fr(conj K(conj Before _)));destruct Form as[->|(ns&ord& ->)];[exact Apart|].
apply YCx;intros b n c k Seg Sg.
pose proof(Yjz s hp peer b n P Seg)as Below.
exact(Yd61 t outer hp ns ord top b n(proj1 New)Below(Other b n _ _ Seg(or_introl(conj eq_refl eq_refl)))b n c k(conj eq_refl eq_refl)Sg). }
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Size)(conj _(conj _(conj Dir Values)))))))));try lia;rewrite G by(cbn;tauto);assumption.
Qed.
End Qaxj.
Module QNc.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QcU QpN QaQ Qa9 Qks Qab QuP QHF QcH.
Definition Y1C(hp:word 64)r(key:word 64):=exists stop:word 64,aligned 3 key/\aligned 3 stop/\w2n key+Yaw r<=w2n stop/\w2n stop<=w2n hp/\ forall b len,YV r b len ->w2n stop<=w2n b \/w2n b+len<=w2n key.
Lemma YeJg hp r key:Y1C hp r key ->let a:=table_arrays_at r in YpU(Yo r)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride r)key(Yaw r).
Proof.
intros(stop&Ak&Az&End&Top&Apart)a.
assert(Cells:forall x,YcI key(Yaw r)x ->w2n key<=w2n x/\w2n x+8<=w2n stop).
{ apply aligned_iff in Ak,Az;change(w2n key mod 8=0)in Ak;change(w2n stop mod 8=0)in Az.
intros x(j&Size& ->);rewrite(YoW key(Yaw r)j ltac:(pose proof(w2n_lt hp);lia)Size);lia. }
assert(Outside:forall x b len,YcI key(Yaw r)x ->YV r b len ->Yxq x b len).
{ intros x b len Read Seg;destruct(Cells x Read);destruct(Apart b len Seg);unfold Yxq;[left|right];lia. }
assert(Header:YV r(Yo r)88)by(left;auto).
split;[intros x Read;split;[destruct(Cells x Read);lia|exact(Outside x _ _ Read Header)]|split;[lia|]].
assert(Keys:YV r(array_keys a)((Yde a+1)*table_stride r))by(right;left;auto).
split;[destruct(Apart _ _ Keys);[left|right];lia|].
intros x Read;repeat split;apply(Outside x _ _ Read);[exact Header|exact Keys|right;right;left;auto|right;right;right;auto].
Qed.
Lemma YeJh {F}(s:state 64 F)hp row top:YaT s hp row ->aligned 3 hp ->aligned 3 top ->w2n hp+Yaw row<=w2n top ->Y1C top row hp.
Proof.
intros R A B End;exists top;refine(conj A(conj B(conj End(conj(N.le_refl _)_)))).
intros b len Seg;right;exact(Yjz s hp row b len R Seg).
Qed.
Lemma YeJi hp row key next:Y1C hp row key ->w2n hp<=w2n next ->Y1C next row key.
Proof. intros(stop&A&B&End&Top&Apart)Grow;exists stop;repeat first[assumption|split|lia]. Qed.
Lemma YeJj {F}(s:state 64 F)hp row key next nodes order:Y1C hp row key ->YaT s next(QuP.relocated_row row hp nodes order) ->w2n hp<=w2n next ->Y1C next(QuP.relocated_row row hp nodes order)key.
Proof.
intros(stop&Ak&Az&End&Top&Apart)((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Grow.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
exists stop;refine(conj Ak(conj Az(conj End(conj(N.le_trans _ _ _ Top Grow)_)))).
intros b len Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply Apart;left;auto.
- left;exact Top.
- left;cbn[QuP.relocated_row Yo table_arrays_at array_keys array_nodes array_order]in*;lia.
- left;cbn[QuP.relocated_row Yo table_arrays_at array_keys array_nodes array_order]in*;lia.
Qed.
End QNc.
Module QLU.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QN QT QJ Qx2 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaQ Qa9 Qab QNc.
Definition Ymi {F}(s:state 64 F)log count hp outer:=forall i,w2n i<count ->Yl s(YhU log i)0=Word(Yo outer) ->exists key,Yl s(YhU log i)8=Word key/\Y1C hp outer key.
Lemma YeJk {F}(s:state 64 F)log hp outer:Ymi s log 0 hp outer.
Proof. intros i Below;lia. Qed.
Lemma YOf {F}(s t:state 64 F)log count oldcount hp next outer row:count<=oldcount ->Yo row=Yo outer -> (forall i off,w2n i<count ->(off=0 \/off=8) ->Yl t(YhU log i)off=Yl s(YhU log i)off) -> (forall key,Y1C hp outer key ->Y1C next row key) ->Ymi s log oldcount hp outer ->Ymi t log count next row.
Proof.
intros Bound Id Frame Move Hist i I Target;rewrite Id,(Frame i 0 I(or_introl eq_refl))in Target.
destruct(Hist i ltac:(lia)Target)as(key&K&Region);exists key;split;[rewrite(Frame i 8 I(or_intror eq_refl));exact K|exact(Move key Region)].
Qed.
End QLU.
Module Qaxk.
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
Import Qa9 Qat QaL QT QN Qha Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import Qpa Qyg.
Import Qaxi QBA QEC.
Lemma YeJl {F}(s t:state 64 F)tx hp log key outer prior:Yj t=Yj s ->YnR s tx hp log key outer prior ->YnR t tx hp log key outer prior.
Proof.
intros Frame(Ts&Slot&Base&A&H&Fit&J&Cap&Dir&Owned).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)Frame).
refine(conj _(conj _(conj Base(conj A(conj _(conj Fit(conj _(conj _(conj(YeJX s t _ _ _ _ _ Frame Dir)_))))))))).
- rewrite G;exact Ts.
- change(Yan(Yj t)tx 32(Yo outer));rewrite Frame;exact Slot.
- unfold Yn;rewrite G;exact H.
- rewrite G;exact J.
- rewrite G;exact Cap.
- change(Yhr(Yj t)(Yo outer)(n2w(Yaw outer)*n2w 8)%w(YgF prior));rewrite Frame;exact Owned.
Qed.
End Qaxk.
Module QPn.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QN QT QJ Qx2 QaxM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QcU Qaa QaQ Qa9 Qae Qks Qab QaxW QN8 Qau QBA Qaxj QNc QLU QaE QnT Qaxk.
Lemma YeJm {F}(s en:state 64 F)tx hp log buf outer prior i:YnR s tx hp log buf outer prior ->w2n tx+72<=w2n hp ->Yj en=Yj(set_global journal_key(ValWord i)s) ->YnR en tx hp log buf outer prior.
Proof.
intros Dir Tx Frame;pose proof Dir as(_&_&_&Al&H&Fit&_).
apply(YeJl(set_global journal_key(ValWord i)s)en _ _ _ _ _ _ Frame).
refine(YeJb s(set_global journal_key(ValWord i)s)tx hp hp log buf outer prior Dir Tx _ Al(conj(N.le_refl _)Fit)_ eq_refl eq_refl _).
- unfold Yn,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k[<-|[<-|[<-|[]]]];unfold journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros;reflexivity.
Qed.
Lemma YeJn {F}(s t:state 64 F)log count newcount hp top outer row prior:88<=w2n log ->w2n log+YP<=w2n(Yo outer) ->count<=YbQ ->newcount<=count ->YaT s hp outer ->YaT t top row ->w2n hp<=w2n top ->YeJe outer row hp ->YeJd s t hp outer ->Ymi s log count hp outer ->Yzi s log count outer prior ->Ymi t log newcount top row/\Yzi t log newcount row prior.
Proof.
intros Low End Cap Fewer Row New Grow Form Keep Keys Ptrs.
pose proof(Yjz s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
assert(Id:Yo row=Yo outer)by(destruct Form as[->|(ns&ord& ->)];reflexivity).
assert(Word:forall i off,w2n i<newcount ->off+8<=32 ->Yl t(YhU log i)off=Yl s(YhU log i)off).
{ intros i off In Size;destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Pos&Last).
unfold Yl;apply(Keep log YP _ Low ltac:(change(24<=16777216);lia)ltac:(lia)(YeJ2 s hp outer log YP Row End)).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YOf s t log newcount count hp top outer row Fewer Id _ _ Keys).
+intros i off In[->| ->];apply Word;lia.
+intros key K;destruct Form as[->|(ns&ord& ->)];[exact(YeJi hp outer key top K Grow)|exact(YeJj t hp outer key top ns ord K New Grow)].
- intros i In Target Flag;rewrite Id,(Word i 0 In ltac:(lia))in Target;rewrite(Word i 16 In ltac:(lia))in Flag;rewrite(Word i 24 In ltac:(lia));exact(Ptrs i ltac:(lia)Target Flag).
Qed.
End QPn.
Module Qaxl.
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
Import QU QN QT QJ Qyg Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaxQ Q2z QaQ Qa9 Qae Qab Qau QBA QsA QeA QNP Qaxj QNc Qm5 QCK Qag QqV.
Theorem YeJo {F}(s t:state 64 F)tx hp log buf outer prior key ptr rv:YnR s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yo outer) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")ptr ->YgF prior ptr ->Y1C hp outer key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->exists top row,w2n hp<=w2n top/\YeJe outer row hp/\YeJd s t hp outer/\ YnR t tx top log buf row prior.
Proof.
intros Dir Tx Ord M T K V(src&In&Id&Width)Region Run.
pose proof Dir as(_&_&_&A&H&Fit&_&_& (R&_) &O).
destruct(YqA s t hp rv M H A Fit Run)as(Names&top&Pt&Al&Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Keep:YeJd s t hp outer).
{ intros b n x Low Len End Apart Cell;apply(YJv s t hp outer key ptr rv x(proj1 R)H Fit M T K V Run).
exists b,n;exact(conj Low(conj Len(conj End(conj(proj1(YfV _ _)Apart b n(conj eq_refl eq_refl))Cell)))). }
rewrite<-Id in V;destruct(YeIq s t hp outer src prior key rv R H A Fit(or_intror(YeJg hp outer key Region))M T K V Width O Run)as(stop&row&Mode&New&Values&_).
assert(Shape:YeJe outer row hp/\Yaw row=Yaw outer/\w2n stop<=w2n top).
{ destruct Mode as[(-> & ->)|(ns&ord& -> &Ptr&_)].
- split;[left;reflexivity|auto;split;[reflexivity|lia]].
- unfold Yn in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as<-.
split;[right;exists ns,ord;reflexivity|split;[reflexivity|lia]]. }
destruct Shape as(Form&W&Bound).
exists top,row;refine(conj(proj1 Size)(conj Form(conj Keep _))).
refine(YeJf s t tx hp top log buf outer row prior Dir Tx Ord Pt Al Size _ D B Keep Form(Ysp t stop top row New Bound)_).
- intros k[<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js&Jt)(Cs&Ct)]; [exact(Yao _ _ Jt(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _ Ct(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)].
- rewrite W;destruct Values as(ns&nx&S1&S2&Rows).
exists ns,nx;refine(conj S1(conj S2 _));intros i value L Tg Vl.
destruct(Rows i value L Tg Vl)as(q& [Eq|I] &Addr&Sz);[subst q;exists src;auto|exists q;auto].
Qed.
Theorem YeJp {F}(s t:state 64 F)tx hp log buf outer prior rv:YnR s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yo outer) ->code s=Yi ->Ya s(strlit "t")(Yo outer) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) ->YeJd s t hp outer/\YnR t tx hp log buf outer prior.
Proof.
intros Dir Tx Ord C T Run;pose proof Dir as(_&_&_&A&H&Fit&_&_& (R&_) &O).
destruct(YeHs s t hp outer rv _ R O C T Run)as(New&Values).
assert(Keep:YeJd s t hp outer).
{ intros b n x Low Len End Apart Cell;apply(Ywu s t outer hp rv(proj1 R)C T Run).
intros(c&k&Sg&Start&Finish);pose proof(Apart b n c k(conj eq_refl eq_refl)Sg)as Sep.
unfold YD in Cell;unfold YU in Sep;destruct Sep;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Pt:Yn t hp)by(unfold Yn;rewrite(QqV.delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;tauto)C Run);exact H).
split;[exact Keep|];refine(YeJf s t tx hp hp log buf outer outer prior Dir Tx Ord Pt A(conj(N.le_refl _)Fit)_ D B Keep(or_introl eq_refl)New Values).
intros k[<-|[<-|[<-|[]]]];[apply(QqV.delete_global_read s t(strlit "ts")rv ltac:(cbn;tauto)C Run)| |];destruct journal_globals_fixed as[(Js&Jt)(Cs&Ct)]; [exact(Yao _ _ Jt(Yh guestFn_htab_del,s)C eq_refl _ _ Run)|exact(Yao _ _ Ct(Yh guestFn_htab_del,s)C eq_refl _ _ Run)].
Qed.
End Qaxl.
Module QPy.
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
Import QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaQ Qa9 Qab QnT.
Import QN0 QaZ ProtectedGlobal Ql3.
Lemma YeJq {F}(s t:state 64 F)n:mapped s ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(journal_body,s)=(None,t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w).
Proof.
intros M N Run;rewrite YeIA in Run;destruct(Ya5 _ _ _ _ Run)as(mid&Dec&Tail).
pose proof(evaluate_code_invariant _ _ _ _ Dec)as C;rewrite(proj1 M)in C.
rewrite(ProtectedGlobal.globals_check_sound journal_key _(@Yuj F journal_key 16)journal_tail(f_equal fst Yapm)mid t _ C Tail).
rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as<-|discriminate Dec].
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QPy.
Module QPi.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QN QT QJ Qx2 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QN0 QRv QnT Qab QaA Qdi.
Theorem YeJr {F}(s t:state 64 F)log n:code s=Yi ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n ->evaluate(journal_body,s)=(None,t) ->let i:=(n-n2w 1)%w in let slot:=YhU log i in exists en fin rv,FLOOKUP(locals en)(strlit "t")=Some(Val(Yl s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(Yl s slot 8)) /\ Yj en=Yj(set_global journal_key(ValWord i)s) /\Yj t=Yj fin/\ ((reached journal_body s(Yh guestFn_htab_del)en/\evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) \/ (reached journal_body s(Yh guestFn_htab_set)en/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\ FLOOKUP(locals en)(strlit "value")=Some(Val(Yl s slot 24)))).
Proof.
intros C J N Pos Run i slot.
destruct(YeIB s t log n J N Pos Run)as(st&last&Below&R&T&K&Mem&Code&Initial&Names&At&Choice&Exit).
fold i slot in R,T,K,Initial;rewrite evaluate_eqn in Choice;cbn[YeI7 evaluate_body]in Choice;destruct(eval st YeI1)as[[[test]| |]|]eqn:G in Choice;try discriminate Choice.
pose proof(branch_run YeI1 YeI3 YeI6 st test G)as Branch;destruct(negb(bool_decide(test=n2w 0)))eqn:Flag in Branch,Choice.
- destruct(YbP _ _ _ _ _ Choice Logic.I)as(vs&body&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(Enter:QJ.entry_call st(strlit "htab_set")YeI2 body ls rt)by(exists vs;exact(conj Args(conj Look(YkD _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
unfold YeI2 in Args;cbn[extra.OPT_MMAP]in Args;change(eval st(Var Local(strlit "t")))with(FLOOKUP(locals st)(strlit "t"))in Args;change(eval st(Var Local(strlit "key")))with(FLOOKUP(locals st)(strlit "key"))in Args;rewrite T,K in Args.
destruct(eval st(YeI0 24))as[v|]eqn:E in Args;[|discriminate Args];rewrite(YeI4 st slot 24 v R E)in Args;unfold Yl in Args;rewrite Mem in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;exact(conj eq_refl(conj eq_refl(conj Initial(conj Exit(or_intror(conj Site(conj Ev eq_refl))))))).
- destruct(YbP _ _ _ _ _ Choice Logic.I)as(vs&body&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(Enter:QJ.entry_call st(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]body ls rt)by(exists vs;exact(conj Args(conj Look(YkD _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;exact(conj eq_refl(conj eq_refl(conj Initial(conj Exit(or_introl(conj Site Ev)))))).
Qed.
End QPi.
Module Qaxm.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaxM Qau Qx2 QaE QaxW QCK Qat Qae QaQ Qaa QcU Qm5 QQ QN QT QU Qad QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YeJs {F}(s t:state 64 F)log count outer prior:count<=YbQ ->w2n log+YP<=dimword 64 -> (forall x,YD log YP x ->memory t x=memory s x) ->Yzi s log count outer prior ->Yzi t log count outer prior.
Proof.
intros Cap Fit Keep Past i Below.
assert(Cells:forall off,off+8<=32 ->Yl t(YhU log i)off=Yl s(YhU log i)off).
{ intros off Size;destruct(YzS log i ltac:(lia)Fit)as(Pos&End).
unfold Yl;apply Keep;unfold YD;rewrite Yq by lia;lia. }
rewrite(Cells 0 ltac:(lia)),(Cells 16 ltac:(lia)),(Cells 24 ltac:(lia));apply Past;exact Below.
Qed.
Theorem YeJt {F}(s t:state 64 F)hp row log count outer prior key value ret:YaT s hp row ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->88<=w2n log ->w2n log+YP<=w2n(Yo row) ->w2n log+YP<=w2n hp ->count<=YbQ ->Yzi s log count outer prior ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yzi t log count outer prior.
Proof.
intros Row H Lim M T K V Low Before Top Cap Past Run;pose proof(w2n_lt hp).
apply(YeJs s t log count outer prior Cap ltac:(lia));[|exact Past].
intros x Cell;apply(YJv s t hp row key value ret x(proj1 Row)H Lim M T K V Run).
exists log,YP;refine(conj Low(conj _(conj Top(conj _ Cell)))).
- change(24<=16777216);lia.
- exact(proj1(YfV _ row)(YeJ2 s hp row log YP Row Before)_ _(conj eq_refl eq_refl)).
Qed.
Theorem YeJu {F}(s t:state 64 F)hp row log count outer prior ret:YaT s hp row ->code s=Yi ->Ya s(strlit "t")(Yo row) ->w2n log+YP<=w2n(Yo row) ->count<=YbQ ->Yzi s log count outer prior ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Yzi t log count outer prior.
Proof.
intros Row C T Before Cap Past Run;pose proof(w2n_lt(Yo row)).
apply(YeJs s t log count outer prior Cap ltac:(lia));[|exact Past].
intros x Cell;apply(Ywu s t row hp ret(proj1 Row)C T Run);intros(b&n&Seg&Start&End).
pose proof(YeJ2 s hp row log YP Row Before log YP b n(conj eq_refl eq_refl)Seg)as Apart.
unfold YD in Cell;unfold YU in Apart;destruct Apart;lia.
Qed.
End Qaxm.
Module QN9.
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
Import QQ QaQ Qa9 Qae Qab QN8 Qau QBA QeA Qm5 QCK Qag QqV QaJ QaE.
Definition YeJv tx log outer prior b n:=YeJa tx outer prior b n \/(b=log/\n=YP).
Definition YeJw {F}(en:state 64 F)tx hp log outer prior:=exists r,Ya en(strlit "t")(Yo r) /\Ybl en hp r/\Yau(YeJv tx log outer prior)r.
Theorem YeJx {F}(s t:state 64 F)tx hp log buf outer prior rv:YnR s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->w2n log+YP<=w2n hp ->mapped s ->YeJw s tx hp log outer prior -> ((exists addr value,Ya s(strlit "key")addr/\Ya s(strlit "value")value/\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->exists top,w2n hp<=w2n top/\YnR t tx top log buf outer prior/\ forall x,YD log YP x ->memory t x=memory s x.
Proof.
intros Dir Low End LoJ LogEnd M(r&T&R&Apart) [ (addr&v&K&V&SetRun)|Del].
all:pose proof Dir as(_&_&_&A&H&Fit&_).
- destruct(YeJc s t tx hp log buf outer prior r addr v rv Dir Low End R ltac:(intros b n c k Reg Seg;exact(Apart b n c k(or_introl Reg)Seg))M T K V SetRun)as(top&Grow&Done).
exists top;refine(conj Grow(conj Done _));intros x Cell.
apply(YJv s t hp r addr v rv x R H Fit M T K V SetRun).
exists log,YP;refine(conj LoJ(conj _(conj LogEnd(conj _ Cell)))).
+change(24<=16777216);lia.
+exact(proj1(YfV _ r)Apart log YP(or_intror(conj eq_refl eq_refl))).
- pose proof(Ywu s t r hp rv R(proj1 M)T Del)as Writes.
assert(Keep:forall b n x,YeJv tx log outer prior b n ->YD b n x ->memory t x=memory s x).
{ intros b n x Reg Cell;apply Writes;intros(c&k&Seg&Start&Finish);pose proof(Apart b n c k Reg Seg)as Sep.
unfold YD in Cell;unfold YU in Sep;destruct Sep;lia. }
exists hp;split;[lia|split;[|intros x Cell;exact(Keep log YP x(or_intror(conj eq_refl eq_refl))Cell)]].
destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
refine(YeJb s t tx hp hp log buf outer prior Dir End _ A(conj(N.le_refl _)Fit)_ D B _).
+unfold Yn;rewrite(QqV.delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact H.
+intros k[<-|[<-|[<-|[]]]];[apply(QqV.delete_global_read s t(strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Del)| |];destruct journal_globals_fixed as[(Js&Jt)(Cs&Ct)]; [exact(Yao _ _ Jt(Yh guestFn_htab_del,s)(proj1 M)eq_refl _ _ Del)|exact(Yao _ _ Ct(Yh guestFn_htab_del,s)(proj1 M)eq_refl _ _ Del)].
+intros b n x Seg Cell;exact(Keep b n x(or_introl Seg)Cell).
Qed.
End QN9.
Module Qaxn.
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
Import QZ QN QT QJ Qx2 QaxM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaQ Qac Qa9 Qks Qab QaxW Qau QBA Qaxj QLU QaE QnT Qaxk.
Import QPn Qaxl QaxN Qaf ProtectedGlobal.
Import QPy.
Theorem YeJy {F}(s t:state 64 F)tx hp log buf outer prior n:mapped s ->YnR s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yo outer) ->88<=w2n log ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n<=YbQ ->Yzi s log(w2n n)outer prior ->Ymi s log(w2n n)hp outer ->let i:=(n-n2w 1)%w in Yl s(YhU log i)0=Word(Yo outer) ->evaluate(journal_body,s)=(None,t) ->FLOOKUP(globals t)journal_key=Some(ValWord i) /\(forall x,YD log YP x ->memory t x=memory s x) /\exists top row,w2n hp<=w2n top/\Yo row=Yo outer/\ YnR t tx top log buf row prior/\Yzi t log(w2n i)row prior/\Ymi t log(w2n i)top row.
Proof.
intros M Dir Tx Order Low Count(Pos&Cap)Ptrs Keys i Target Run;split;[exact(YeJq s t n M Count Run)|].
assert(Below:w2n i<w2n n)by(unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1<w2n n);lia).
destruct(Keys i Below Target)as(key&K0&Reg).
pose proof Dir as(_&_&_&_&_&_&J&_& (R&Log&_) &_).
pose proof(Yjz s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
destruct(YeIC s t log n outer prior key(proj1 M)J Count Pos Ptrs Target K0 Run)as(en&fin&rv&T&K&Before&After&Branch).
pose proof(YeJm s en tx hp log buf outer prior i Dir ltac:(lia)Before)as Den.
assert(Result:exists top row,w2n hp<=w2n top/\YeJe outer row hp/\YeJd en fin hp outer/\YnR fin tx top log buf row prior).
{ destruct Branch as[(At&Del)|(At&SetRun&ptr&V0&V&Own)].
- destruct(YeJp en fin tx hp log buf outer prior rv Den Tx Order(YN _ _(proj1 M)_ _ At)T Del)as(Keep&Done).
exists hp,outer;exact(conj(N.le_refl _)(conj(or_introl eq_refl)(conj Keep Done))).
- exact(YeJo en fin tx hp log buf outer prior key ptr rv Den Tx Order(path_mapped _ _ _ _ M At)T K V Own Reg SetRun). }
destruct Result as(top&row&Grow&Form&Keep&Done).
pose proof(YeJl fin t _ _ _ _ _ _ After Done)as Dt.
pose proof Dt as(_&_&_&_&_&_&_&_& (New&_) &_).
assert(Word:YeJd s t hp outer).
{ intros b k x B Len End Apart Cell;change(memory(Yj t)x=memory s x);rewrite After;change(memory fin x=memory s x);rewrite(Keep b k x B Len End Apart Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before). }
destruct(YeJn s t log(w2n n)(w2n i)hp top outer row prior Low Log Cap ltac:(lia)R New Grow Form Word Keys Ptrs)as(KeysT&PtrT).
split;[intros x Cell;exact(Word log YP x Low ltac:(change(24<=16777216);lia)ltac:(lia)(YeJ2 s hp outer log YP R Log)Cell)|].
exists top,row;refine(conj Grow(conj _(conj Dt(conj PtrT KeysT))));destruct Form as[->|(ns&ord& ->)];reflexivity.
Qed.
End Qaxn.
Module QPK.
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
Import QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaQ Qa9 Qab Qau QaE.
Import ProtectedGlobal.
Definition YeJz {F}(s t:state 64 F)log:=forall x,YD log YP x ->memory t x=memory s x.
End QPK.
Module QKe.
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
Import QT QN QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaZp QaM QaX QaE QaQ Qx2 Qarv Qat.
Local Opaque guestAst.
Definition Yuc {F}(s:state 64 F)log count(allowed:word 64 ->word 64 ->Prop):=forall i,w2n i<count ->exists tab key old,Yl s(YhU log i)0=Word tab/\Yl s(YhU log i)8=Word key/\ Yl s(YhU log i)24=Word old/\allowed tab key.
Lemma YeK0 {F}(s:state 64 F)log A:Yuc s log 0 A.
Proof. intros i I;lia. Qed.
Theorem YeK1 {F} root(start s t:state 64 F)deleting tail log n tab key flag old ret A:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->w2n log+YP<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "kc")key ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]) ->Yuc s log(w2n n)A ->A tab key ->reached root start(Ye33 deleting tail)s ->evaluate(Ye33 deleting tail,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ globals z=globals s/\Yuc z log(w2n n+1)A.
Proof.
intros J N Cap Room T K O Hist Good Site Run.
destruct(Ye34 _ _ _ _ _ _ _ _ _ _ _ _ _ J N Cap Room T K O Site Run)as(z&fin&Z&Ev&Exit&G& (Tab&Key&Flag&Old) &Frame).
exists z,fin;refine(conj Z(conj Ev(conj Exit(conj G _)))).
intros i Below;destruct(classic(i=n))as[->|Ne].
- exists tab,key,old;auto.
- assert(Lt:w2n i<w2n n)by(assert(w2n i<>w2n n)by(intro E;apply Ne;rewrite<-(n2w_w2n i),<-(n2w_w2n n);now rewrite E);lia).
destruct(Hist i Lt)as(a&k&v&H1&H2&H3&H4).
exists a,k,v;rewrite !(Frame i _ Lt)by lia;auto.
Qed.
End QKe.
Module QNi.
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
Import QZ QN QT QJ Qx2 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qaa QaQ Qa9 Qab QaE.
Import QaZ ProtectedGlobal.
Import Qau.
Import QPK QKe.
Lemma YeK2 {F}(s t:state 64 F)log count n A:Yuc s log n A ->count<=n ->n<=YbQ ->w2n log+YP<=dimword 64 ->YeJz s t log ->Yuc t log count A.
Proof.
intros Hist Cut Cap Fit Keep i I;destruct(Hist i ltac:(lia))as(tab&key&old&T&K&V&Ok).
assert(Word:forall off,off+8<=32 ->Yl t(YhU log i)off=Yl s(YhU log i)off).
{ intros off Size;destruct(YzS log i ltac:(lia)Fit)as(Pos&End).
unfold Yl;apply Keep;unfold YD;rewrite Yq by lia;lia. }
exists tab,key,old;rewrite !(Word _)by lia;auto.
Qed.
End QNi.
Module Qaxo.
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
Import QQ QcU Qad QaQ Qa9 Qae Qab QaxW Qau QBA Qm5 QCK QaJ.
Import QN9.
Definition YeK3 {F}(en fin:state 64 F)rv:= (exists k v,Ya en(strlit "key")k/\Ya en(strlit "value")v/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin)) \/evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin).
Lemma YeK4 {F}(s t:state 64 F)hp row base len rv:Ybl s hp row ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo row) ->88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->Yau(fun b n=>b=base/\n=len)row ->YeK3 s t rv ->forall x,YD base len x ->memory t x=memory s x.
Proof.
intros R H Fit M T Lo Size End Apart[(k&v&K&V&SetRun)|Del]x Cell.
- apply(YJv s t hp row k v rv x R H Fit M T K V SetRun).
exists base,len;exact(conj Lo(conj Size(conj End(conj(proj1(YfV _ row)Apart base len(conj eq_refl eq_refl))Cell)))).
- apply(Ywu s t row hp rv R(proj1 M)T Del);intros(b&n&Seg&Start&Finish).
pose proof(Apart base len b n(conj eq_refl eq_refl)Seg)as Sep.
unfold YD in Cell;unfold YU in Sep;destruct Sep;lia.
Qed.
Theorem YeK5 {F}(s t:state 64 F)tx hp log buf outer rows rv:YnR s tx hp log buf outer rows ->88<=w2n tx ->w2n tx+72<=w2n hp ->mapped s -> (YeJw s tx hp log outer rows \/exists r,YaT s hp r/\Ya s(strlit "t")(Yo r) /\w2n tx+72<=w2n(Yo r)) ->YeK3 s t rv ->forall x,YD tx 72 x ->memory t x=memory s x.
Proof.
intros(_&_&_&_&H&Fit&_)Low End M[(r&T&R&Apart)|(r&R&T&Order)]Run.
- refine(YeK4 s t hp r tx 72 rv R H Fit M T Low ltac:(lia)End _ Run).
intros b n c k E S;exact(Apart b n c k(or_introl(or_introl E))S).
- exact(YeK4 s t hp r tx 72 rv(proj1 R)H Fit M T Low ltac:(lia)End(YeJ2 s hp r tx 72 R Order)Run).
Qed.
End Qaxo.
Module Qaxp.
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
Import QZ QN QT QJ Qx2 QaxM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaQ Qac Qa9 Qks Qab Qau QBA QLU QaE QnT.
Import QPn QaxN ProtectedGlobal.
Import Qaxo.
Lemma YeK6 {F}(s t:state 64 F)tx hp log buf outer prior n:mapped s ->YnR s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yo outer) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n<=YbQ ->Yzi s log(w2n n)outer prior ->Ymi s log(w2n n)hp outer ->let i:=(n-n2w 1)%w in Yl s(YhU log i)0=Word(Yo outer) ->evaluate(journal_body,s)=(None,t) ->forall x,YD tx 72 x ->memory t x=memory s x.
Proof.
intros M Dir Tx Order Count(Pos&Cap)Ptrs Keys i Target Run.
assert(Below:w2n i<w2n n)by(unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1<w2n n);lia).
destruct(Keys i Below Target)as(key&K0&Reg).
pose proof Dir as(_&_&_&_&H&Fit&J&_& (R&Log&_) &_).
pose proof(Yjz s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
destruct(YeIC s t log n outer prior key(proj1 M)J Count Pos Ptrs Target K0 Run)as(en&fin&rv&T&K&Before&After&Branch).
pose proof(YeJm s en tx hp log buf outer prior i Dir ltac:(lia)Before)as Den.
pose proof Den as(_&_&_&_&_&_&_&_& (Re&_) &_).
assert(Fin:forall x,YD tx 72 x ->memory fin x=memory en x).
{ destruct Branch as[(At&Del)|(At&SetRun&ptr&V0&V&Own)].
- apply(YeK5 en fin tx hp log buf outer prior rv Den Tx ltac:(lia)(path_mapped _ _ _ _ M At) (or_intror(ex_intro _ outer(conj Re(conj T Order))))(or_intror Del)).
- apply(YeK5 en fin tx hp log buf outer prior rv Den Tx ltac:(lia)(path_mapped _ _ _ _ M At) (or_intror(ex_intro _ outer(conj Re(conj T Order))))(or_introl(ex_intro _ key(ex_intro _ ptr(conj K(conj V SetRun)))))). }
intros x Cell;change(memory(Yj t)x=memory s x);rewrite After;change(memory fin x=memory s x);rewrite(Fin x Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before).
Qed.
End Qaxp.
Module QM5.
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
Import QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaQ Qa9 Qab Qau QaE.
Import ProtectedGlobal.
Definition YeK7 {F}(s t:state 64 F)tx log:=forall x,YD tx 72 x \/YD log YP x ->memory t x=memory s x.
End QM5.
Module Qaxq.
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
Import Qbi Qa9 Qat QaL QT QU QN Qha Qab QaT Qa0 QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QBA QEC QaR Qapu QbE Qbm.
Import QN9 QaT Qacp QaD QaE QaL Qa0.
Definition YeK8 {F}(s:state 64 F)bs tx msg tab:=exists base rows spec, ((base=bs/\rows=List.app block_rows[YaL]) \/(base=tx/\rows=tx_rows) \/(base=msg/\rows=message_access_rows)) /\ List.In spec rows/\Yan s base(record_offset spec)tab.
Lemma YeK9 {F}(s:state 64 F)base rows items spec tab:List.Forall2(YaU s base)rows items ->List.In spec rows ->Yan s base(record_offset spec)tab ->exists r,List.In r items/\Yo r=tab.
Proof.
intros R I(_&Read);destruct(Ybv s base rows items spec R I)as(pre&r&post& -> & (_&Eq) &_).
exists r;split;[apply List.in_or_app;right;left;reflexivity|congruence].
Qed.
Theorem YeKA {F}(s:state 64 F)bs tx hp log key outer prior msg fence first owns tab:Y7 s bs tx msg fence first owns ->owns tx 72 ->owns log YP -> (forall r,List.In r prior ->forall b n,YV r b n ->owns b n) ->YnR s tx hp log key outer prior ->Ya s(strlit "t")tab ->tab<>Yo outer ->YeK8 s bs tx msg tab ->YeJw s tx hp log outer prior.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)Tx Log Covered(_&Slot&_&_&H&_&_&_& (R&_) &_)T Other(base&specs&spec&Which&InSpec&Entry).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
set(items:=List.app(List.app old fresh)warm)in*.
assert(Member:exists r,List.In r items/\Yo r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(YeK9 s bs _ _ spec tab Bl InSpec Entry)as(r&I&E);exists r;split;[unfold items;apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YeK9 s tx _ _ spec tab Tr InSpec Entry)as(r&I&E);exists r;split;[unfold items;apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YeK9 s msg _ _ spec tab W InSpec Entry)as(r&I&E);exists r;split;[unfold items;apply List.in_or_app;auto|exact E]. }
destruct Member as(r&I&Id).
pose(os:=Build_record_table 32 20 24 8).
assert(Io:List.In os tx_rows)by(unfold tx_rows,os;cbn;tauto).
destruct(YeK9 s tx _ _ os(Yo outer)Tr Io Slot)as(o&O&Address).
assert(Oi:List.In o items)by(unfold items;apply List.in_or_app;left;apply List.in_or_app;auto).
assert(Eq:o=outer)by(exact(Ydw8 s hp hp o outer(proj1(proj1 Group o Oi))(proj1 R)Address));subst o.
destruct(proj1 Group r I)as(Ready&Apart).
exists r;refine(conj _(conj Ready _));[rewrite Id;exact T|].
intros b n c k[[(-> & ->)|[Seg|(q&Q&Seg)]]|(-> & ->)]S.
- exact(Apart _ _ _ _ Tx S).
- exact(proj2 Group r outer I Oi ltac:(congruence)_ _ _ _ Seg S).
- exact(Apart _ _ _ _(Covered q Q b n Seg)S).
- exact(Apart _ _ _ _ Log S).
Qed.
End Qaxq.
Module Qaxr.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaM QaX QaQ Qat.
Import QcT QaW Qav Qaq.
Definition journal_name f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "jdel").
Definition journal_call(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>journal_name f|_=>false end.
Definition YeKB off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w off)]).
Definition YeKC(f:funname)(x:exp 64):bool:=match x with|panLang.Load One(Op asm.Add[Var Global g;Const off])=>bool_decide(g=strlit "ts")&& ((w2n off=?64)|| (bool_decide(f=strlit "jset")&&((w2n off=?16)||(w2n off=?48)))) |Var Local g=>bool_decide(g=strlit "outer")||(bool_decide(f=strlit "jset")&&bool_decide(g=strlit "inner")) |_=>false end.
Definition YeKD(p:prog 64):bool:=match p with|panLang.Call _ f(x::_)=>YeKC f x|_=>false end.
Definition YeKE(p:prog 64):bool:=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")|_=>false end.
Example journal_origin_checks:forallb(Yrq YeKE journal_name)(functions guestAst)=true/\ forallb(YaD(Yiw YeKE(fun _=>false))(fun _=>true))(functions guestAst)=true/\ forallb YeKD(Ye1 journal_call QG.entry_call)=true/\ List.length(Ye1 journal_call QG.entry_call)=7%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeKF {F}(start en:state 64 F)body:code start=Yi ->(body=Yh guestFn_jset \/body=Yh guestFn_jdel) ->reached QG.entry_call start body en ->exists kind f x xs caller ls rt,reached QG.entry_call start(panLang.Call kind f(x::xs))caller/\ journal_name f=true/\YeKC f x=true/\QJ.entry_call caller f(x::xs)body ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros C Kind At;destruct journal_origin_checks as(Names&Parents&Sites&_).
assert(M:YeKE body=true)by(destruct Kind as[->| ->];reflexivity).
destruct(Ygm YeKE(fun _=>false)journal_name Names Parents QG.entry_call start en body C eq_refl eq_refl At M)as(p&u&Seen&_& [Bad|(f&args&ls&rt&N&Call&Enter& ->)]);[discriminate Bad|].
assert(Mark:journal_call p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];exact N).
pose proof(Yc7 journal_call _ _ _ _ C Seen Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)Sites p Member)as Allowed.
destruct p;try discriminate Allowed;destruct Call as[-> ->];destruct args as[|x xs];[discriminate Allowed|].
eexists;exists f,x,xs,u,ls,rt;exact(conj Seen(conj N(conj Allowed(conj Enter eq_refl)))).
Qed.
End Qaxr.
Module Qaxs.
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
Import Qa9 Qat QaL QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QEC.
Import QaT QaL.
Import Qaxr.
Lemma YeKG {F}(s:state 64 F)tx off tab:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->eval s(YeKB off)=Some(ValWord tab) ->Yan s tx off tab.
Proof.
intros G Read;cbn[YeKB eval extra.OPT_MMAP]in Read;rewrite G in Read.
change(mem_load One(tx+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab))in Read.
rewrite(proj1 WORD_ADD_0)in Read;cbn[mem_load mem_load_f]in Read;destruct(classical_dec _)as[D|No];[|discriminate Read].
split;[exact D|injection Read as Eq;exact Eq].
Qed.
End Qaxs.
Module Qaxt.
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
Import QT QU Qbg QaE QiN QLK QaZo QaM QQ QJ Qab QN Qa1 Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Y2Z:=Dec(strlit "klen")One Yd38(YczB Ye2x).
Lemma YeKH {F} root(start s t:state 64 F)hp log n tab x y ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->w2n log+YP<=dimword 64 ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start Y2Z s ->evaluate(Y2Z,s)=(Some(panSem.Return ret),t) ->exists z fin next,reached root start YOb z/\evaluate(YOb,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\ YUo s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(YczD Ye2x root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Ye2y root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
exists z,fin,(Yac hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qaxt.
Module Qaxu.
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
Import QU Qbg QaE QaZo Qx2 QaM QQ QJ Qab QN Qa1 Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qarv QaxM QiN Qaxt Qyg Qat QZ Qaa.
Definition YeKI deleting tail:=Dec(strlit "klen")One Yd38(YczB(Ye33 deleting tail)).
Theorem YeKJ {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret outer prior:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->Yzi s log(w2n n)outer prior -> (tab=Yo outer ->Ye31 deleting flag<>Word(n2w 0) ->exists ptr,old=Word ptr/\YgF prior ptr) ->reached root start(YeKI deleting tail)s ->evaluate(YeKI deleting tail,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\Yzi z log(w2n n+1)outer prior.
Proof.
intros M H Fit LogEnd J N Room T O Past New At Run.
unfold YeKI in At,Run.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(YczD _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yl mid(YhU log i)off=Yl s(YhU log i)off).
{ intros i off In Size;destruct(YzS log i ltac:(lia)Bound)as(Pos&End).
unfold Yl;apply W;left;rewrite Yq by lia;lia. }
assert(History:Yzi mid log(w2n n)outer prior).
{ intros i In Table Flag;rewrite(Word i 0 In ltac:(lia))in Table;rewrite(Word i 16 In ltac:(lia))in Flag;rewrite(Word i 24 In ltac:(lia));exact(Past i In Table Flag). }
destruct(YeHy root start mid done_ deleting tail log n(panSem.Word tab)(panSem.Word hp)flag old ret outer prior Jm Nm Room Bound Tm K Om History ltac:(intros Id Pos;injection Id as Id;exact(New Id Pos))Record Body)as(z&fin&Next&Pub&Fz&Final).
exists z,fin;exact(conj Next(conj Pub(conj(eq_trans Frame Fz)Final))).
Qed.
End Qaxu.
Module Qaxv.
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
Import Qbf QaB QT Qaaz QU QaE QiN Qx2 QQ QbX QJ Qab Qfv QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qab0 Qaxu QaxM Qarv Qpa Qyg Qat Qks QcU QZ.
Theorem YeKK {F} root(start s t:state 64 F)hp log n tab addr ret outer prior:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->YaT s hp outer ->Yhr s(Yo outer)(n2w(Yaw outer)*n2w 8)%w(YgF prior) ->Yzi s log(w2n n)outer prior ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start YH1 z/\evaluate(YH1,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\w2n n<YbQ/\Yzi z log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past At Run;rewrite journal_set_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIa v(YUQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaG journal_guard Y7X b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd34 b u(n2w YbQ)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbQ)in Room.
assert(V:reached root start Y7X b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(read:=st)in Get end.
assert(New:tab=Yo outer ->Ye31 false(Word x)<>Word(n2w 0) ->exists ptr,Word y=Word ptr/\YgF prior ptr).
{ intros Eq;apply(YeHz read mid hp outer prior tab addr x y false(proj1 M)eq_refl eq_refl(YiZ s read hp outer eq_refl Row)ltac:(exact(Y0q s read hp outer _ _ Row eq_refl ltac:(intros;reflexivity)Owned))Get ltac:(discriminate)ltac:(congruence)). }
assert(PastB:Yzi b log(w2n n)outer prior).
{ unfold Yzi,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(YeKJ root start b last false YH1 hp log n tab(Word x)(Word y)ret outer prior Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old PastB New V Tail)as(z&fin&Next' &Pub&Fz&Safe);exists z,fin;exact(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room Safe)))).
Qed.
End Qaxv.
Module Qaxw.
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
Import Qbf QaB QT Qaaz QU QaE QiN Qaxt QLK QQ QbX QJ Qab Qaj Qvb Qfv QN Qa1 Qae Qqb Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YeKL:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap"))) (Call(Some(None,None))(strlit "trap_with")[Const(n2w 5)])Skip.
Lemma YeKM {F}(s t:state 64 F)cap:code s=Yi ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(YeKL,s)=(None,t) ->t=s/\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold YeKL in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(Ya8B s t _ None C E).
Qed.
Definition YeKN:exp 64:=Cmp asm.Equal(RField 0(Var Local(strlit "old")))(Const(n2w 0)).
Definition YeKO:=Seq YeKL Y2Z.
Definition Y7q:=If YeKN(panLang.Return(Const(n2w 0)))Skip.
Lemma YeKP {F} root(start s t:state 64 F)ret:reached root start(Seq Y7q YeKO)s ->evaluate(Seq Y7q YeKO,s)=(Some(panSem.Return ret),t) ->Yj t=Yj s \/(reached root start YeKO s/\evaluate(YeKO,s)=(Some(panSem.Return ret),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y7q,s))as[[r|]u]eqn:G in Run.
- injection Run as -> ->;left;rewrite evaluate_eqn in G;cbn[Y7q evaluate_body]in G;destruct(eval s YeKN)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;[rewrite(return_state _ _ _ _ G);reflexivity|rewrite evaluate_eqn in G;discriminate G].
- assert(U:u=s).
{ rewrite evaluate_eqn in G;cbn[Y7q evaluate_body]in G;destruct(eval s YeKN)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G;try congruence;destruct(_<=?_)in G;congruence. }
subst u;right;split;[eapply reached_child;[exact At|apply seq_right_run;exact G]|exact Run].
Qed.
Definition YeKQ:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq Y7q YeKO).
Example journal_delete_shape:Yh guestFn_jdel=YeKQ.
Proof. reflexivity. Qed.
Theorem YeKR {F} root(start s t:state 64 F)hp log ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists z fin next,reached root start YOb z/\evaluate(YOb,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\ YUo s z hp next log/\ (forall k,List.In k[strlit "t";strlit "key"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M H Fit Bound J Cap At Run;rewrite journal_delete_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIa v(YUQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Get M).
assert(G:globals b=globals s)by exact Gl.
destruct(YeKP root start b last ret Next Body)as[Early|(Visit&Work)].
- left;change(Yx(Yj t)=Yx s);rewrite End,Early.
unfold Yx;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl.
- right;destruct(YaG YeKL Y2Z b last ret eq_refl Work)as(u&Guard&Tail).
destruct(YeKM b u(n2w YbQ)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
assert(Path:reached root start Y2Z b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tab:exists tab,Ya b(strlit "t")tab).
{ destruct(returned_decl _ _ _ _ _ _ _ Tail)as(xv&z&Read&_);unfold Yd38 in Read;cbn[increment eval extra.OPT_MMAP]in Read.
destruct(FLOOKUP(locals b)(strlit "t"))as[[[w]| |]|]eqn:Tb in Read;try discriminate Read;exists w;exact Tb. }
destruct Tab as(tab&Tb);assert(O:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YeKH root start b last hp log n tab(Word x)(Word y)ret Mb ltac:(unfold Yn;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb O Path Tail)as(z&fin&hp' &Seen&Pub&Last&_&Align&Range&Names&Domain&Byte&Protect&Locals).
destruct(evaluate_invariants _ _ _ _ Get)as(D&_&B&_).
exists z,fin,hp';split;[exact Seen|split;[exact Pub|split;[exact(eq_trans End Last)|]]].
split;[exact Align|split;[exact Range|split;[now rewrite Names,G|]]].
split;[rewrite Domain;exact D|split;[rewrite Byte;exact B|split]].
+intros a Away Outside;rewrite(Protect a Away Outside);exact(f_equal(fun m=>m a)Mem).
+intros k In;rewrite(Locals k ltac:(cbn[List.In]in*;tauto)).
destruct In as[<-|[<-|[]]];unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qaxw.
Module Qaxx.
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
Import Qbf QaB QT Qaaz QU QaE QiN QQ QbX QJ Qab Qfv QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QLK Qaxw Qaxt Qaxu QaxM Qarv Qaj Qpa Qyg Qat Qks QcU QZ.
Theorem YeKS {F} root(start s t:state 64 F)hp log n tab addr ret outer prior:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->YaT s hp outer ->Yhr s(Yo outer)(n2w(Yaw outer)*n2w 8)%w(YgF prior) ->Yzi s log(w2n n)outer prior ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) -> (Yx t=Yx s) \/exists z fin,reached root start YOb z/\evaluate(YOb,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\w2n n<YbQ/\Yzi z log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past At Run;rewrite journal_delete_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIa v(YUQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:Yj last=Yj b ->Yx t=Yx s).
{ intro Fm;change(Yx(Yj t)=Yx s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn Y7q)in Body;cbn[Y7q YeKN evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _<-;reflexivity. }
destruct(YeKP root start b last ret Next Body)as[Same|(Visit&Work)];[left;exact(Early Same)|right].
destruct(YaG YeKL Y2Z b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeKM b u(n2w YbQ)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbQ)in Room.
assert(V:reached root start Y2Z b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(read:=st)in Get end.
assert(New:tab=Yo outer ->Ye31 true(Word x)<>Word(n2w 0) ->exists ptr,Word y=Word ptr/\YgF prior ptr).
{ intros Eq;apply(YeHz read mid hp outer prior tab addr x y true(proj1 M)eq_refl eq_refl(YiZ s read hp outer eq_refl Row)ltac:(exact(Y0q s read hp outer _ _ Row eq_refl ltac:(intros;reflexivity)Owned))Get ltac:(intros;exact Positive)ltac:(congruence)). }
assert(PastB:Yzi b log(w2n n)outer prior).
{ unfold Yzi,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(YeKJ root start b last true YOb hp log n tab(Word x)(Word y)ret outer prior Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old PastB New V Tail)as(z&fin&Next' &Pub&Fz&Safe);exists z,fin;exact(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room Safe)))).
Qed.
End Qaxx.
Module Qaxy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaxm QaxM Qx2 QLK Qfc Qaf QJ Qab Qac QQ QcU Qat Qae QaQ QN QT QU Qad QaE.
Open Scope N_scope.
Definition YeKT(p:prog 64):=match p with Assign Global _ _=>true|_=>false end.
Definition YeKU f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_del").
Definition YeKV:=checked_frame_control YeKT YeKU.
Example journal_control_checked:YeKV YH1=true/\YeKV YOb=true/\YeKV(Yh guestFn_state_restore)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YeKW {F}(en:state 64 F)(log:word 64):=exists hp row key value,YaT en hp row/\Yn en hp/\w2n hp<=w2n Yy/\Ya en(strlit "t")(Yo row) /\ Ya en(strlit "key")key/\Ya en(strlit "value")value/\w2n log+YP<=w2n(Yo row) /\w2n log+YP<=w2n hp.
Definition YeKX {F}(en:state 64 F)(log:word 64):=exists hp row,YaT en hp row/\Ya en(strlit "t")(Yo row) /\w2n log+YP<=w2n(Yo row).
Local Opaque evaluate Yi guestAst.
Theorem YeKY {F} root(start s t:state 64 F)p log count outer prior ret:mapped start ->88<=w2n log ->count<=YbQ ->YeKV p=true -> (forall en,reached root start(Yh guestFn_htab_set)en ->YeKW en log) -> (forall en,reached root start(Yh guestFn_htab_del)en ->YeKX en log) ->reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yzi s log count outer prior ->Yzi t log count outer prior.
Proof.
intros M Low Cap Check Sets Deletes At Run Past.
set(P:=fun u:state 64 F=>Yzi u log count outer prior).
assert(Calls:Yyp root start P YeKU).
{ intros f vs body ls sh Allowed Lookup en fin rv Site Ev Hist.
unfold YeKU in Allowed;apply orb_true_iff in Allowed as[A|A];apply bool_decide_spec in A;subst f.
- assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Sets en Site)as(h&r&k&v&Row&H&Fit&T&K&V&Before&Top).
exact(YeJt en fin h r log count outer prior k v rv Row H Fit(path_mapped _ _ _ _ M Site)T K V Low Before Top Cap Hist Ev).
- assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Deletes en Site)as(h&r&Row&T&Before).
exact(YeJu en fin h r log count outer prior rv Row(YN _ _(proj1 M)_ _ Site)T Before Cap Hist Ev). }
assert(Global:forall q,YeKT q=true ->YHg root start P q).
{ intros q CheckG;destruct q;try discriminate CheckG;destruct v;try discriminate CheckG.
intros en fin res Site Ev Good Hist;rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval en e)as[x|]in Ev;[destruct(is_valid_value _ _ _ _)in Ev|];injection Ev as _<-;exact Hist. }
exact(YNH root start P(proj1 M)YeKT YeKU Calls Global p Check s t _ At Run Logic.I Past).
Qed.
End Qaxy.
Module Qaxz.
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
Import QU Qbg QaE QaZo Qx2 QaM QQ QJ Qab QN Qa1 Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qarv QiN Qaxt Qat QZ Qaa Qaxu QNc QLU QcU.
Lemma YeKZ {F}(s:state 64 F)hp row bytes:YaT s hp row ->Ya s(strlit "t")(Yo row) ->eval s Yd38=Some(ValWord bytes) ->w2n bytes=Yaw row.
Proof.
intros((_&Wide&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)T Read.
destruct Lay as(_&_&_&_&_& (_&Size) &_).
unfold Yd38 in Read;cbn[increment eval extra.OPT_MMAP]in Read;rewrite T in Read.
change(mem_load One(Yo row+(n2w 0+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord bytes))in Read.
rewrite(proj1 WORD_ADD_0)in Read;cbn[mem_load mem_load_f]in Read;destruct(classical_dec _)in Read;[|discriminate Read].
unfold Yl in Size;rewrite Size in Read;injection Read as<-;destruct Wide as[[->|[->|[->| ->]]]| ->];reflexivity.
Qed.
Theorem YeKa {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret outer:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->aligned 3 hp ->YaT s hp outer ->Ymi s log(w2n n)hp outer ->reached root start(YeKI deleting tail)s ->evaluate(YeKI deleting tail,s)=(Some(panSem.Return ret),t) ->exists bytes z fin,eval s Yd38=Some(ValWord bytes) /\reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\w2n hp+w2n bytes<=w2n(Yac hp bytes)<=w2n Yy/\Yn z(Yac hp bytes) /\Ymi z log(w2n n+1)(Yac hp bytes)outer.
Proof.
intros M H Fit LogEnd J N Room T O Align Row Past At Run.
unfold YeKI in At,Run.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(YczD _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yl mid(YhU log i)off=Yl s(YhU log i)off).
{ intros i off In Size;destruct(YzS log i ltac:(lia)Bound)as(Pos&End).
unfold Yl;apply W;left;rewrite Yq by lia;lia. }
destruct(Ye34 root start mid done_ deleting tail log n(panSem.Word tab)(panSem.Word hp)flag old ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Fz&Names& (Target&Copy&_) &Keep).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold Yn;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
intros i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key&K0&Reg);exists key;split.
+rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+exact(YeJi hp outer key(Yac hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(YeJh s hp outer(Yac hp bytes)Row Align).
+unfold Yac;apply aligned_align.
+rewrite Id in T;rewrite<-(YeKZ s hp outer bytes Row T Read);exact Span.
Qed.
End Qaxz.
Module Qay0.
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
Import Qbf QaB QT Qaaz QU QaE QiN Qx2 QQ QbX QJ Qab Qfv QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qab0 Qaxu Qat QcU QZ QLU Qaxz.
Theorem YeKb {F} root(start s t:state 64 F)hp log n tab ret outer:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaT s hp outer ->aligned 3 hp ->Ymi s log(w2n n)hp outer ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top z fin,reached root start YH1 z/\evaluate(YH1,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\w2n n<YbQ/\w2n hp<=w2n top<=w2n Yy/\aligned 3 top/\Yn z top/\Ymi z log(w2n n+1)top outer.
Proof.
intros M H Fit Bound J Cap Count T Row Al Past At Run;rewrite journal_set_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIa v(YUQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaG journal_guard Y7X b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd34 b u(n2w YbQ)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbQ)in Room.
assert(V:reached root start Y7X b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:Ymi b log(w2n n)hp outer).
{ unfold Ymi,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaT b hp outer)by(exact(Yh6 s b hp outer Mem Dom Byte Row)).
destruct(YeKa root start b last false YH1 hp log n tab(Word x)(Word y)ret outer Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)as(bytes&z&fin&_&Next' &Pub&Fz&Range&Heap&Safe).
exists(Yac hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Safe))))))).
- lia.
- unfold Yac;apply aligned_align.
Qed.
End Qay0.
Module Qay1.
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
Import Qbf QaB QT Qaaz QU QaE QiN QQ QbX QJ Qab Qfv QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QLK Qaxw Qaxt Qaxu Qaj Qat QcU QZ QLU Qaxz.
Theorem YeKc {F} root(start s t:state 64 F)hp log n tab ret outer:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaT s hp outer ->aligned 3 hp ->Ymi s log(w2n n)hp outer ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) -> (Yx t=Yx s) \/exists top z fin,reached root start YOb z/\evaluate(YOb,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\w2n n<YbQ/\w2n hp<=w2n top<=w2n Yy/\aligned 3 top/\Yn z top/\Ymi z log(w2n n+1)top outer.
Proof.
intros M H Fit Bound J Cap Count T Row Al Past At Run;rewrite journal_delete_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIa v(YUQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:Yj last=Yj b ->Yx t=Yx s).
{ intro Fm;change(Yx(Yj t)=Yx s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn Y7q)in Body;cbn[Y7q YeKN evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _<-;reflexivity. }
destruct(YeKP root start b last ret Next Body)as[Same|(Visit&Work)];[left;exact(Early Same)|right].
destruct(YaG YeKL Y2Z b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeKM b u(n2w YbQ)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbQ)in Room.
assert(V:reached root start Y2Z b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(PastB:Ymi b log(w2n n)hp outer).
{ unfold Ymi,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaT b hp outer)by(exact(Yh6 s b hp outer Mem Dom Byte Row)).
destruct(YeKa root start b last true YOb hp log n tab(Word x)(Word y)ret outer Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)as(bytes&z&fin&_&Next' &Pub&Fz&Range&Heap&Safe).
exists(Yac hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Safe))))))).
- lia.
- unfold Yac;apply aligned_align.
Qed.
End Qay1.
