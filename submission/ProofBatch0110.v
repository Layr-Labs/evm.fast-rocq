From Candidate Require Import ProofBatch0102 ProofBatch0108 ProofBatch0080 ProofBatch0092 ProofBatch0109 ProofBatch0090 ProofBatch0067 ProofBatch0054 ProofBatch0057 ProofBatch0009 ProofBatch0000 ProofBatch0063 ProofBatch0022 ProofBatch0091 ProofBatch0012 ProofBatch0081 ProofBatch0027 ProofBatch0058 ProofBatch0036 ProofBatch0007 ProofBatch0005 ProofBatch0082 ProofBatch0056 ProofBatch0003 ProofBatch0062 ProofBatch0055 ProofBatch0097 ProofBatch0018 ProofBatch0028 ProofBatch0026 ProofBatch0014 ProofBatch0011 ProofBatch0089 ProofBatch0084 ProofBatch0093 ProofBatch0103 ProofBatch0099 ProofBatch0069 ProofBatch0034 ProofBatch0043 ProofBatch0013 ProofBatch0095 ProofBatch0100 ProofBatch0101 ProofBatch0078 ProofBatch0086 ProofBatch0004 ProofBatch0096 ProofBatch0035 ProofBatch0033 ProofBatch0042 ProofBatch0015 ProofBatch0075 ProofBatch0077 ProofBatch0023 ProofBatch0088 ProofBatch0047 ProofBatch0094 ProofBatch0071 ProofBatch0079 ProofBatch0076 ProofBatch0073 ProofBatch0044 ProofBatch0046 ProofBatch0106 ProofBatch0107 ProofBatch0020 ProofBatch0083 ProofBatch0024 ProofBatch0105 ProofBatch0016 ProofBatch0019 ProofBatch0066 ProofBatch0041 ProofBatch0098 ProofBatch0045 ProofBatch0025 ProofBatch0006 ProofBatch0072 ProofBatch0037 ProofBatch0001 ProofBatch0085 ProofBatch0070 ProofBatch0061 ProofBatch0049 ProofBatch0059 ProofBatch0030 ProofBatch0038 ProofBatch0039 ProofBatch0074 ProofBatch0053 ProofBatch0065 ProofBatch0051 ProofBatch0060 ProofBatch0064.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.

Module QcJF.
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
Import QaKh QbYC Qtj QaXU Qpa Qbnx Qcve Qb4a QbKy QcJE Q9E QbM Qas QgW Qcj QY QU QBk QuS QatP QcW Qap Qf7 Qcc QaE QbQ Qm4 QaD Qpb QQ QKc QOg QwA Qqk QaH QTV Qac Qni QeX QN QdO Qay Qet QV2 Qcd.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma YfXh(origin s u a c:S)parked child parent previous:
let builder:=BuilderKeyBuffer buf in
let Good:=fun v:S=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
mapped u ->Ya u(strlit "child")child ->YG parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yht,u)=(None,a) ->evaluate(Ynh,a)=(None,c) ->
Good u ->Good c.
Proof.
intros builder Good BL LT Joint Ch M Name Fr Low Gap Parent Iu Buf Zero View Roll Account Gu.
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Iu Buf(or_introl Zero)View Roll W)as(_ & _ & Ia & _ & High & _).
injection View as Mem Dom Be.
refine(YkBy bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
a c parent Fr(YP _ _ _ _ Roll M) (proj1(proj1 Ia))Account _).
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold YD in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:YeH u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u bound x Mem Dom Be Ra)(conj(Yhs s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YkTo bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin
u a child bound x y parked M Name Fc Ru(Ym7 s u child msg Mem Links)Roll Gu).
Qed.

Theorem YhvQ(start head x s u v:S)parked child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
YaK x child rec((parent,previous)::rest) ->YjD x s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->G s ->Y7i bs pl rows n bo arr tx log buf msg fence first s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yl u=Yl(Ye2 s parent previous) ->
Ya u(strlit "child")child ->
(p=Yji \/p=YkE) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live s s parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _)Act Cur(Pa & Pr & Ki & Ms)Ahead Pl Bo Frame Ch Which Arm Flow Current Prior.
pose proof Stack as(Ev & Rc & _);unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yae true::Yie) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YuC;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YOp s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yab u parent).
{ apply(Yio s u parent);[rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycn u bs tx msg fence first[(parent,previous)]).
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(YaLo start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
assert(Move:forall p,packet_live s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live s u p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
{ intros q I;refine(YbrW bs pl rows n bo arr tx log buf address msg fence first lo Before After s s u q Dom Byte _ _ I).
- intros key InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite Mem. }
destruct Which as[->| ->].
- destruct(Ya4a s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
refine(Ye0X s c v parked Yy8 parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow _).
exact(YfXh s s u a c parked child parent previous Before After Joint Act Mu Ch Fr Low Gap Parent Iu Bu Zero View Roll Account(Move parked Prior)).
- destruct(YbOv head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).
refine(Ye0X s c v parked YtA parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow _).
refine(Yheb s u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked
Mu Fr Above Ch Iu Cu Pu(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu After _(Move parked Prior)Succ).
destruct(Move parent Current)as(prior & St & Fl & Apart).
exists prior;split;[exact St|split;[exact Fl|]].
intros h r P R Reg b len d k Alloc;exact(Apart h r P R Reg b len d k(YbTO u s parent b len(eq_sym Mem)Alloc)).
Qed.
End Return.
End QcJF.

Module QdzG.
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
Import QaKh Qcj4 Qtj QaXU Qpa QcJF QbKy QcJE QTz Qas Qyl Qah QU Qce Qcz Qow QuS Qm5 QatP Qap QaE QaD QJ8 QQ QalU QwA Qqk QJ QN QyE QQ9 QcE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Local Abbreviation Frozen:=(fun origin v:S=>fun parked=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YjGt(en s last origin:S)result parent prev kind parked:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcz.finish_body en YdO s ->
YG parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,s)=(Some result,last) ->
(forall p v,(p=Yji \/p=YkE) ->
evaluate(p,s)=(None,v) ->Ywl v scratchStart(w2n prev)) ->
(forall p v o,(p=Yji \/p=YkE) ->
evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Frozen origin v parked) ->
Frozen origin last parked.
Proof.
intros BL LT M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(YiG,s)=(r,t) /\
((r=None /\evaluate(YiF,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YiG YiF,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YiG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(YlY YiF ltac:(unfold YlJ;cbn[List.In];tauto)t last exn(proj1(YP _ _ _ _ Pref M))Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold YiG in Run;apply(YaHL _ _ _ _ _ _ G)in Run.
pose proof(YaG7 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=Yji \/p=YkE) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yji;now split;[left|].
- exists YkE;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p & Which & Arm).
exact(Account p u _ Which Arm Flow).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p & Which & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(YlY YrJ ltac:(unfold YlJ;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
refine(YgRU bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
t last parent _(YP _ _ _ _ Prefix M)Fr Ev Release _).
exact(Yh9R bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
u t parent prev(YP _ _ _ _ Pick M)Gap(Range p u Which Arm)Run(Account p u None Which Arm(or_introl eq_refl))).
Qed.

Theorem YjGA(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop parked:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
Yq9 x en child rec parent prev kind message rest ->YjD x en ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped en ->G en ->Y7i bs pl rows n bo arr tx log buf msg fence first en ->
kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
Frozen en en parent ->Frozen en en parked ->Frozen en z parked.
Proof.
intros G Bx(Chain & Link & NZ & Child & Low & Gap & Ahead & Fr & Room & Act & Cur & LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow Current Prior.
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(Yar5 en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After en last z parked(eq_sym End)_).
refine(YjGt en u last en result parent prev kind parked Before After Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YcQq head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
exact(YhvQ bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v parked child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm Current Prior).
Qed.
End Return.
End QdzG.

Module QcJG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QlV QcH QjB Qh0 QvN Qb9 Qamx QaAp Q8L QY QT QlC QaS QN Qaq Qad.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate Yi.
Lemma YiqJ {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 x ws bs ->YjX pl bs msg item ->
Yqz x y ws bs ->YDA x y bs tx msg fence first ->
Yb1 x y bs tx msg fence first ->
(forall low,YaG low(globals x) ->YaG low(globals y)) ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
memaddrs y=memaddrs x ->be y=be x ->
Yb7 y ws bs /\YbB y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Placed Loc Band Words Pass Mono Key Dom Byte.
split.
{ refine(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed _).
intros;apply Band;lia. }
pose proof(YDR x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
pose(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
pose proof(Pass owns Rt)as Target.
refine(YNO y ws item kb bs pl rows n bo arr tx log builder msg fence first _
(proj1(proj2 C))(proj1(proj2(proj2 C)))Target).
destruct Target as(stop & os & fs & wm & Ptr & Align & Bound & _).
destruct C as((hp & H & Al & Lim & Base & Cache) & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold Yo in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(Yh4 x y hp stop ws item Cache Grow Key Dom Byte _).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & Ready).
destruct Placed as(l & u & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
intros b len a Region Within.
destruct Region as[(-> & ->)|S].
- unfold YA in Within;apply Band;lia.
- destruct(Loc b len S)as[(Low & Hi)|Late].
+ pose proof(Ytb x hp item Ready b len S).
unfold YA in Within;apply Band;lia.
+ exact(Words owns Rt b len(or_intror(or_intror S))Late a Within).
Qed.
End QcJG.

Module QdzH.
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
Import QGw Qae7 QakH Qr2 Qtj Q45 Qb9 Qpa QbpF QaW2 QCE Qas QY QT QU Qcz Qp7 QZ Qap QaE QaD QQ QJ QaR QN Qad Qbo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Rows:=fun(s:state 64 F)L=>Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Theorem Yire(s en mid:state 64 F)child message:
mapped en ->YD en child ->YG child ->G en ->Live en ->
returned_deposit s en mid child message ->
exists x y rv hp len key,
reached finish_body s(Yh guestFn_set_code)x /\
table_heap_frame en x hp(Yaa hp(len+n2w 8)%w) /\mapped x /\G x /\Live x /\YD x child /\
Yo x(Yaa hp(len+n2w 8)%w) /\
Ya x(strlit "code")hp /\Ya x(strlit "code_len")len /\Ya x(strlit "addr")key /\
Yj x message 32=panSem.Word key /\w2n len<=65536 /\w2n hp+w2n len<=w2n Yy /\
Yb1 en x bs tx msg fence first /\Yfe en x tx msg /\Yqj en x bs tx msg /\
YaDA en x child /\Yj x child 160=panSem.Word(n2w 0) /\
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
(forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L).
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp & os & fs & ws & H & Al & Cap & _).
destruct(Yb9l s en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(YXx en c x child _ _ Fr Fee Heap)as Step.
destruct(YdWJ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step(eq_trans Gl(f_equal(fun g=>g |+ (strlit "heap_ptr",ValWord(Yaa hp(len+n2w 8)%w))) (proj1 Fee))))as(Gx & Lx).
destruct(YaWg en x bs pl rows n bo arr tx log builder msg fence first _ _ Step
(Ypw en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P & C & R).
destruct(Yadd en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:YD x child)by(unfold YD;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
assert(Bridge:(forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L)).
{ split.
- intros L Start.
refine(Yv0 en x hp _ bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96)L Start Step _ Before After).
intros k I;rewrite Gl,(proj1 Fee);destruct I as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
- intros L End.
destruct Back as(MemG & Dom & Byte).
pose proof End as(prior & (rn & _ & _ & _ & _ & (p & old & fresh & warm & Ptr & Align & Lim & _) & _) & _).
assert(Globals:globals mid=globals y)by exact(f_equal snd MemG).
refine(Yv0 y mid p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96)L End _ ltac:(intros;now rewrite Globals)Before After).
constructor;[exact Ptr|unfold Yo;now rewrite Globals|exact Align|exact(conj(N.le_refl _)Lim)|
now rewrite Globals|now rewrite Globals|exact Dom|exact Byte|].
intros;now rewrite(f_equal fst MemG:memory mid=memory y). }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Step|]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step)
(conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Bridge)))))))))))))))))).
Qed.
End Install.
End QdzH.

Module Qcki.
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
Import QhC Qae7 QdzH Qr2 Qtj QeD Q6g Qa9K Qcja QCE Qas QY QT QU Qcz Qan Qp7 Qap QaD QbY QQ Qa6 Qai QJ Qac Qaa QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yg5p(head s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:Prop:=
let Rows:=fun(x:state 64 HostMemory.HostMemory)L=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in
exists x y rv hp len key L,reached finish_body s(Yh guestFn_set_code)x /\
mapped x /\Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
YAu x child rec bs tx msg /\YG child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\
Ycv bs tx msg fence first x key /\
Ya x(strlit "code")hp /\Ya x(strlit "code_len")len /\Ya x(strlit "addr")key /\
YbY x Yc3 Yc2 YF /\
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\Rows x L /\~Rows y L.

Theorem YfOn input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->YAu en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->Yah bs tx ->
Ycx bs tx msg fence first en child ->Yj en child 112=panSem.Word message ->
YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->
returned_deposit s en mid child message ->
Yl en=Yl s ->
(exists L,Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L /\
~Ybs mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->
Yg5p head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble Order
Loc Msg Fr Rlo Gap Sp Low Ret Frame(L & Start & Lost).
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(Yire head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Front & Back).
assert(Sep:Ycv bs tx msg fence first x key).
{ destruct Loc as(pm & addr & Ptr & Field & Held & Where).
rewrite Msg in Ptr;injection Ptr as <-.
assert(E:Yj x message 32=Yj en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yj;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YJ6 _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as <-.
destruct Held as[K|K];[now left|right;exact(Yb2 en x bs tx msg fence first addr Res K)]. }
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(Yc9h start x y rv Map Base(Yn _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx & Cells).
assert(Cx:YAu x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(YaJW en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Y6o en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
exists x,y,rv,hp,len,key,L;do 13(split;[assumption|]).
split;[apply Front;exact(YcK s en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)
msg fence first(w2n packet+96)L Before After Frame Start)|].
intro End;exact(Lost(Back L End)).
Qed.
End Qcki.

Module Qc3d.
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
Import QbwS Qr2 Qtj Qa4q QCE Qas QY QT QDp QCT QU Qp7 QaD QQ Qab QJ Qac Qag QaDR QN Qar Qad.
Open Scope N_scope.
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).
Local Lemma lookups:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Step:=YOF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.

Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.

Lemma Ye3G(x y:state 64 F):
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Rows x ->Rows y.
Proof.
intros Data D B Rx.
pose proof Rx as(prior & (rn & _ & _ & _ & _ & (p & old & fresh & warm & Ptr & Align & Lim & _) & _) & _).
assert(Gl:globals y=globals x)by exact(f_equal snd Data).
refine(Yv0 x y p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96)L Rx _ ltac:(intros;now rewrite Gl)Before After).
constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)Lim)|
now rewrite Gl|now rewrite Gl|exact D|exact B|].
intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.

Theorem Yh6O(s t:state 64 F)key ret:
mapped s ->G s ->Live s ->Rows s ->Ya s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Rows x ->
Yj x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y /\Rows y) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->Rows x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y /\Rows y) ->
Step s t /\Rows t.
Proof.
intros M Gs Ls Rs Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y /\Rows y).
assert(Lift:forall x,mapped x ->Step s x ->Rows x ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx & Lx & _).
split;[|exact(Ye3G x y E D B Wx)].
exact(YaD9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(YaAm head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(YYz s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx & Wx).
assert(Next:Step x y /\Rows y ->P(Yl y)).
{ intros(Sy & Wy).
pose proof(YaD9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(YP _ _ _ _ Eval Mx)St Wy). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(Gx & _);destruct(proj1(proj1 Gx))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YyG s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(Yx3 s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Wx Eval).
- intros y E D B;split;[|exact(Ye3G s y E D B Rs)];exact(YaAm head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End Qc3d.

Module QdzI.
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
Import Qcui Qb3H QaVp Qb3G Qcuh Qc3d QbwS QbzP Qr2 Qtj Qa4q QaGd QbeA Qas QY QT QbwT Qdl QuV Qp7 QaD QQ Qa6 QJ Qag Qaa QN QG Qaz QaO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation clear := (Yh guestFn_destroy_storage).

Theorem Yh4e L input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let Step:=YOF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in
let Write:=fun x y=>Step x y /\Yj y tx 32=Yj x tx 32 /\Rows y in
mapped start ->mapped s ->reached QG.entry_call start clear s ->G s ->Live s ->Rows s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Yah bs tx ->
evaluate(clear,s)=(Some(panSem.Return ret),t) ->
Step s t /\Rows t.
Proof.
intros D start G Live Step Rows Write Ms M Site Gs Ls Rs PL Before After Output Array Floor Order Body.
pose proof(proj1(proj1 Gs))as(_ & _ & _ & _ & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof Ls as(_ & (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & _) & _) & _) & _).
destruct(YbWc input ctxt s0 k s clear s bs tx log D Site(reached_root _ _)Bs Ts J BT)as(Key & Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A & I & Wx)(B & K & Wy);exact(conj(YaD9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)Wy)). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx & Lx & _) & _).
apply(Join x y W);split.
- exact(YaAm head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
exact(Ye3G bs pl rows n bo arr tx log buf msg fence first packet address Before After L x y E Dom B(proj2(proj2 W))). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
destruct(Ydnm head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap K Run)as(S & Eq & _).
refine(Lift y(YP _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
pose proof Lx as(_ & (_ & _ & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & Top & Fit & _) & _) & _).
pose proof(w2n_lt hp)as Dim.
destruct Order as(Lo & Hi).
destruct(Yjn x y(YE bs)v(proj1 Mx)K ltac:(lia)Run)as(Gl & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
exact(YDo x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L Lo Gap After Gl Dom B Keep(proj2(proj2 W))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _ & Rx).
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(S & Eq & _).
refine(Lift y(YP _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
exact(proj2(YaEv head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L Mx After Order Gx Rx K Run)).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & Eq & Rx).
pose proof(Yn _ _ _ _ _ _ Site Hit)as At.
pose proof(eq_trans Eq Sl)as Slot.
destruct(Ycih start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v
Ms Gx Lx PL Before After Output Array Floor Slot T K At Run)as(S & Keep & _).
refine(Lift y(YP _ _ _ _ Run Mx)(Join x y W(conj S(conj Keep _)))).
pose proof Rx as(_ & (_ & _ & _ & (h0 & outer & rws & _ & _ & Id & (_ & Slot0 & _) & _) & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof(proj2 Slot0)as S0;rewrite Slot in S0;injection S0 as Eq0;subst tab.
pose proof(proj2(proj1(proj2 Gx)))as Fields.
pose proof(Fields(Build_record_table 32 20 24 8)_ ltac:(cbn;auto 10)Slot)as High.
rewrite Id in T,High.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
set(builder:=BuilderKeyBuffer buf).
destruct(Ydsf x key bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
Mx Before After High T K(YdvT x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Lx))as(_ & _ & _ & Ext).
exact(YeCu QG.entry_call start x y key v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia)ltac:(lia)Before After At Run T K Rx Ext).
- exact(Lift s M(conj(YbPO head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl Rs))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S & _ & W);exact(conj S W).
Qed.
End QdzI.

Module QdzJ.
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
Import Qi7 QaA QbT QhC QaBY QaAq Qci9 Qr2 QJ3 Qtj Qazm QbOV QTB Qas Qcj QY QT QU Qan Qp7 Qap QbQ Qnl QaD Qhk QQ Qa6 QcsS Qai Qcf QJ QaW QS6 Qaa Qac0 QaR QN Qaq Qar QG QaO Qad Qcd QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yi0w {F} L(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped start ->Live origin ->G s ->Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L ->Yanb origin s bs tx msg fence first key ->
(forall a,Yct key 32 a ->YA key 32 a) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
reached QG.entry_call start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L.
Proof.
intros G Live Ms(_ & (_ & _ & _ & _ & _ & _ & Orig & _) & _) (_ & (_ & Fields) & _)
(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & Pf)Hash Q Before After Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key /\len=32)).
assert(Rs:YZ s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
destruct(YCD _ _ _ 5%nat(Build_record_table 48 32 32 8)Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields(Build_record_table 48 32 32 8)tab ltac:(cbn;auto 10)Slot)as Gap.
assert(Rows:Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj Cap(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof(YeOt start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia))as Step.
assert(Query:forall hp r,Yo s hp ->Yv r=tab ->YaM s hp r ->YHW hp r key).
{ intros hp r H A Tr.
pose proof(YcSx s bs tx msg fence first owns tab hp r key Rs(or_intror(conj eq_refl eq_refl))Q Slot H A Tr)as K0.
pose proof(proj2(Yczc s tab key hp r(YbxR s tab key K0)H A(proj1 Tr)))as Resident.
exact Resident. }
destruct(Step ltac:(intros hp r H A Tr;rewrite <-A;exact(Query hp r H A Tr)))
as((next & (c & Post) & Bound) & _).
exists next;split;[exists c;exact Post|exact Bound].
Qed.

Theorem Ykwk L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L ->YI3 s bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->Yah bs tx ->
(YcL bs key \/Yb4 s bs tx msg fence first key) ->Ya s(strlit "addr")key ->
YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya0 s child rec ->Yab s child ->Ybf s child msg ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Rows Reads PL Before After Output Array Floor Sponge Nibble Order
Ready Addr Fr Rlo Gap St Buf Links Body.
pose proof(YaN _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
destruct Ready as[Sep|Held].
- destruct Reads as(Cache & Idx & _).
pose proof(Ypw s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as RM.
assert(Mode:YdQ s bs tx key).
{ destruct Sep as[LowKey|H];[exact(Yog s bs pl rows n bo arr tx log builder msg fence first key(conj RM(conj Cache Idx))LowKey)|now left]. }
destruct(YfL s bs tx key Idx Mode)as(Kp & Kb).
exact(YavV input ctxt s0 k s t ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
D(Yn _ _ _ _ _ _ Sys Path)U P Body ltac:(lia)ltac:(lia)Before After key Kp Kb Addr Rows).
- destruct(YkJ s bs tx msg fence first key Held(proj1(proj2 Reads)))as(Tk & Bk).
exact(Yb85 input ctxt s0 k lower sys s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L key ret
D Map Sys Path U P Rows Before After ltac:(lia)Tk Bk Addr Body ltac:(lia)).
Qed.
End QdzJ.

Module Qcvf.
Import QZ.
Import Qan QaMV.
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
Import QbT QGw Qcud QaCN QaAq Qa6Y Qr2 Qtj QbJ1 Qpa QaAp QCE Qas QT QU Qiu Qqa Qp7 QaD QbY QQ Qab QJ Qac QaR QN Qaq QIP Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YdyA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo hp top L:
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 F=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
globals t=globals s |+ (strlit "heap_ptr",ValWord top) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Live s ->Live t.
Proof.
intros builder Live Before After H Al Span Gl D B W(prior & (rn & Facts) & Bound).
set(u:=set_globals(globals s)t).
assert(Lu:Live u).
{ assert(Keep:forall p a,Yo s p ->w2n bs<=w2n a ->w2n a+8<=w2n p ->memory u a=memory s a).
{ intros p a P Low High;rewrite(Yc7 s hp p H P)in High;exact(W a Low High). }
destruct(YbCI s u bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Before After(fun _ _=>eq_refl)(fun _ _=>eq_refl)D B(fun p a P Low High _=>Keep p a P Low High)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Post) & Floor).
- exists next;split;[exists count;exact Post|exact Floor].
}
assert(E:globals u=globals s)by reflexivity.
refine(Yv0 u t hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Lu _ _ Before After).
1:constructor;[exact H|unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Al|exact Span|
rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity|intros;reflexivity].
intros k I;destruct I as[<-|[<-|[<-|[]]]];rewrite Gl,E,FLOOKUP_UPDATE;reflexivity.
Qed.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Theorem Yi0P L(s t:state 64 F)ptr len key st pad frontier ret:
mapped s ->G s ->Live s ->Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n YF ->
evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(Yh guestFn_set_code)s YiA en /\
mapped en /\G en /\Live en /\Ybs en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L /\
Ya en(strlit "h")hp /\Ya en(strlit "code_len")len /\
Ya en(strlit "code")ptr /\Ya en(strlit "addr")key /\
(forall a,Yct hp 32 a ->YA hp 32 a) /\
Yanb s en bs tx msg fence first hp /\Yfe s en tx msg /\Yqj s en bs tx msg /\
YjD s en /\YDA s en bs tx msg fence first /\
evaluate(YiA,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros M Gs Ls Rows Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(Yb0d s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=Yaa hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(Ymq _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L0 U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(YbCM head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
M Gs PL Before ltac:(lia)Output Array Floor H Top Align ltac:(lia)_ _ _ _ D B _).
5:{ intros a[Lo|[E|(_ & _ & Sfront & _)]]EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
- apply W;[lia|now left]. }
all:try intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L0;apply Band;lia).
pose proof(Ydyx s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next
Before After H Align ltac:(lia)Gl D B Above Ls)as Le.
destruct(Ybsm s en bs pl rows n bo arr tx log builder msg fence first hp next
(Ypw s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))
(Ypw en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))
H Top Align Span Gl D B Above)as(P & C & R).
pose proof(YdyA s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next L Before After H Align ltac:(lia)Gl D B Above Rows)as EnRows.
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj EnRows(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj(Yayt s en bs tx msg fence first hp H Above)(conj Updates End)))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j & Jj & ->);unfold YA.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(Ynn hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+ intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact D|intros low(p & Ptr & Bound)].
exists next;split;[exact Top|rewrite(Yc7 s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
End Qcvf.

Module QdzK.
Import Qan QaMV.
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
Import QbT Qcvf Qr2 Qtj Qa4q QaG1 QCE Qas QY QT QU Qp7 QaD QbY QQ Qab QJ QaW Qac Qaa QN Qaq Qar QIP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Step:=YOF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=Yapb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(Yh guestFn_set_code).

Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Theorem Yk9j(s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->G s ->Live s ->Rows s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n YF ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->
mapped x ->Progress s x hash ->(forall a,Yct hash 32 a ->YA hash 32 a) ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Rows x ->Step x y /\Rows y) ->
(forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Progress s x hash ->Ya x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y /\Rows y) ->
Rows t.
Proof.
intros M Gs Ls InitialRows Code Len Addr Scratch Low Run Time Publish Account.
destruct(Yi0P head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor L s t ptr len key st pad frontier ret M Gs Ls InitialRows Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & EntryRows & Hash & Narg & Ptr & Key & Words & Own & C & R & High & Preserved & Updates & Back).
pose proof(YdWI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached YiA en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(Yn _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaN _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>Progress s x hp /\Rows x).
assert(Next:forall x y,I x ->Step x y /\Rows y ->I y).
{ intros x y(Px & X) (E & Y).
exact(conj(YdWG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)Y). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
- exact(YbPO head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- exact(YcK x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Before After E(proj2 Px)). }
assert(Pfin:I fin).
{ refine(YcBd en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial EntryRows)).
- intros x(((Gx & _) & _) & _);destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
+ exact(Yc9b head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+ refine(Yv0 x y p top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L(proj2 Px)Frame _ Before After).
intros name InK;apply Keys;destruct InK as[<-|[<-|[<-|[]]]];discriminate.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px(Publish x y v tab desc hp Site Mx(proj1 Px)Words T K V Slot Body Ty(proj2 Px))).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px(Account b x y v hp Which Site Mx(proj1 Px) (Inh key Key)Body Ty(proj2 Px))). }
destruct(Move fin t(YP _ _ _ _ Run M)Back Pfin)as((Eff & _) & Last);auto.
Qed.

End Rule.
End QdzK.

Module QdzL.
Import Qcs Qdj.
Import Qan QaMV.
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
Import QhC Qcuc Qr2 QbGR Qtj Qcue Qa9K Qa4q QdzJ QdzK Q9Y Qas QT QU Qan Qp7 Qap Qnl QaD QbY QQ Qa6 Qab Qai QJ QaW Qaa QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Yk9h L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
let Step:=YOF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=Yapb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->Rows s ->YAu s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
(YcL bs key \/Yb4 s bs tx msg fence first key) ->YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n YF ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v hash,reached main sys(Yh guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->YAu x child rec bs tx msg ->Ya x(strlit "addr")key ->
evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y /\Rows y) ->
Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Commit.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as M.
pose proof(YaN _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->YAu x child rec bs tx msg).
{ intros x h((_ & _ & Safe & _ & _ & Replay) & _);exact(Yayq s x child rec bs tx msg Fr Safe Replay Child). }
refine(Yk9j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)L s t ptr len key st pad frontier ret lower M Gs Ls Initial Code Len Addr Scratch Low Body(N.le_trans _ _ _ Time End)_ _).
- intros x y v tab desc hash Hit Mx((Gx & Lx & _) & Hash)Q T K V Slot Run _ Rx.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Site.
pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
destruct(Ydyz start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy & Regions & Records).
pose proof(Yi0w L start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Rx Hash Q Before After Slot T K V At Run)as Ry.
pose proof Ry as(next & (rn & State) & Bound).
assert(Ly:Live y)by(exists next;split;[exists rn,L;exact State|exact Bound]).
destruct(Ybvw start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run)as(Safe & Replay & Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(YKg x y Safe)(conj Regions(conj Records Replay))))).
- intros b x y v h Which Hit Mx Px Key Run Ty Rx.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty Rx)].
destruct Cx as(St & Buf & Links & Reads);destruct Px as((Gx & Lx & _ & Pass & _) & _).
assert(Ready:YcL bs key \/Yb4 x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(Yb2 s x bs tx msg fence first key Pass K)]. }
split.
+ exact(proj1(YdPJ input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run)).
+ exact(Ykwk L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Rx Reads PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble Order Ready Key Fr Rlo Gap St Buf Links Run).
Qed.
End QdzL.

Module QdzM.
Import Qcs Qdj.
Import Qan QaMV.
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
Import QaA QbKl Qc3d QhC Qr2 QbGR Qtj Qcug Qa9K Qa4q QdzL Q9Y Qas QY QT QU Qan Qp7 Qap Qnl QaD QbY QQ Qa6 Qai QJ Qaa Qac0 QN QG QaO QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yhvk {F} L(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=fun u:state 64 F=>Ybs u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in
mapped start ->G s ->Live s ->
(YcL bs key \/Yb4 s bs tx msg fence first key) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
reached QG.entry_call start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Live t.
Proof.
intros G Live Ms Gs
(prior & (rn & N & C & D & Tg & R & O & E & Cv) & Pf)Sep PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
assert(Rows:Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj C(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof R as(h0 & _ & fresh0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
destruct(YCD _ _ _ 1%nat(Build_record_table 16 20 24 32)Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields(Build_record_table 16 20 24 32)tab ltac:(cbn;auto 10)Slot)as Gap.
destruct(YeUY start s t 16 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia)
(fun h a=>account_query s bs tx msg fence first base tab h a key R Fields Sep Slot))
as((last & (c & PostLive) & Bound) & _).
exists last;split;[exists c;exact PostLive|exact Bound].
Qed.

Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Yk9g L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
let Step:=YOF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=Yapb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->Rows s ->YAu s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
(YcL bs key \/Yb4 s bs tx msg fence first key) ->YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n YF ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached main sys(Yh guestFn_destroy_storage)x ->
mapped x ->G x ->Live x ->Rows x ->YAu x child rec bs tx msg ->
evaluate(Yh guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y /\Rows y) ->
Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Destroy.
refine(Yk9h L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros en fin rv hash Site Me((Ge & Le & _ & ToEntry & _) & _)Ce Ke Run _ Entry.
assert(Keep:forall x,Step en x ->YAu x child rec bs tx msg).
{ intros x(_ & _ & Safe & _ & _ & Replay);exact(Yayq en x child rec bs tx msg Fr Safe Replay Ce). }
refine(Yh6O head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)L en fin key rv Me Ge Le Entry Ke Run _ _).
- intros x y v tab value Hit Mx Sx Rx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:YcL bs key \/Yb4 x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(Yb2 en x bs tx msg fence first key ToJournal
(Yb2 s en bs tx msg fence first key ToEntry K0)). }
pose proof(Yn _ _ _ _ _ _ Site Hit)as Here.
pose proof(Yn _ _ _ _ _ _ Sys Here)as At.
pose proof(Yhvk L start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Rx Ready PL Before After Output Array Floor Slot T K V At Eval)as Ry.
destruct(YcGy start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V At Eval)as(Gy & Ly & Regions & Records).
destruct(Ybvw start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto)Slot T K V(Yn _ _ _ _ _ _ Sys Here)Eval)as(Safe & Replay & Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(YKg x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Rx Eval;pose proof Sx as(Gx & Lx & _).
exact(Destroy x y v(Yn _ _ _ _ _ _ Site Hit)Mx Gx Lx Rx(Keep x Sx)Eval).
Qed.
End QdzM.

Module QcJH.
Import Qcs Qdj.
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
Import QdzI Qr2 Qtj QdzM Qcki QT Qcz Qan QaD QQ Qa6 Qai QJ Qaa QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgrN input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
~Yg5p head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Sys Path U P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
(x & y & rv & hp & len & key & L & At & Mx & Gx & Cx & Fr & Rlo & Gap & Ready & Code & Len & Addr & Scratch & Body & Rows & Lost).
pose proof Rows as(prior & (rn & State) & Bound).
assert(Lx:Live x)by(exists prior;split;[exists rn,L;exact State|exact Bound]).
apply Lost.
refine(Yk9g L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key Yc3 Yc2 YF rv
D Map Sys(Yn _ _ _ _ _ _ Path At)U P Time Gx Lx Rows Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body _).
intros a b v Site M Ga La Ra _ Run.
exact(Yh4e L input ctxt s0 k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Map M(Yn _ _ _ _ _ _ Sys Site)Ga La Ra PL Before After Output Array Floor Order Run).
Qed.
End QcJH.

Module QdzN.
Import Qcs Qdj.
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
Import Qpf QcH QJf QjB Qcux QcJG QcaQ Qae7 Qh0 Qr2 QvN Qtj Qada Qafz QeD Qpa QTz Qa9K Q9Y Q8L Qvg Qas QY QT Qah Qjq Qcz Qan QaE QaD QQ Qa6 Qab Qai QJ Qac Qaa QN QG Qmd QdZ.
Import QaS.
Import Qcki Qp7.
Import QcJH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YkOL input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
Ycx bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->
YtW s child rec ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
Yl en=Yl s ->
G s ->Live s ->returned_deposit s en mid child message ->
forall L,Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L ->
Ybs mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
Frame Gs Ls Ret L Source.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev & Rc0 & _);unfold YD in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Rc0;injection Rc0 as <-.
pose proof(YPm s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YAu s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold YD in E;rewrite A in E;injection E as <-;exact B.
- destruct J as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold YD in E;rewrite A in E;injection E as <-;exact Links. }
pose proof(Yayq s en child rec bs tx msg Fc(YKg s en(Ymc s en Frame))
(Yx8 s en bs tx msg Frame)Child)as Ce.
assert(Loce:Ycx bs tx msg fence first en child)by exact(YfS bs tx msg fence first s en child Frame Loc).
apply NNPP;intro Lost.
apply(YgrN input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec
D Map Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order).
exact(YfOn input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble Order Loce
ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret Frame
(ex_intro _ L(conj Source Lost))).
Qed.
End QdzN.

Module QcJI.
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
Import QbYB QbG7 Qbir QbeO Qa5K QbDu Qa4s QY Qyl Qah QU QTm Qce Qcz Qow QuS Qap QbV Qbw QaE QJ8 QQ Qqk QJ Qac QN QcE.
Import Qbis Qb9 QcJa.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Import QOF Qam0 QbPe QbG7 Qbir Qa5K QcuY QbDu Qcj6 Qa4s Q8i QadU QabO Q9E Qas QY Qyl QU QBk QTm Qm5 QZ Qap QaE Qm4 QQ Qcf QN Q8r Qai0 Qad QeX QTV Q1H QcO Qtj Qf7.
Import Qbis Qb9 Qa9Q QcHX QbGL Qcat QGw.
Import QcJE Qcve QbKy Qb4a QatP QaD.
Section Older.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Context(origin:S)(parked:word 64).
Local Abbreviation Good:=(fun t:S=>packet_live origin t parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).

Lemma YfJN(en s last:S)result parent prev child empty:
mapped s ->YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcz.finish_body en YdO s ->
YG parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,s)=(Some result,last) ->
(forall p x v o,Yl x=Yl s ->Ya x(strlit "child")child ->
((Yj s child 160<>panSem.Word(n2w 0) /\p=Yji) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yyw)) ->
reached Qcz.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good v) ->
Good last.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(YiG,s)=(r,t) /\
((r=None /\evaluate(YiF,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YiG YiF,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YiG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(YlY YiF ltac:(unfold YlJ;cbn[List.In];tauto)t last exn(proj1(YP _ _ _ _ Pref M))Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
destruct(YbES Qcz.finish_body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as Live.
pose proof(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin v t parked Frame Live)as Lt.
destruct Cases as[(-> & Release & rv & Return)|(_ & -> & _)];[|exact Lt].
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
exact(YgRU bs pl rows n bo arr tx log buf address msg fence first lo Before After origin parked
t last parent _(YP _ _ _ _ Run M)Fr Ev Release Lt).
Qed.

Theorem Yiji(head u v:S)child parent previous o
cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YkO u parent previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
Ycn u bs tx msg fence first[(parent,previous)] ->Ycp u parent previous ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(Yyw,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
Good u ->Good v.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok Current Prior.
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YoZ Yc0 YHC _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & Tail).
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yzi;cbn in Hit |- *;tauto. }
pose proof(YP _ _ _ _ Succ Mu)as Mc.
refine(Yiil origin c v parked parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After Mc Fr Low Gap Bc Ic Tail Ok _).
exact(Yheb origin u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked
Mu Fr Above Ch Iu Cu Pu Logs Fu After Current Prior Succ).
Qed.
End Older.
End QcJI.

Module Qckj.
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
Import QcH QjB Q2r Qh0 Qf3 QaUz Qada Q6g QTz Q8L Qvg Qas QY Qp7 QatP QoU QZ Qap Qf7 QaE QeX QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Lemma YenV {F}(s mid:state 64 F)parent prev:
YG parent ->Ycp s parent prev ->
(forall a,w2n prev+104<=w2n a ->memory mid a=memory s a) ->
forall b len,YcJ mid parent b len ->YcJ s parent b len.
Proof.
intros(Floor & Roof & _)
(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _)Keep b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n prev+104<=w2n p ->w2n p+i<=w2n parent+280 ->Yj mid p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Keep.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' & z & P & Data & Cap & Small & Heap & ->)].
- left;refine(YAS s mid parent tab b len Tab _ _ T).
+ apply(High parent 136);lia.
+ intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite High in P by lia;rewrite L in P;injection P as <-.
rewrite High in Data,Cap by lia;right;exists l,z;auto 8.
Qed.

Lemma Yirf {F}(start s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb parent:
let builder:=BuilderKeyBuffer buf in
let Rows:=fun y L=>Ybs y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
Layout s ->Packet s ->
(exists ws item,YaA s ws item /\Yb7 mid ws bs /\YjX pl bs msg item /\
YbB mid ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
(forall b len,YcJ mid parent b len ->YcJ s parent b len) ->
(forall L,Rows s L ->Rows mid L) ->
Layout mid /\Packet mid.
Proof.
intros builder Rows Layout Packet(ws & item & L & Work & PW & Placed & Loc & C & Gap & Old)
Live(w & q & Cache & P & _ & New)Back Step.
destruct(live_cache_unique s ws item w q(proj1 C)Cache)as(-> & ->).
split.
- exists ws,item,L;exact(conj Work(conj PW(conj P(conj Loc(conj New(conj Gap(Step L Old))))))).
- destruct(YJ1 s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)
as(R & RR & Away).
refine(Y1F mid parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo R(Step R RR)_).
intros r I b len c k A;exact(Away r I b len c k(Back b len A)).
Qed.

Lemma YfOm {F}(start before s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb
child rec parent prev message rest:
let builder:=BuilderKeyBuffer buf in
let Rows:=fun y L=>Ybs y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
(forall a,w2n rec<=w2n a ->Y8p child a ->memory mid a=memory s a) ->
Layout s ->Packet s ->
(exists ws item,YaA s ws item /\Yb7 mid ws bs /\YjX pl bs msg item /\
YbB mid ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
~(Layout mid /\Packet mid) ->
exists L,Rows s L /\~Rows mid L.
Proof.
intros builder Rows Layout Packet Parked Return High LayoutS Live Cache Lost.
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
apply NNPP;intro None;apply Lost.
refine(Yirf start s mid bs pl rows n bo arr tx log buf address msg fence first lo kb parent
LayoutS Live Cache(YenV s mid parent prev Fr Pk _)_).
- intros a H;apply High;[lia|apply YJ6;[exact Fc|right;lia]].
- intros L At;apply NNPP;intro Bad;exact(None(ex_intro _ L(conj At Bad))).
Qed.
End Qckj.

Module QdzO.
Import Qcs Qdj.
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
Import Qpf QaqT QbOT Qa4p Qr2 QaqU Qcul QcjR Qtj Qada Qafz QeD Q6g QGm QabQ Q8i QadU QTz QbM Qas QY QT Qcz Qan QZ QaE Qm4 QaD QQ QKc QOg Qa6 Qai QJ Qac QaS Qni QaR QN QdO QG Qbh QgS QdZ.
Import Qbir Qa4s Qcj5 QbYC QbeO QaDB Qad Qap QTm Qow Qae.
Import Qc2O.
Import Qbis Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QdzN Qb4a QcJI QbKy Qckj QatP QoU.
Theorem YjOP input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
Ycx bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->
YtW s child rec ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
YkO s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
G s ->Live s ->
let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in
Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow Gs Ls Frozen Current Prior.
destruct(YcZe input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & ChildPay & (sn & _ & Frame & _ & _ & _ & _ & Ret) & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
pose proof(YkOL input ctxt s0 k lower sys head before s sn mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Frame Gs Ls Ret)as Rows.
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(YJ6 child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(Ypw mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Y8L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H & EndP & _);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YSJ mid parent).
{ apply(Yapr s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YOp mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U : globals u=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s last z parked(eq_sym End)_).
refine(YfJN bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne & _)|(_ & ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yd0 x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YkO x parent prev).
{ apply(Yyu s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yae true::Yie) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X : globals x=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply YuC;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(YahC s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaG low(globals s) ->YaG low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ybdm s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX
(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & FM & _).
destruct(Yad8 x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own & Fl).
assert(Move:forall p,Frozen p s ->Frozen p x).
{ intros q LiveQ.
destruct(YJ1 s s q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LiveQ)as(L & Rq & Sep).
refine(YbrW bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s mid x q Dom Byte _ _
(YcnI s mid q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(Rows L Rq)Sep)).
- intros key InK;rewrite(f_equal(@globals _ _)X : globals x=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX. }
refine(Yiji bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked
head x y child parent prev o cell dir floor packet stop Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok _(Move parked Prior)).
destruct(Move parent Current)as(prior & St0 & Fl0 & Apart).
exists prior;split;[exact St0|split;[exact Fl0|]].
intros h0 q P0 Rq Reg b len d j Alloc.
refine(Apart h0 q P0 Rq Reg b len d j(YenV s x parent prev Fr Pk _ b len Alloc)).
intros a W;rewrite MemX;apply Hi;lia.
Qed.
End QdzO.

Module QdzP.
Import Qcs Qdj.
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
Import QaG2 QcIL QcIM QbO7 QcIO.
Import QGw Qa4p Qr2 QcIN Qtj Qada QeD Qpa QabQ Q8i QTz QdA QY QT Qcz Qan QZ QaE QaD QQ Qa6 Qai QJ QN QG QgS QdZ Qae.
Import Qc2P Qc2Q Qc2R QaKh QaXU Qbir Qa4s Qad.
Import Qbis Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QdzO QatP Qas.
Theorem YjO8 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
YbL start before ->YjD before s ->Yfe before s tx msg ->Yb1 before s bs tx msg fence first ->
Ycx bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
YkO s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
G s ->Live s ->
let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in
Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow Gs Ls Frozen Current Prior.
pose proof Return as((Ev & Cur & _) & _ & _ & Fr & _).
destruct Bank as(e & r & tail & root & stack & ((A & C & _) & Ex & _) & _).
unfold YD in A;rewrite Ev in A;injection A as <-.
rewrite Cur in C;injection C as <-.
destruct Protection as(High & Keys & _).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo & Hi & _);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:Ycx bs tx msg fence first s child).
{ refine(YaQM bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YjOP input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow Gs Ls Current Prior).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End QdzP.

Module QdzQ.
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
Import Qma QaA QbYx QalQ Qr2 Qazo Qpx Qbro Qax2 Qtj Q4v QbGT Qpa QTz QdA Qas QiR QoU Qoc Qcc QaE QaD Qpb QQ Qkv Qac QeX QN Qbh QnQ Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import Qh5 QaR Qb9.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yj5Y(start x en:S)child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
Yek bs tx msg fence first x ->
Yq9 x en child rec parent prev kind message rest ->
YjD x en ->Yb1 x en bs tx msg fence first ->
forall p pr,List.In(p,pr)((parent,prev)::rest) ->
YZ en bs tx msg fence first(YcJ en p).
Proof.
intros(Head & _)Ready Target Hentry Pass.
destruct(YmY bs tx msg fence first x x eq_refl Ready)as(_ & _ & Fields & _).
pose proof(proj1 Target)as Ch.
destruct Target as(_ & _ & _ & _ & Floor & Gap & Above & Fp & _).
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold YD in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(Ylb _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
intros p pr I.
destruct(YcAi p pr rec _ I)as(childrec & Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Ch Id)))))as((_ & _ & Logx) & _).
assert(Single:Ycn x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R);exists owns;split;[exact Rt|].
intros q h[Eq0|[]];injection Eq0 as <- <-;exact(R p pr(or_intror I)). }
pose proof(YaQ8 x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(Ylf _ _ _ _ _ N p pr I)as(AboveP & Fr).
assert(Hi:YoX x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yy)with scratchStart;lia. }
pose proof(YZX x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
exact(Yd4 en bs tx msg fence first _ _ Back(Pass _ Own)).
Qed.
End QdzQ.

Module QdzR.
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
Import Qci8 Qa4p Qap2 Qapt QbO7 Qada Qafz Q6g Qpa QabQ Q8i QadU QTz Qas QY QZ QaE QbQ Qm4 Qpb QQ QKc QOg Qcf Qac QaR QN Qbh QgS Qet.
Import Qbir Qa4s Qcj5 QbYC QbeO QaDB Qad Qap QTm Qow Qae.
Import QcJd.
Import Qbis Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcJF QcJI Qcve QbKy Qbnx QatP Qvg QaD QU Qjq Qqk Qae7 QJ Qcz.
Theorem YiIG(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked:
mapped s ->YkO s parent prev ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YcsI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
let Good:=fun v:S=>packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in
(forall en mid,reached Qcz.finish_body s Yco en ->Yl en=Yl s ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->
evaluate(Yco,en)=(None,mid) ->Ya en(strlit "msg")message -> ~returned_deposit s en mid child message ->Good mid) ->
Good z.
Proof.
intros M Bank(Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _ & Pk & _)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink)Flow
(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed)Fail.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(Failed Fail)as(ChildPay & Gm & Protection & Records & Flag & Pres & Replay & u & last & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj(proj1 Initial)(conj(proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
pose proof(Ybjz s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep & Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(YJ6 child a Fc(or_intror L)))).
assert(St:Ya0 mid child rec).
{ split;[unfold YD;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(YaJW s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in *.
destruct(YyU s en mid bs tx msg(Yx8 s en bs tx msg Frame)Replay
(YPm s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:Yez bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Ypw mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Y8L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold YD in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold YD in E;rewrite A in E;injection E as <-.
exact(Y6o s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Y6o s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YP _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H & EndP & _);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YSJ mid parent).
{ apply(Yapr s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YOp mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U : globals u=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }
intros Before After Good Prefix.
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s last z parked(eq_sym End)_).
refine(YfJN bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_ & ->)|(Ze & _)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yd0 x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yab x parent).
{ apply(Yio mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(Ye2 mid parent prev));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:YkO x parent prev).
{ apply(Yyu s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(Ya4a mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
refine(Ye0X s c y parked Yy8 parent prev o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Ok _).
refine(YfXh bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s mid x a c parked child parent prev Before After Jm(proj1 St)Mx Name Fr Low Gap Pm Ix Bx Zero View Roll Account _).
refine(YbrW bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s mid x parked
(f_equal(@memaddrs _ _)X) (f_equal(@be _ _)X)_ _(Prefix en mid Path Frame K Ch Pre Ms NoDep)).
- intros key InK;rewrite(f_equal(@globals _ _)X : globals x=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX.
Qed.
End QdzR.

Module QdzS.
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
Import QaFi QblE Qcvd Qab5 Qae7 Q2r Qr2 Qtj Qvg Qa5v Qas QY QT QU QOw Q7q QAU QTF Qjq Qcz Qap QaE Qoj QaD QQ QJ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Import QcJC QaHy QaA QatP QoU QaR Q45.
Context(origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96).
Let Own:=fun v:state 64 F=>YZ v bs tx msg fence first(YcJ origin parked).
Local Lemma journal_region:YR bs pl rows n bo arr tx log builder fence first log YH.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.

Theorem YhXB(s en z h last t:state 64 F)child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YG child ->YD s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yact,h)=(None,last) ->Yl t=Yl last ->
Good s ->Own s ->Good t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
destruct(Yamm s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(YbNC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Yb8p head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YP _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YKe _ _ _ _ Handler)as(u & Restore & Tail).
destruct(Yarn h u Mh Restore)as(e & w & E & W & T).
destruct(YaUs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
pose proof(YP _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YD u child)by(unfold YD;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylc _ YXw eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YaoG u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:YLC u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
refine(YdKE origin u t parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Change _).
refine(proj1(Yc0Y origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)
Mh ltac:(lia)Ord Low journal_region Before After E W T Pass _
(YdKE origin s h parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Fee Prior))).
intros b len A;exists(YcJ origin parked);split;[|exact A].
exact(proj1(YdQv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs)_ O).
Qed.

Theorem YiqU(s en mid:state 64 F)child message empty:
code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YG child ->YD en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s Yco en ->Ya en(strlit "kind")(n2w 2) ->
Ya en(strlit "child")child ->Ya en(strlit "msg")message ->
evaluate(Yco,en)=(None,mid) ->
Good en ->Own en ->returned_deposit s en mid child message \/Good mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YaNQ en mid child Me K Ch Fail Pre)as(e & w & E0 & W & T).
destruct(YaUs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_ & _ & _ & _ & Pass).
refine(proj1(Yc0Y origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)
Me ltac:(lia)Ord Low journal_region Before After E0 W T Pass _ La)).
intros b len I;exists(YcJ origin parked);auto. }
destruct(YaqP _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhXB en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End QdzS.

Module QdzT.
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
Import Qci8 Qa4p Qap2 Qapt QbO7 Qada Qafz Q6g Qpa QabQ Q8i QadU QTz Qas QY QZ QaE QbQ Qm4 Qpb QQ QKc QOg Qcf Qac QaR QN Qbh QgS Qet.
Import Qbir Qa4s Qcj5 QbYC QbeO QaDB Qad Qap QTm Qow Qae.
Import QcJd.
Import Qbis Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcJF QcJI Qcve QbKy Qbnx QatP Qvg QaD QU Qjq Qqk Qae7 QJ Qcz.
Import QdzQ QdzR QdzS Qr2 Qtj QaG2 QaKh Q4v Qax2.
Lemma YkTG(start before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked r0:
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->
Yek bs tx msg fence first before ->
YjD before s ->Yb1 before s bs tx msg fence first ->
mapped s ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
YkO s parent prev ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
evaluate(Qcz.finish_body,s)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
~YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YYQ s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
List.In(parked,r0)rest ->
packet_live s z parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96).
Proof.
intros(Sep & Bank & _)Ready Protection Pass M Gs Ls Fit Low Addr Room Parked Return Run Flow Fail Before After Tail I.
pose proof Return as(Chain & _ & _ & Fr & Lo & _ & _ & _ & _ & A & _).
destruct(YaVa start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(YiIG before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked M Room Parked Return Flow _ Fail Before After _).
- exact(YcYc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
- intros en mid Path Frame K Ch Pre Ms No.
pose proof(Yj5Y start before s child rec parent prev(n2w 2)message rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
Sep Ready Return Protection Pass parked r0(or_intror I))as Own.
destruct Parked as(_ & e & r & p & pr & tag & m & (_ & _ & (ew & Empty) & _) & _).
assert(Me:mapped en)by(change(mapped(Yl en));now rewrite Frame).
assert(Ae:YD en child)by(change(YD(Yl en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
destruct(YiqU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parked
s en mid child message ew(proj1 M)Me
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)
Fit Before After Low Addr Fr Ae Ee Path K Ch Ms Pre
(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en parked Frame(Tail parked r0(or_intror I)))
(Ya1 s en bs tx msg fence first Frame _ Own))as[Bad|Ok];[contradiction|exact Ok].
Qed.
End QdzT.

Module QdzU.
Import Qcs Qdj.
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
Import QGw QaKh QbpP QaW0 QbwU QcjS Qb3X Qr2 Qtj Q4v Qpa QT Qan Qa1 QaD QQ Qa6 Qab Qai QJ Qaa QN QG QdZ.
Import QbYu Qcu0 Qcu1 Qcu2 QaGf QbaZ Qdi Qbj Qa5 Qae Qad.
Import Qbis Qb9.
Import Qxg QTj Qc3c.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QdzF Qc3a QdzG Qbh Qcc Qax2 QoU QaN QcW QaE QZ.
Import QdzP QdzT Qa4p.
Theorem finish_tail input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock pre) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->
Yek bs tx msg fence first pre ->
w2n msg+176<=scratchStart ->
Yt4 start post ->
evaluate(YU,dec_clock pre)=(None,post) ->Yal Yap post=true ->
YbM(dec_clock pre)post j ->
forall e c older,YaK post e c older ->
YYQ post older bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(YbGM input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
refine(Yh3c start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
left.
destruct(YbY3 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(YaH _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(YfDV start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)
Gen(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)
Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Tail.
intros parked r I.
destruct(classic(kind=n2w 2))as[Is|Other].
{ subst kind.
destruct(classic(YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en z child rec parent prev message result))as[Normal|Fail].
2:{ exact(YkTG start pre en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked r Boundary Ready Protection Pass M Gen Le Fit Low Addr Room Entry Return Run Flow Fail
Before After Tail I). }
pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(Ygn pre mid en tx msg(Ygl pre mid tx msg X)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same)))as Calls.
refine(YjO8 input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
(proj1 Ready child(proj1(proj1 Return)))_ Entry Return Normal Room Pl Bo Flow Gen Le
(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Return as(Chain & Link & _).
apply NNPP;intro Bad;apply(YaGp pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
refine(YjGA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
start head pre en z child rec parent prev kind message rest result cell dir floor packet stop parked
Boundary Return Protection Before After M Gen _ Other Pl Bo Run Flow
(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Entry as(J & e & r1 & p & pr & tag & m & Stack & Link & Fields).
pose proof Return as(_ & _ & _ & _ & _ & _ & _ & _ & _ & A & R & EnLink).
pose proof Stack as(Ev & Cur & _);unfold YD in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite R in Cur;injection Cur as <-.
pose proof Link as(_ & _ & P16 & _);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as <-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))].
Qed.
End QdzU.

Module QdzV.
Import Qcs Qdj.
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
Import QGw QaKh QbpP QaW0 QbwU QcjS Qb3X Qr2 Qtj Q4v Qpa QT Qan Qa1 QaD QQ Qa6 Qab Qai QJ Qaa QN QG QdZ.
Import QbYu Qcu0 Qcu1 Qcu2 QaGf QbaZ Qdi Qbj Qa5 Qae Qad.
Import Qbis Qb9.
Import Qxg QTj Qc3c.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiLw input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock pre) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->
Yek bs tx msg fence first pre ->
w2n msg+176<=scratchStart ->
Yt4 start post ->
evaluate(YU,dec_clock pre)=(None,post) ->Yal Yap post=true ->
YbM(dec_clock pre)post j ->YuN start post bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(YbGM input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
refine(Yh26 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
destruct(YbY3 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(Ygn pre mid en tx msg(Ygl pre mid tx msg X)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same)))as Calls.
split;[exact Pass|].
pose proof(proj1(proj1(proj1(proj1 Entry))))as(h & _ & _ & _ & H & _ & Limit & _).
exists h.
refine(Ye5O input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H Limit).
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YaGp pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End QdzV.

Module Qcbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qku QdA Qgw Qia QcW Qcc QaE QbQ Qbp QbA QN Qbh Qjp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

 
Definition YbPa(s:S)parent(mark:word 64):Prop:=
scratchStart<=w2n(Y8(memory s)parent 24) /\
w2n(Y8(memory s)parent 32)<=w2n(Y8(memory s)parent 40) /\
w2n(Y8(memory s)parent 24)+w2n(Y8(memory s)parent 40)<=w2n mark.

Lemma YeD5(start s y:S)parent prev tail ev rec:
YbL start s ->YRD start y ->
YaK s parent prev tail ->YdV s y parent prev ->
YD y ev ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->
Yab y ev ->
(forall old top,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->
FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->
(ev=parent /\rec=prev /\w2n old<=w2n top) \/
(exists kind msg,kind<>n2w 0 /\Yiq y rec parent prev kind msg /\
let mark:=Y8(memory y)rec 56 in
w2n old<=w2n mark<=w2n top /\YbPa y parent mark)) ->
YbL start y.
Proof.
intros(c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _ & _ & _ & old & Old & Buff)
(p & b & others & root1 & stack1 & S1 & N1 & Sp1 & L1 & PB1)
(E & R & Chain)Obs A Cur Pl Route.
unfold YD in Ec,A;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(proj1 S1)as(Ep & Rp & _);unfold YD in Ep;rewrite A in Ep;injection Ep as <-;rewrite Cur in Rp;injection Rp as <-.
pose proof(Ylb _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
destruct(Ypi _ _ _ _ _ N)as(Links & _).
pose proof(Yo4 s y parent prev _ _ Chain Links Obs)as Sy.
exists ev,rec,others,root1,stack1.
refine(conj S1(conj N1(conj Sp1(conj L1(conj PB1(conj Pl _)))))).
destruct Pl as(top & Top & _);exists top;split;[exact Top|].
destruct(Route old top Old Top)as[(-> & -> & Mono)|(kind & msg & NZ & Link & (Lo & Hi) & Base & Len & Room)].
- pose proof(Ylb _ _ _ _ Sp1 _ Sy)as Same;rewrite Same.
exact(YdK9 s y root stack parent prev tail old top N Obs Mono Buff).
- pose proof(spill_child y ev rec parent prev kind msg _ NZ Link Sy)as Pushed.
pose proof(Ylb _ _ _ _ Sp1 _ Pushed)as Same;rewrite Same.
pose proof(YdK9 s y root stack parent prev tail old(Y8(memory y)rec 56)N Obs Lo Buff)as Prior.
cbn[parked_buffers];rewrite !Bool.andb_true_iff,!N.leb_le;repeat split;assumption.
Qed.
End Qcbu.

Module QdzW.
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
Import Qc0c Qci QjN QY Q44 Qn9 QU Qqs Qiu Qap Qsy Qc0b QaP QaM QJ Qac Qag Qa8 QN Qj3 Qlu.
Open Scope N_scope.

Definition Yd9o:=match Yce1 with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma YhVi:Yce1=DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]Yd9o.
Proof. reflexivity. Qed.

Theorem YiPT {F}(s t:state 64 F)ev empty keys:
prefix_target child_msg_mark keys(snd Yw8)=Some child_msg_site ->
(forall key,List.In key keys ->framed key YDS=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached Ybm s child_msg_site v /\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last /\YAr keys s v /\globals v=globals s /\
Yj v ev 216=panSem.Word(n2w 0) /\
(forall sp fp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya v(strlit "child_mem_mark")fp) /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(YfEz s t ev empty keys Keys C E Empty Run)as(u & z & At & Tail & Slots & Outer & G & Zero & Foot).
destruct(YgP _ _ _ _ Cut _ _ _ _ _ At Tail)as(v & last & Path & Here & Args & Bind).
destruct(YfW _ _ _ _ _ Path)as(w & Prefix & Data).
assert(Cu:code u=Yi)by(rewrite(YlG _ _ _ _ At);exact C).
pose proof(Yf6 _(@YaPm F)_ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z' & Back & Exit).
rewrite Tail in Back;injection Back as <-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|].
split;[unfold Yj;rewrite(f_equal fst Same:memory v=memory u);exact Zero|].
split;[|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
intros sp fp Sp Fp.
rewrite capture_child_scratch in Path.
destruct(YS3 _ _ _ _ _ _ _ _ Path eq_refl)as(arg & _ & Next).
destruct(YaCW child_msg_mark _ _ _(strlit "child_mark")One(strlit "scratch_mark") []Yce1 eq_refl Next)as(pc & ls & rt & val & mid & (vs & A & L & _) & B & Rest).
injection A as <-.
set(st:=set_var(strlit "call_data")arg u)in *.
assert(Fn:FLOOKUP(code st)(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))
by(unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hsp:FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp))
by(unfold st;cbn[set_var set_locals globals];now rewrite G).
pose proof(Yar1 _ _ _ _ _ _ _ _ _ Fn Hsp L B)as Go.
rewrite YhVi in Rest.
destruct(YaCW child_msg_mark _ _ _(strlit "child_mem_mark")One(strlit "frame_mem_mark") []Yd9o eq_refl Rest)
as(pc2 & ls2 & rt2 & val2 & mid2 & (vs2 & A2 & L2 & _) & B2 & Rest2).
injection A2 as <-.
set(st2:=set_var(strlit "child_mark")val(set_locals(locals st)mid))in *.
assert(Fn2:FLOOKUP(code st2)(strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))
by(unfold st2;cbn[set_var set_locals code];rewrite(proj1(proj2 Go));unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hs:FLOOKUP(globals st2)(strlit "frame_mem_ptr")=Some(ValWord fp))
by(unfold st2;cbn[set_var set_locals globals];rewrite(proj1 Go);unfold st;cbn[set_var set_locals globals];now rewrite G).
destruct(Yar1 _ _ _ _ _ _ _ _ _ Fn2 Hs L2 B2)as(_ & _ & ->).
assert(Test:spine_keeps(strlit "child_mem_mark")child_msg_mark Yd9o=true)by(vm_compute;reflexivity).
unfold Ya;rewrite(YaiX _ _ _ _ _ _ Rest2 Test);apply Ybt7.
Qed.
End QdzW.

Module Qbz0.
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
Import QdzW QRE QtN QkI Qqi QY Qkw QRm QU QZ Qsy QO9 QaM QcQ Qat Qri Qbq QoB QkT QJ Qac Qa8 QN Qj3 Qbl QeK QnL Qa7.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

Definition YeuE:=strlit "out_start"::strlit "caller"::strlit "to"::YbVU.
Theorem YiPS {F}(s t:state 64 F)ev empty:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached Ybm s Qsy.child_msg_site v /\
evaluate(Qsy.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last /\YAr YeuE s v /\globals v=globals s /\
Yj v ev 216=panSem.Word(n2w 0) /\
(forall sp fp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya v(strlit "child_mem_mark")fp) /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YiPT;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate ||reflexivity.
Qed.

Theorem Ydwm {F}(s t:state 64 F)ev rec tail empty:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->Yi9 ev rec tail ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached Ybm s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168 /\Yj site m 160=Yj s ev 176 /\
Yj site ev 216=panSem.Word(n2w 0) /\Ya site(strlit "child_mem_mark")fp /\
YAr[strlit "out_start";strlit "out_size"]s site /\
Yj site ev 32=Yj s ev 32 /\
Yl t=Yl last /\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a /\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(YlW s ->YiL site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YiPS s t ev empty C Ev Empty Run)as(v & last & Here & Bind & Outer & Slots & G & Zero & Mark & Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qsy.child_msg_site,Ybm in Bind,Here;rewrite YapU in Bind,Here.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & p & ls & rt & rv & endc & final & Args & Look & Body & Rest & BindingExit).
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlG _ _ _ _ Here);exact C).

destruct(Av)as(fp & sp & Fp & Sp & Order & Below).
destruct Geo as((Floor & Fit & Al) & Gap & _);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YIp(dec_clock v)vs p ls rt Fn)as(-> & gas & bank & Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(YaTX(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] & Valid & Low & High & A & B).
destruct(YOX(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] & _ & _ & Globals).
assert(Old:forall off,off=168 \/off=176 ->Yj v ev off=Yj s ev off).
{ intros off I;unfold Yj;apply Frame;intros i In Eq;apply Qa7.Ydg in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YUk(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)
Cv Sp Fp Order Typed Body)as(region & Above & End & Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbN _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite <-G;exact Sp|split;[rewrite <-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite <-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
assert(Far:forall i,i<=216 ->memory endc(ev+n2w i)%w=memory v(ev+n2w i)%w).
{ intros i I;change(memory endc(ev+n2w i)%w=memory(set_locals ls(dec_clock v))(ev+n2w i)%w).
apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[change(Yj endc ev 216=panSem.Word(n2w 0));unfold Yj;rewrite Far by lia;exact Zero|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply(Mark sp);now rewrite <-G|].
split.
{ intros key[<-|[<-|[]]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Slots;unfold YeuE,YbVU;cbn;auto 10. }
split.
{ change(Yj endc ev 32=Yj s ev 32);unfold Yj;rewrite Far by lia;apply Frame.
intros i I Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YcnU v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);
unfold Ya;rewrite Slots by(unfold YeuE;cbn;auto);assumption. }
intro Q;change(YiL endc m);eapply YbEu;[exact Cv|exact(YaxE s v Q(fun k I=>Slots k(or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qbz0.

Module Qbz1.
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
Import Qdr Qks Qwn Qgg QT QU Quv Qap Qak Qa0 QaM MessageFields Qri QxT Qaf QBe QJ Qac Qag QN QaX Ql4 Qav QcE.
Open Scope N_scope.

Lemma YiPU {F} root(start s t:state 64 F)m ret :
code s=Yi ->Ya s(strlit "cm")m ->reached root start launch_tail s ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists entry pushed value,reached root start(Yh guestFn_start_child)entry /\
evaluate(Yh guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\
Yl t=Yl pushed /\Yl entry=Yl s /\Ya entry(strlit "cm")m /\Ya entry(strlit "kind")(n2w 1) /\
YiE entry Yfw /\YAr[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s entry.
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in E.
destruct(Yp5 _ _ _ _ _ _ E)as(vs & p & ls & rt & rv & z & A & L & Body & Exit).
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;injection Exit as _ <-.
assert(Tick:clock s<>0).
{ destruct(Ydl _ _ _ _ _(YlT(discard "start_child" launch_args)eq_refl)E)as(mid & Call & _).
intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:QJ.entry_call s(strlit "start_child")launch_args p ls rt)by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(YaEr s vs p ls rt C L)as Keys.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdaA,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
injection A as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros key[<-|[<-|[<-|[<-|[]]]]];symmetry;assumption.
Qed.

Local Opaque evaluate.
Theorem YiPV {F} root(start s t:state 64 F)msg ret:
reached root start(Yh guestFn_start_child)s ->Ya s(strlit "cm")msg ->
Ya s(strlit "kind")(n2w 1) ->YiE s Yfw ->
evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start YfJ u /\evaluate(YfJ,u)=(Some(panSem.Return ret),last) /\
Yx u=Yx s /\Yx t=Yx last /\
Ya u(strlit "cm")msg /\Ya u(strlit "kind")(n2w 1) /\YiE u(strlit "csnap"::Yfw) /\YAr[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s u.
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & [= <-] & Body & ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in *.
assert(Mu:Ya u(strlit "cm")msg /\Ya u(strlit "kind")(n2w 1))
by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(YfX,u)=(None,u)).
{ rewrite evaluate_eqn;cbn[YfX Yh guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(Ydl YfX _ u last ret(fun a b x Bad=>Yih YfX eq_refl a b _ Bad)Body)
as(z & First & Guard);rewrite P in First;injection First as <-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(YaQC g q _ _ _ eq_refl Guard)as Pass end.
destruct(YK6 _ _ _ _ _ _ _ Guard)as(_ & Tail).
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
+ exists(n2w 0);unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(Scalars key In)as(w & Val);exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn[Yfw List.map List.In]in In;intuition discriminate|exact Val].
Qed.

Theorem Ydwn {F} root(start s t:state 64 F)m ret:
code start=Yi ->Ya s(strlit "cm")m ->reached root start Qri.launch_tail s ->
evaluate(Qri.launch_tail,s)=(Some(panSem.Return ret),t) ->
exists en opened frame ready endcall rv,reached root start(Yh guestFn_frame_open)en /\Ya en(strlit "msg")m /\Ya en(strlit "kind")(n2w 1) /\Yx en=Yx s /\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start Ymh ready /\Yl ready=Yl opened /\YiE ready(strlit "csnap"::Yfw) /\
evaluate(Ymh,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall /\YAr[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s ready.
Proof.
intros C0 Cm0 Site Exec;pose proof(YN _ _ C0 _ _ Site)as C;destruct(YiPU root start s t m ret C Cm0 Site Exec)as(st & pushed & rv & Reach & Child & End & EntryFrame & Mc & Kind & Keys & Slots).
destruct(YiPV root start st pushed m rv Reach Mc Kind Keys Child)as(caller & endcall & At & Run & Data & Exit & Cm & K & Scalars & Kept).
assert(Cc:code caller=Yi)by(exact(YN _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" Y1y)Ymh,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y1y)Ymh)caller)in At.
destruct(Yp5 _ _ _ _ _ _ Run)as(vs & p & ls & sh & value & opened & Args & Look & Call & Rest).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y1y p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y1y extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Cc,YavO in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in * end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in * end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(Yx caller=Yx s);exact(eq_trans Data(f_equal(@Yx _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|split;[exact(eq_trans(f_equal(@Yx _)End)Exit)|]]]]].
intros key I;change(FLOOKUP(locals caller)key=FLOOKUP(locals s)key);rewrite Kept,Slots by exact I;reflexivity.
Qed.

Local Opaque evaluate Yi.

 
End Qbz1.

Module Qbz2.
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
Import Qdr Qks Qwn Qgg QT QU Quv Qap Qak Qa0 QaM MessageFields Qri QxT Qaf QBe QJ Qac Qag QN QaX Ql4 Qav QcE.
Open Scope N_scope.

Import QvP QEy QCC QML QG Qgw Qia QY.

Lemma Ylv6 {F}(start site ready entry final t:state 64 F)child rec:
code start=Yi ->reached QG.entry_call start Qri.launch_tail site ->
clock t<=clock site ->YAr[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]site ready ->
(forall m,Ya ready(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) ->
(forall m,Ya ready(strlit "child_mem_mark")m ->Yj entry rec 56=panSem.Word m) ->
w2n rec+104<=w2n child ->YdV entry final child rec ->memory t=memory final ->
YaH5 start t rec.
Proof.
intros M R Time Slots Saved SavedFp Gap Watch End.
assert(Site:reached QG.entry_call start(discard "start_child" launch_args)site)
by(eapply reached_child;[exact R|apply seq_left_run]).
destruct(YeWj start _ _ M Site)as(mode & Checked & Seen).
change(admissible mode(strlit "start_child")launch_args=true)in Checked.
destruct(YeD1 _ _ Checked)as(-> & _).
destruct Seen as(old & sp & fp & _ & _ & _ & _ & W & V).
exists sp,fp;split.
- unfold Yj;rewrite End,Watch by(exact(Y2L child rec rec 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
apply Saved;unfold Ya;rewrite Slots by(now left);exact W.
- split.
+ unfold Yj;rewrite End,Watch by(exact(Y2L child rec rec 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
apply SavedFp;unfold Ya;rewrite Slots by(now right;left);exact V.
+ exists(discard "start_child" launch_args),site,launch_args.
exact(conj Site(conj(conj eq_refl eq_refl)(conj Time(conj W V)))).
Qed.
End Qbz2.

Module QcJJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QOF Qa0a QY QT QU QcW QZ QbF Qap Qf7 QaE QR8 QbK QQ Q9s QqM Q07 QJ QaS Qmh Qj4 QN QG Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YcVO(s:S)child rec :=
Ycp s child rec /\Yb5C s child rec /\
(forall a,YdW s child a ->
a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n rec+104<=w2n a /\w2n a<w2n child)).

Theorem YjpR input ctxt s0 k(op opened entry:S)parent kind msg child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_frame_open)op ->
mapped op ->Y7 op ->Ybd op ->YD op parent ->YpE op ->
Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->
mapped entry ->globals entry=globals opened ->(forall a,~YHY rec a ->memory entry a=memory opened a) ->
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) ->
YG child ->w2n rec+104<=w2n child ->YcVO entry child rec.
Proof.
intros D start Reach Mo Arena Empty Act Cur Kind Msg Open Men G Keep R Fr Gap.
pose proof(YFR op opened _ Mo Arena Open Logic.I)as After.
pose proof(YP _ _ _ _ Open Mo)as Mz.
pose proof(YsF _ _ _ _(strlit "evm_empty")Empty Open)as Em.
rewrite G in R.
destruct(YbIB input ctxt s0 k op opened kind msg(ValWord child)D Reach Kind Msg Open After Em)
as(c & r & [= <-] & Cr & _ & Full).
rewrite R in Cr;injection Cr as <-.
destruct(YbG9 input ctxt s0 k op opened kind msg(ValWord child)D Reach Kind Msg Open After Em)
as(c & r & [= <-] & Cr & Where).
rewrite R in Cr;injection Cr as <-.
destruct(Ydwp op opened parent kind msg(ValWord child)Mo Empty Act Cur Kind Msg Open)
as(c & r & l & [= <-] & Cr & Slot & Pl).
rewrite R in Cr;injection Cr as <-.
destruct Fr as(_ & Top & _).
specialize(Full ltac:(lia)).
change scratchEnd with 2965299200 in Top.
assert(Above:forall a,w2n rec+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i & I & ->);rewrite Yq in A by(pose proof(w2n_lt child);lia);lia. }
assert(Fields:forall i,i<=232 ->Yj entry child i=Yj opened child i).
{ intros i I;apply Above;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Same:forall a,YdW opened child a ->memory entry a=memory opened a).
{ intros a A;destruct(Where a A)as[->|[->|(Lo & _)]];[apply Fields;lia|apply Fields;lia|now apply Above]. }
split.
- apply(YmX opened entry child rec Full(Yzc opened entry Mz Men));[intros low L;unfold YaG;rewrite G;exact L|exact Same].
- split.
+ exists l;split;[|rewrite Fields by lia;exact Slot].
intros b cap B C;rewrite Fields in B,C by lia;exact(Pl b cap B C).
+ intros a A;exact(Where a(Y30 opened entry child rec a Full Same A)).
Qed.
End QcJJ.

Module QdzX.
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
Import QcJJ QatA Qbt7 Qax5 QakG QciE QaPf QY QT Qah QU Qce QcW QZ QbF Qap Qakj Qko QaE QbK QQ QqM Qab Qai QkG QdW QkT QJ Qac Qmh QN QG QxG Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YjRT input ctxt s0 k lower(op opened entry final:S)parent kind msg fp sp child cr out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_open)op ->
mapped op ->Y7 op ->YD op parent ->YpE op ->
Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->
FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->(forall a,~YHY cr a ->memory entry a=memory opened a) ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->w2n cr+104<=w2n child ->scratchStart<=w2n cr ->
Yj entry child 112=panSem.Word msg ->(YiL entry msg \/YxK entry child cr msg) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock final ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
YcVO entry child cr ->~YGE final.
Proof.
intros D start Mtop Reach Mo Arena Act Cur K M Fp Sp Open Gentry Keep Re Ev' Cur' Fr Gap Bottom Ptr Mode U P Time Body(Pkc & _ & Wc).
pose proof(path_mapped _ _ _ _ Mtop Re)as Men.
assert(Emp:Ybd entry)by exact(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D Re(or_introl eq_refl)).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Room:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply Yq;lia).
assert(ScrE:forall a,YdW entry child a ->scratchStart<=w2n a)
by(intros a A;destruct(Wc a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,YdW entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)
by(intros a A;destruct(Wc a A)as[E|[E|(_ & Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).

destruct Mode as[Quiet|Mode].
{ destruct Arena as(hp & f & sp0 & (_ & Fe & Se) & _ & _ & Low & Fit & Top & _).
rewrite Fp in Fe;injection Fe as <-;rewrite Sp in Se;injection Se as <-.
destruct(YagO op opened parent kind msg fp sp(ValWord child)Mo Act Cur K M Fp Sp Low Fit Top Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite <-Gentry,Cur' in Cur3;injection Cur3 as <-.
refine(YgJ8 input ctxt s0 k entry final child cr out(cr+n2w 103)%w msg
D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE Ptr Quiet Body _ _).
- apply(YtZ opened entry child _ Fr Fo).
intros cell Later;apply Keep;intros(off & Offs & ->).
rewrite !Yq in Later by lia;lia.
- rewrite Yq by lia;lia. }
assert(MoveC:forall en,reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
forall a,YdW entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->Yw2 en a).
{ intros en R Eq a Own.
apply(YYs input ctxt s0 k lower entry en cr child msg D U P Re
ltac:(rewrite Body;exact Time)Ev' Fr Ptr Bottom Mode R Eq).
destruct Own as[A|[->| ->]];[destruct(Wc a A)as[->|[->|H]]| |];try rewrite Off by lia;lia. }
pose proof(proj2(proj2 Mode))as Frc.
assert(Starter:YbQJ final child).
{ refine(YeuU input ctxt s0 k entry final child cr out(cr+n2w 103)%w D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body Frc _).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YcRh input ctxt s0 k entry final child cr out D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body)as(_ & Ocf & _).
assert(ActF:YD final child).
{ unfold YD;rewrite<-Ev';exact(Yao _ _(proj1 active_writer_table)(Yh guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body). }
exact(YdY3 final child ActF Starter(fun a A=>ScrE a(Ocf a A))).
Qed.
End QdzX.

Module QdzY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY Qah Qce Qap Qak QQs QaNn QaV Qbr Qo6 QhN QKo Q8t QdW QVj QkT Qaf QJ Qbv Qag Qd1 Qaa QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yhaw ev a:=Yaon ev a \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Theorem YivY input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)YjT mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YG ev ->
scratchStart<=w2n a ->Yhaw ev a ->
evaluate(YjT,mid)=(r,last) ->YaU r ->
memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:YdX YjT mid P YjT).
{ refine(YxF _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Yf6 _ Yanq p Q s t rr(YN _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YN _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+ destruct Enter as(vs & _ & L & _);rewrite Cs in L;apply(Same s t);[|exact H].
exact(Yanq _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+ apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(YgL,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args YgL ls rt)by(exists vs;auto).
split.
* pose proof(Yzm _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Yme(strlit "run_precompile")=true))as B.
rewrite(Yao _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
* transitivity(memory s a);[|exact(proj2 H)].
destruct Outside as[Out|[->| ->]].
-- exact(YarB input ctxt initial k p s args ls rt ev a rr t D
(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Out(YZQ a Floor)Body Good).
-- exact(Ya5f input ctxt initial k p s args ls rt ev 88 rr t D
(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record(or_introl eq_refl)Body Good).
-- exact(Ya5f input ctxt initial k p s args ls rt ev 136 rr t D
(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record(or_intror eq_refl)Body Good). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.

Theorem Ykna input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YG ev ->
scratchStart<=w2n a ->Yhaw ev a ->
Yj en ev 112=panSem.Word msg ->YiL en msg ->
evaluate(prologue,en)=(r,t) ->Yaf r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(YaJD en t ev msg r C Active Ptr Quiet Good Run)as[(_ & Same)|(mid & last & Prefix & Msg & Same & Dispatch & End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yaor en t ev msg r Active Ptr Run Good)as(Domain & _).
pose proof(YUX en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ya7(strlit "ev")112)(Seq Yug YjT):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Yug YjT)(YBV en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)YjT mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YivY input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow || contradiction.
Qed.
End QdzY.

Module Qc3e.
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
Import QDE QdzY QY QT Qah Qa2 QeO Qel QfF Qce QZ QbF Qap Qf7 QaE QR8 QbK QaV QQ QqM Qab QQN QaZ2 QdW Q07 Q06 QkT Qaf QJ Qac Qag QaS Qaa QN QG Qaer QmS QwQ QhH Qad.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)Ymd)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.

 

Lemma YknQ input ctxt s0 k p z rr ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->
YD p ev ->YG ev ->Ycp p ev rec ->
(forall a,YdW p ev a ->scratchStart<=w2n a) ->
(forall a,YdW p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
Yj p ev 112=panSem.Word msg ->YiL p msg ->
evaluate(prologue,p)=(rr,z) ->Yaf rr ->Ybwo p ev rec z.
Proof.
intros D start M Root Act Fr Pk Scr Out Ptr Quiet Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply(q_step p p z ev rec(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl))))Mp(YP _ _ _ _ Run Mp)).
- intros low Init.
refine(Yb7c p z(fun u=>YaG low(globals u))0 rr(proj1 Mp)Run Flow(N.le_0_l _)_ Init _).
+ intros u t E;rewrite(f_equal snd E:globals t=globals u);auto.
+ intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ L.
exact(YWn u t f args body ls rt r low(YN _ _(proj1 Mp)_ _ At)(Y1u f Wr)Enter L Ex Fl).
- intros a A.
refine(Ykna input ctxt s0 k p ev msg a rr z D Root Act Fr _ _ Ptr Quiet Run Flow).
+ destruct A as[O|[->| ->]];[exact(Scr a O)|rewrite Off by lia;lia|rewrite Off by lia;lia].
+ destruct A as[O|[->| ->]].
* destruct(Out a O)as[H|[H|H]];[right;now left|right;now right|left;now left].
* left;right;exists 8;split;[right;left;reflexivity|reflexivity].
* left;right;exists 232;split;[right;right;right;reflexivity|reflexivity].
Qed.
Theorem Ykoh input ctxt s0 k s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->
Ybd s ->YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ycp s ev rec ->
(forall a,YdW s ev a ->scratchStart<=w2n a) ->
(forall a,YdW s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
Yj s ev 112=panSem.Word msg ->YiL s msg ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
Ycp t ev rec /\(forall a,YdW t ev a ->YdW s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w /\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w /\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YRV _ _ _(proj1 Ms)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yx en=Yx s)by(unfold Yx;rewrite Mem,Glo;reflexivity).
destruct(YaDf s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen & Oen & _ & _ & _).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,Yen ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ B Men)).
assert(Em:Ybd st).
{ change(Ybd(Yl st));rewrite Hst;change(Yhq z(strlit "evm_empty")).
refine(YsF _ en z _ _ _ B);change(Ybd(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Ynl st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+ rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+ intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Hb & Kb).
destruct(YIT _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,Yen ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YP _ _ _ _ B Men)as Mz.
pose proof(YP _ _ _ _ Run Ms)as Mt.
destruct(YknQ input ctxt s0 k en z rr ev rec msg D M Ren ltac:(unfold YD;rewrite Glo;exact Ev)Fr Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
ltac:(change(Yj(Yl en)ev 112=panSem.Word msg);rewrite Entry;exact Ptr)ltac:(change(YiL(Yl en)msg);rewrite Entry;exact Quiet)B Flow)as(Pz & Oz & K8 & K232 & K88).
assert(Hpz:exists hp,Yo z hp)
by(destruct Pz as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp & H & _);exists hp;exact H).
destruct Hpz as(hp & Hpz).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->Yen ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia
|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,YdW z ev a ->memory t a=memory z a)
by(intros a A;exact(Kt a(YaMR z ev rec hp a(Yev z ev rec Pz)Fr Hpz Rlow A))).
split;[|split;[|split;[|split]]].
- apply(YmX z t ev rec Pz(Yzc z t Mz Mt));[|exact Keep].
intros low(h & H & L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(Y30 z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
Qed.
End Qc3e.

Module Qc3f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QjC QcJJ Qc3e Qax5 QakG QY QT Qax QZ QbF Qap Qakj Qf7 QaE Qj5 QQ Qdc QqM Qai QkT QJ QN QlF QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example child_start_cap_k:
excludes_site YB3 neutral(Yh guestFn_frame_start)=true /\
check_live false(Yh guestFn_frame_start)=true /\YpF(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YljD input ctxt s0 k lower s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->
Ybd s ->YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yj s ev 112=panSem.Word msg ->(YiL s msg \/YxK s ev rec msg) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YcVO s ev rec ->YcVO t ev rec.
Proof.
intros D start M Rs Empty E Cur Fr Gap Rlow Ptr Mode U Pairs Time Run(Pk & (l & Pl & Slot) & Where).
assert(Range:forall a,YdW s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->w2n rec<=w2n a).
{ pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
intros a A;destruct A as[O|[->| ->]].
- destruct(Where a O)as[->|[->|(Lo & _)]];[| |lia];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Scr:forall a,YdW s ev a ->scratchStart<=w2n a)
by(intros a A;exact(N.le_trans _ _ _ Rlow(Range a(or_introl A)))).
assert(Out:forall a,YdW s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a).
{ intros a A;destruct(Where a A)as[L|[L|(_ & L)]];auto. }
assert(Result:Ycp t ev rec /\(forall a,YdW t ev a ->YdW s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w /\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w /\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w).
{ destruct Mode as[Quiet|Paid].
- exact(Ykoh input ctxt s0 k s t ev rec ret msg D M Rs Empty E Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run).
- refine(YcRh input ctxt s0 k s t ev rec ret D M Rs Empty E Cur Fr Gap Rlow Pk Scr Out _ Run).
intros en R SF a A.
exact(YYs input ctxt s0 k lower s en rec ev msg D U Pairs Rs ltac:(rewrite Run;exact Time)
E Fr Ptr Rlow Paid R SF a(Range a A)). }
destruct Result as(Full & Sub & K8 & K232 & K88).
split;[exact Full|split;[|intros a A;exact(Where a(Sub a A))]].
exists l;split.
- intros base cap B C;apply Pl;unfold Yj in *;[rewrite <-K8;exact B|rewrite <-K232;exact C].
- unfold Yj in *;rewrite K88;exact Slot.
Qed.
End Qc3f.

Module QdzZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaIv QblG Qbw5 Qax5 QakG QY QT Qah Qcr QeO Qel QfF Qce Qj7 QZ QbF Qap QaE Qtu QbK QaV QQ QbZ Qo6 Qab Qai QhN QrU QdW Qaf QJ Qac Qaa QN QG Qbh QgS QlK Qaer QmS QwQ QhH.
Import QkT QagX QaVm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaRX QmS QLP Qn1 QmT Qdd QlF QjC Qax Qj5 QLN Qbr Qag Qcl Qdc QdW QaoB QlO QMG QbK Qpf Qcf QdX.
Local Example child_start_cap_k:
excludes_site YB3 neutral(Yh guestFn_frame_start)=true /\
check_live false(Yh guestFn_frame_start)=true /\YpF(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yljx input ctxt s0 k lower s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->
Ybd s ->YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yj s ev 112=panSem.Word msg ->(YiL s msg \/YxK s ev rec msg) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
Yge s ev ->YtW s ev rec ->
Ya0 t ev rec /\YtW t ev rec.
Proof.
intros D start MappedStart Rs Empty E Cur Fr Gap Rlow Ptr Mode U Pairs Time Run Placed Bank.
pose proof(path_mapped _ _ _ _ MappedStart Rs)as M.
assert(Both:YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
YctO s t ev).
{ destruct Mode as[Quiet|Paid].
- destruct(Yb7u input ctxt s0 k s t ev rec msg ret D Rs E Cur Fr Rlow Gap Ptr Quiet Run)
as(Act & Cont & _).
split;[exact Act|split;[exact Cont|]].
intros a O.
exact(proj2(YYN s t ev rec a ret M Empty E Cur Fr Gap
(proj1(Yaoa ev rec a Fr Gap O))
(YeVb input ctxt s0 k D s ev rec msg Rs E Cur Fr Rlow Gap Ptr Quiet a(or_introl O))Run)).
- destruct(Ybh9 input ctxt s0 k lower s t ev rec ret msg D MappedStart Rs Empty E Cur Fr Gap Rlow Ptr Paid U Pairs Time Run)
as(Act & Cont & _ & Keep).
split;[exact Act|split;[exact Cont|]].
intros a O.
destruct(Yaoa ev rec a Fr Gap O)as(Away & Low).
refine(Keep a ltac:(lia) (or_intror Low)_ Away).
destruct O as(i & I & ->);left;right;exists i;split;[cbn[List.In]in I;intuition congruence|reflexivity]. }
destruct Both as(Et & Ct & Fields).
pose proof Placed as(base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Floor & Order & _).
destruct Bank as(b & n & old & B & Cap & Old & Bound & Side);rewrite Top in Old;injection Old as <-.
destruct child_start_cap_k as(Ex & Live & CapSafe).
assert(Init:YdS(w2n rec)(globals s))by(exists fp,top;auto).
destruct(YXc _ s t _ _(proj1 M)Ex Live CapSafe Init Run Logic.I)as(f & sp & Fptr & Sp & Range).
pose proof Fptr as Fpost;change(FLOOKUP(globals t)YVV=Some(ValWord f))in Fptr;rewrite(Yaze(Yh guestFn_frame_start)s t _(proj1 M)eq_refl Run)in Fptr;unfold YVV in Fptr;rewrite Fp in Fptr;injection Fptr as <-.
assert(Next:Ya0 t ev rec).
{ split;[exact Et|split;[exact Ct|]].
split;[exact(YsF _ s t _ _ Empty Run)|].
apply(YaC0 s t ev Placed Fields);exists fp,sp;intuition lia. }
assert(NewBank:YtW t ev rec).
{ exists b,n,sp;assert(W:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i)by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia. }

exact(conj Next NewBank).
Qed.
End QdzZ.

Module Qa8C.
Import QdzX QatA QbwE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaIv QblG Qbw5 Qax5 QakG QY QT Qah Qcr QeO Qel QfF Qce Qj7 QZ QbF Qap QaE Qtu QbK QaV QQ QbZ Qo6 Qab Qai QhN QrU QdW Qaf QJ Qac Qaa QN QG Qbh QgS QlK Qaer QmS QwQ QhH.
Import QkT QagX QaVm.
Import QcJJ Qc3f Qa0a Qf7 Q07 QR8 QaS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaRX QmS QLP Qn1 QmT Qdd QlF QjC Qax Qj5 QLN Qbr Qag Qcl Qdc QdW QaoB QlO QMG QbK Qpf Qcf QdX.
Import HostMemory.
Import ListNotations.
Import QdzZ QoL Qj4 Qmh QcW QU Qa2 Qaw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Ya7X(s:S)child rec :=
Ya0 s child rec /\YtW s child rec /\
(forall t:S,mapped t ->Yx t=Yx s ->YcVO t child rec /\~YGE t).

Lemma YgH7(s:S)child rec:
mapped s ->Ya7X s child rec ->Ycp s child rec /\Yb5C s child rec.
Proof.
intros M(_ & _ & Next).
destruct(Next s M eq_refl)as((Pk & Place & _) & _);exact(conj Pk Place).
Qed.

Lemma Yb74(s t:S)child rec:
Yx t=Yx s ->Ya7X s child rec ->Ya7X t child rec.
Proof.
intros G(St & B & More).
split;[exact(YhF s t child rec G St)|split;[exact(Yal6 s t child rec G B)|]].
intros y Y E;exact(More y Y(eq_trans E G)).
Qed.

Theorem YeMC input ctxt s0 k lower(op opened entry final:S)parent kind msg fp sp len child rec ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_open)op ->mapped op ->Y7 op ->Ybd op ->YD op parent ->YpE op ->
Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->
FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj op msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->(forall a,~YHY rec a ->memory entry a=memory opened a) ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) ->
YG child ->Yj entry child 112=panSem.Word msg ->(YiL entry msg \/YxK entry child rec msg) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock final ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return ret),final) ->
Ya7X final child rec.
Proof.
intros D start M Reach Mo Arena Empty Act Cur Kind Msg Fp Sp Fit Where Room Len Good Open G Keep
Hit E R Fr Ptr Mode U P Time Run.
pose proof(YFR op opened _ Mo Arena Open Logic.I)as After.
destruct(YSh op opened parent kind msg fp sp len _ Mo Empty Act Cur Kind Msg Fp Sp Fit Where Room
Len Good Open After)as(c & r & [= <-] & _ & C & Low & Gap & Placed & _).
rewrite <-G,R in C;injection C as <-.
destruct(YeMD op opened parent kind msg fp sp len _ Mo Empty Act Cur Kind Msg Fp Sp Fit Where Room
Len Good Open)as(c & r & [= <-] & C & Bank).
rewrite <-G,R in C;injection C as <-.
assert(Fields:forall i,List.In i[8;16;232] ->Yj entry child i=Yj opened child i).
{ intros i I;apply Keep;intros(j & Small & Eq).
pose proof(proj2(Yaoa child rec _ Fr Gap(ex_intro _ i(conj I eq_refl))))as H.
rewrite Eq,Yq in H by(pose proof(w2n_lt child);lia);lia. }
pose proof(path_mapped _ _ _ _ M Hit)as Men.
pose proof(YjpR input ctxt s0 k op opened entry parent kind msg child rec
D Reach Mo Arena Empty Act Cur Kind Msg Open Men G Keep R Fr Gap)as Seed.
pose proof(YljD input ctxt s0 k lower entry final child rec ret msg D M Hit
(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))
E R Fr Gap Low Ptr Mode U P Time Run Seed)as(Pk & (l & Pl & Slot) & Loc).
enough(Both:Ya0 final child rec /\YtW final child rec).
{ split;[exact(proj1 Both)|split;[exact(proj2 Both)|]].
intros t Mt Eq.
split.
2:{ intro Loss.
exact(YjRT input ctxt s0 k lower op opened entry final parent kind msg fp sp child rec ret
D M Reach Mo Arena Act Cur Kind Msg Fp Sp Open G Keep Hit E R Fr Gap Low Ptr Mode U P Time Run Seed
(Ybh1 t final Eq Loss)). }
pose proof(f_equal fst Eq:memory t=memory final)as Mem.
split.
- apply(YmX final t child rec Pk(Yzc final t(YP _ _ _ _ Run Men)Mt)).
+ intros low Al;rewrite(f_equal snd Eq:globals t=globals final);exact Al.
+ intros a _;now rewrite Mem.
- split.
+ exists l;split;[|unfold Yj;rewrite Mem;exact Slot].
intros b cap B C;unfold Yj in B,C;rewrite Mem in B,C;exact(Pl b cap B C).
+ intros a A;exact(Loc a(Y30 final t child rec a Pk ltac:(intros;now rewrite Mem)A)). }
refine(Yljx input ctxt s0 k lower entry final child rec ret msg D M Hit
(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))
E R Fr Gap Low Ptr Mode U P Time Run _ _).
- destruct Placed as(b & h & n & f & top & W).
exists b,h,n,f,top;rewrite !Fields by(cbn;tauto);now rewrite G.
- destruct Bank as(b & n & top & W).
exists b,n,top;rewrite !Fields by(cbn;tauto);now rewrite G.
Qed.
End Qa8C.

Module Qcvg.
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
Import QaVm Qbz0 Qbz1 QVc QayA Qax5 QakG QY QT Qkw Qa2 QU Qgw Qia Qb8 QZ QbF Qap Qko Qbg QaE QR8 QsY QQ QbZ QiP QgB QyW QoL Qab Qai Qbq QoB QkT QJ Qac Qag QbA QB6 Qj4 Qaa QN QG QxG Qj3 Qad QPe Qaw.
Import Qbz2 QCC.
Import Qa8C Qaj QcK QiX QcW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YdN6 input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->(YlW s \/Yzd s) ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->
YaH5(set_clock k s0)t r /\
(forall c,YD t c ->Ya7X t c r) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory t)r 56)).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha & fa & sa & (_ & Fpa & Spa) & _ & _ & Floor0 & Fit & _).
pose proof Stack as((Ev & Old & Emp0 & _) & (base & cap & top & _ & _ & T & B & _) & _).
destruct Emp0 as(empty & Empty).
assert(Emp0:Ybd s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Yi9 ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(Ydwm s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Spa in S0;injection S0 as <-.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Spa;injection Spa as <-.
destruct(Ydwn Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(unfold Ybd;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:YpE en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(YP _ _ _ _ Open Me)as Mo.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YgU4 Ybm s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & SavedFp & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y09 en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(YTy en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YD entry child)by(unfold YD;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }

assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i & I & ->);rewrite Yq in H by lia;lia. }
pose proof(Ya6M en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Observed:(YiL entry msg \/YxK entry child cr msg) /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\YdV entry final child cr).
{ destruct Rows as[Quiet|Rows].
- assert(Q:YiL entry msg).
{ exact(YalH site entry msg(w2n msg)Room(N.le_refl _)(Yzc site entry Msite Men)HighCell(Qt Quiet)). }
destruct(Yb7u input ctxt s0 k entry final child cr msg out D
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(_ & CurF & Watch & _).
exact(conj(or_introl Q)(conj CurF Watch)).
- assert(Q:YxK entry child cr msg).
{
- split.
+ apply NNPP;intro Miss.
refine(Ybhn s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbD _ _(Ybw _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(YagO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3)Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5)Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(YtZ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YajI en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open)
as(ch & cr0 & base0 & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya4 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(YaJL input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(_ & CurF & Watch & _).
exact(conj(or_intror Q)(conj CurF Watch)). }
destruct Observed as(Mode & CurF & Watch).
assert(SavedCell:Yj entry cr 56=panSem.Word fp).
{ apply SavedFp;unfold Ya;rewrite Slots by(cbn;auto);exact Mark. }
intros r Rr;rewrite(f_equal snd Final:globals t=globals final),CurF in Rr;injection Rr as <-.
split.
{ refine(Ylv6(set_clock k s0)site ready entry final t child cr
(evaluate_decls_functions _ guestAst s0 D) (Yn _ _ _ _ _ _ Root R)
_ Slots Saved SavedFp Gap Watch(f_equal fst Final)).
pose proof(Ya4 _ _ _ _ _ _ _ _ R Run Launch).
pose proof(evaluate_clock _ _ _ _ Launch);lia. }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Ya4 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
assert(Same:forall a,~Qmh.YHY cr a ->memory entry a=memory opened a).
{ intros a A;rewrite Keep by exact A;now rewrite(f_equal memory AF:memory ready=memory opened). }
pose proof(YeMC input ctxt s0 k lower en opened entry final ev(n2w 1)msg fp msg _ child cr out
D Init(Yn _ _ _ _ _ _ Root LocalOpen)Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Gentry Same
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Ptr Mode U Pairs ltac:(lia)Body)as St.
pose proof(Yb74 final t child cr Final St)as Ready.
intros c A;pose proof(proj1(proj1 Ready))as ActiveEnd;unfold YD in A,ActiveEnd;rewrite ActiveEnd in A;now injection A as <-. }
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(theWord(Yj t cr 56)))).
unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y2L child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
unfold Yj in SavedCell;rewrite SavedCell;exact Fp.
Qed.
End Qcvg.

Module Qc3g.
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
Import Qcbu Qb38 Qcvg QbrL QayA Qb8 QZ Qap QbQ QQ Qai QoB QJ QbA QN QG Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiVz input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->(YlW s \/Yzd s) ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Yab s ev ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory t)r 56)) /\
YbPa t ev(Y8(memory t)r 56).
Proof.
intros D Root Ms Ga Fr Gap Stack Mode U Pairs Time Run(fp & Ptr & Base & Len & Fit)r Cur.
pose proof(proj2(proj2(YdN6 input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Mode U Pairs Time Run r Cur)))as Mark.
split;[exact Mark|];rewrite Mark in Ptr;injection Ptr as <-.
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a).
{ destruct Mode as[Quiet|Rows].
- exact(Yb7y input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap Stack Quiet Run).
- exact(Yb5Q input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U Pairs Time Run). }
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=216 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(Fields:forall i,i<=40 ->Y8(memory t)ev i=Y8(memory s)ev i).
{ intros i Bound;unfold Y8;f_equal;apply Keep;[rewrite Off by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia. }
unfold YbPa;rewrite !Fields by lia;auto.
Qed.
End Qc3g.

Module Qdz0.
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
Import Qiq QjC QFO Qax QaK Q37 QqC Qcu QaN Qaf Qao QJ QN Qj3 Qaw.
Open Scope N_scope.

Import Parameters.
Local Opaque Yi guestAst evaluate.

Definition Yckt(p:prog 64):bool:=match p with
|Dec k _ _ _=>bool_decide(k=strlit "empty")
|DecCall k _ _ _ _=>bool_decide(k=strlit "child_mark")
|_=>false end.
Example cursor_excluded:forallb(YaE Yckt YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Section Reach.
Context {F:Type}(start:state 64 F)(lower floor:N).
Let root:=Yz.
Hypothesis Code:code start=Yi.
Hypothesis Arenas:forall p s args,reached root start p s ->YJ p(strlit "frame_mem_alloc")args ->
lower<=clock s ->Y7 s.
Let AtFloor(s:state 64 F):=Y7L floor(globals s).
Let Valid p(s:state 64 F):=YpF p /\(lower<=clock s ->AtFloor s).
Let Closed p:=excludes_site Yckt YlE p=true.
Lemma Ydql p s q u:reached root start p s ->YpF p ->child_run p s q u ->
YVZ(Y7L floor)lower q u.
Proof.
intros Site Pure Edge;destruct(YaiG p s q u Edge(YN _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(YfZ1 root start Code fp_dispatch_root floor lower Arenas(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(YfZ3 root start Code fp_dispatch_root floor lower Arenas p s q u Site Writer).
Qed.
Lemma YikN p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->AtFloor u).
Proof.
intros Site(Safe & Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YA8 _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(Ydql _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(Ydql _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(Ydql _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(Ydql _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YikW:AtFloor start ->YpF root ->
forall p s,reached root start p s ->Yckt p=true ->lower<=clock s ->AtFloor s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+ destruct(YaiG _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(YikN _ _ _ _ Path(conj Safe Range)H)].
* right;destruct Writer as(f & args & ls & sh & W & _ & Enter & _).
exact(Yeh Yckt YlE cursor_excluded _ _ _ _ _ _ C Enter(YbnA f W)).
+ right;exact(YDk Yckt YlE cursor_excluded _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaT Yckt YlE cursor_excluded p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Reach.

Theorem Yjpt {F}(s t:state 64 F)lower p old fresh:
code s=Yi ->
(forall q u args,reached Yz s q u ->YJ q(strlit "frame_mem_alloc")args ->
lower<=clock u ->Y7 u) ->
reached Yz s p t ->(p=Ybm \/p=nonce_tail false) ->lower<=clock t ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fresh) ->w2n old<=w2n fresh.
Proof.
intros M A R Case Time H T.
destruct(YikW s lower(w2n old)M A(ex_intro _ old(conj H(N.le_refl _)))dispatch_directly_safe
p t R ltac:(destruct Case as[->| ->];reflexivity)Time)as(fp & Ptr & Bound).
rewrite T in Ptr;injection Ptr as <-;exact Bound.
Qed.

 
End Qdz0.

Module Qcbv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjC Qcbu Qdz0 QFO Qax QaK Q37 Qbp Qaf Qao QBe QJ QbA Qaa QN Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

 
Definition YbVx(d y:S)parent rec lower:Prop:=
exists p a q z t v,
(p=Ybm \/p=nonce_tail false) /\reached Yz d p a /\lower<=clock a /\
(q=Ybm \/q=YfJ) /\reached Yz d q z /\
evaluate(q,z)=(Some(panSem.Return v),t) /\lower<=clock t /\globals y=globals t /\
let mark:=Y8(memory y)rec 56 in
FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord mark) /\
FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord mark) /\YbPa y parent mark.

Lemma Yfz8(d y:S)parent rec lower old top:
code d=Yi ->
(forall q u args,reached Yz d q u ->YJ q(strlit "frame_mem_alloc")args ->
lower<=clock u ->Y7 u) ->
YbVx d y parent rec lower ->
FLOOKUP(globals d)(strlit "frame_mem_ptr")=Some(ValWord old) ->
FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->
let mark:=Y8(memory y)rec 56 in w2n old<=w2n mark<=w2n top /\YbPa y parent mark.
Proof.
intros M A(p & a & q & z & t & v & P & At & Time & Q & Site & Run & Late & Exit & Old & Mark & Saved)Ptr End.
split;[split|exact Saved].
- exact(Yjpt d a lower p old _ M A At P Time Ptr Old).
- rewrite Exit in End.
assert(Ex:excludes_site Ycnk YcQV q=true)by(destruct Q as[->| ->];vm_compute;reflexivity).
assert(Safe:YpF q)by(destruct Q as[->| ->];intros k In;vm_compute;reflexivity).
destruct(YfZZ q z(YN _ _ M _ _ Site)Ex Safe(w2n(Y8(memory y)rec 56))lower
(fun node u args Sub=>A node u args(Yn _ _ _ _ _ _ Site Sub))
_ t Run Logic.I Late(ex_intro _ _(conj Mark(N.le_refl _))))as(fp & Fp & Le).
rewrite End in Fp;injection Fp as <-;exact Le.
Qed.
End Qcbv.

Module Qckk.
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
Import Qku Qc3g Qcbu Qcbv QasW QayA QdA Qb8 QaK Qap Qcc QaE QbQ QQ QbS Qai QoB Qao QJ Qag QN QG Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yev8 input ctxt s0 k lower(d s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
reached Yz d Ybm s ->mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->(YlW s \/Yzd s) ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Yab s ev ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->
YbVx d t ev r lower.
Proof.
intros D Root Site M Ga Fr Gap Stack Mode U Pairs Time Run Pl r Cur.
destruct(YiVz input ctxt s0 k lower s t ev rec D Root M Ga Fr Gap Stack Mode U Pairs Time Run Pl r Cur)as(Mark & Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
exists Ybm,s,Ybm,s,t,(ValWord(n2w 1)).
refine(conj(or_introl eq_refl)(conj Site(conj(N.le_trans _ _ _ Time Le)(conj(or_introl eq_refl)(conj Site
(conj Run(conj Time(conj eq_refl(conj Mark(conj Mark Saved)))))))))).
Qed.

Lemma Yegf(d t u:S)parent rec lower:
Yx u=Yx t ->YbVx d t parent rec lower ->YbVx d u parent rec lower.
Proof.
intros Eq(p & a & q & z & last & v & P & At & Time & Q & Site & Run & Late & Exit & Rest).
exists p,a,q,z,last,v;refine(conj P(conj At(conj Time(conj Q(conj Site(conj Run(conj Late _))))))).
split;[rewrite(f_equal snd Eq:globals u=globals t);exact Exit|].
unfold YbPa;rewrite(f_equal fst Eq:memory u=memory t);exact Rest.
Qed.

Lemma YhVp(start s d y:S)parent prev tail lower:
code d=Yi ->globals d=globals s ->
(forall q u args,reached Yz d q u ->YJ q(strlit "frame_mem_alloc")args ->
lower<=clock u ->Y7 u) ->
YbL start s ->YRD start y ->
YaK s parent prev tail ->YlF s y parent prev ->
(forall ev,YD y ev ->Yab y ev) ->
(forall old top,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->
FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->w2n old<=w2n top) ->
(~YD y parent ->forall rec,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->
YbVx d y parent rec lower) ->
YbL start y.
Proof.
intros M Eq Ar Bank Live Chain(Obs & Len & Case)Pl Mono Capture.
destruct Case as[(E & C & _) | (child & rec & kind & msg & E & C & Fr & Gap & High & NZ & Link & _)].
- refine(YeD5 start s y parent prev tail parent prev Bank Live Chain Obs E C(Pl _ E)_).
intros old top A B;left;exact(conj eq_refl(conj eq_refl(Mono old top A B))).
- refine(YeD5 start s y parent prev tail child rec Bank Live Chain Obs E C(Pl _ E)_).
intros old top A B;right;exists kind,msg;split;[exact NZ|split;[exact Link|]].
assert(Diff:~YD y parent).
{ destruct Bank as(e & r & frames & root & stack & ((A0 & R0 & _) & _) & Nest & _).
destruct Chain as(A1 & R1 & _).
unfold YD in A0;rewrite A1 in A0;injection A0 as <-;rewrite R1 in R0;injection R0 as <-.
destruct(YaJ _ _ _ Nest)as((_ & Sep & _) & _).
intro Same;unfold YD in E,Same;rewrite E in Same;injection Same as ->;lia. }
exact(Yfz8 d y parent rec lower old top M Ar(Capture Diff rec C)ltac:(now rewrite Eq)B).
Qed.
End Qckk.

Module Qbup.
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
Import Qku Qckk Qcbv QavU QasW QdA QT QU QeO QaK Q37 Qap Qcc QaE Qgx QbQ QQ Qbp QaH Qao QJ Qac Q7B QiU QN QEZ Qay QhH Qaw.
Import QCC QaW QY QbZ.
Import Qa8C.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YgO0(start d y:S)rec :=
forall t,memory t=memory y ->clock t<=clock(snd(evaluate(Yz,d))) ->
YaH5 start t rec.

Lemma Yc4E(start d y mid:S)rec p h r:
reached Yz d p h ->evaluate(p,h)=(r,mid) ->
memory y=memory mid ->YaH5 start mid rec ->YgO0 start d y rec.
Proof.
intros Visit Run Mem Pair t E Time.
pose proof(YaN _ _ _ _ Visit)as H;rewrite Run in H;cbn[snd]in H.
apply(Ygql start mid t rec Pair ltac:(lia));unfold Yj;now rewrite E,Mem.
Qed.

Definition YauP(start d y:S)ev lower:Prop:=
~YD y ev ->forall rec,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->
YbVx d y ev rec lower /\YgO0 start d y rec /\
(forall c,YD y c ->Ya7X y c rec).

Theorem YhVk op(start a out:S)ev rec lower:
List.In op[240;241;242;244;245;250] ->

eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return r),y) ->
YlF a y ev rec /\YauP start a y ev lower) ->
(forall h y exn,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
YqH a y ev rec) ->
evaluate(Yz,a)=(None,out) ->YlF a out ev rec /\YauP start a out ev lower.
Proof.
intros Kind Fetch M Fe Gap Success Failed Call.
pose proof(reached_root Yz a)as Site.
split.
- exact(YbBM op Yz a a out ev rec Kind Site Fetch M Fe Gap
(fun h y r V E R=>proj1(Success h y r V E R))Failed Call).
- set(en:=YaY a(n2w op)).
pose proof(Yis Yz a a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:Y9D op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YaIM op Valid))as Fn.
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
+ destruct(YyM Yz a en z op _ _ rv(Y68 op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(YauP start a(Yl z)ev lower).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
+ destruct(YyL Yz a en z op _ _ exn(Y68 op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Bad:YqH a z ev rec).
{ change(YqH a(Yl z)ev rec);rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Bad as(Ez & Cz & Bz & Obs & Len & Pay).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Ynl entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
intros No;exfalso;apply No;change(YD(Yl out)ev);rewrite End.
change(YD u ev);unfold YD;rewrite Keys by(now left);exact Ez.
Qed.

Definition Yeb1(start s y:S):=
(forall e,YD s e ->~YD y e ->
forall r,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord r) ->YaH5 start y r /\
(forall c,YD y c ->Ya7X y c r)) /\
(YRD start y ->(forall e,YD y e ->Yab y e) ->
YbL start y).

Theorem YhGN op(start s a out y:S)ev rec tail lower:
YbL start s ->clock y<=clock out ->
YaK s ev rec tail ->Yl a=Yl s ->Yl y=Yl out ->
(forall p u args,reached Yz a p u ->YJ p(strlit "frame_mem_alloc")args ->
lower<=clock u ->Y7 u) ->
lower<=clock out ->
List.In op[240;241;242;244;245;250] ->

eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return r),y) ->
YlF a y ev rec /\YauP start a y ev lower) ->
(forall h y exn,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
YqH a y ev rec) ->
evaluate(Yz,a)=(None,out) ->Yeb1 start s y.
Proof.
intros Bank Bound Chain E End Ar Time Kind Fetch M Fe Gap Success Failed Call.
destruct(YhVk op start a out ev rec lower Kind Fetch M Fe Gap Success Failed Call)as(Result & Switch).
assert(Sw:YauP start a y ev lower).
{ change(YauP start a(Yl y)ev lower);rewrite End;exact Switch. }
split.
{ intros e A;pose proof(proj1 Chain)as B;unfold YD in A,B;rewrite B in A;injection A as <-.
intros No r Cur;destruct(Sw No r Cur)as(_ & Origin & Ready);split;[|exact Ready];apply(Origin y eq_refl);rewrite Call;exact Bound. }
intros Live Pl.
refine(YhVp start s a y ev rec tail lower(proj1 M) (f_equal globals E)Ar Bank Live Chain _ Pl _ _).
- change(YlF(Yl s)(Yl y)ev rec);rewrite <-E,End;exact Result.
- intros old top Ptr Top.
rewrite <-(f_equal globals E:globals a=globals s)in Ptr.
rewrite(f_equal globals End:globals y=globals out)in Top.
destruct(Ybd4 a out(w2n old)lower None(proj1 M)Ar Call Logic.I Time
(ex_intro _ old(conj Ptr(N.le_refl _))))as(fp & F & FloorEnd).
rewrite Top in F;injection F as <-;exact FloorEnd.
- intros No r Cur;exact(proj1(Sw No r Cur)).
Qed.
End Qbup.

Module Qdz1.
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

Import Qku Qcbj Qr2 Q1H QhR Qpx Qtj Q4v Qa8r Qvg QdA Qas QT Qau QeJ Qan QaK Qa1 Qbj Q37 Qca Qcc QaE Qgx QbQ Qc6 QaD Qpb QbE Qa5 QQ QaQ Qa6 QbS Qcy Qab Qai Qao QJ QaW Qac Qaa QN QG Qaz Qaw.
Import Qbup QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem YhGK lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yah bs tx ->
QbE.driver_prefix head x ->Yal Yap x=true ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
G x ->Yek bs tx msg fence first x ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
Y7 x ->Yln x ->evaluate(YU,dec_clock x)=(None,y) ->
YSr(dec_clock x)y ->
(forall en(b:word 8)h z r ev rec tail,
(exists pc,en=Ybj(Ya2(dec_clock x))pc) ->
reached YU(dec_clock x)Yz en ->Yl en=Yl x ->
List.In(w2n b)[240;241;242;244;245;250] ->
YaK x ev rec tail ->Yab x ev ->
reached Yz en(Yh(Yaz(w2n b)))h ->
Yl h=Yl en ->evaluate(Yh(Yaz(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) ->YauP start en z ev lower) ->
Yeb1 start x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena
(base & credit & (_ & e & q & A & _ & Al & _) & _)Run
(pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End)Rule.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
pose proof Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buffer & _).
pose proof(proj1 Live)as(E & R & _).
unfold YD in E,A;rewrite E in A;injection A as <-.
assert(C:YaK x ev rec tail)by exact(conj E(conj R Spill)).
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l & X) & _).
pose proof(Yhz x en root stack ev rec tail l Nest eq_refl eq_refl X)as Xe.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof Arena as(hp & fp & sp & (Hp & _) & _).
assert(Bytes:List.In(w2n b)[240;241;242;244;245;250])by(cbn[List.In];intuition congruence).
assert(Mx:mapped en)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys
(Yn _ _ _ _ _ _ Path(Ycf head x Pr)))).
destruct(YeF x On)as(w & Guard & Pos & Tick).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Pr))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
pose proof(Yn _ _ _ _ _ _ Iter Site)as Disp.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Disp))as EndTime.
rewrite Call in EndTime;cbn[snd]in EndTime.
refine(YhGN(w2n b)start x en u y ev rec tail lower Bank(Ya4 _ _ _ _ _ _ _ _ Site Run Call)C eq_refl End _ EndTime
Bytes Fetch Mx Fr Gap _ _ Call).
{ intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Equal;exact(Yad _ _ _ D)).
exact(Ya11 start st p lower M Base U P Alc(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Disp Sub))Low). }
all:intros h z v Hit H Body;
pose proof(YeEi start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x kb en ev rec b h z _ D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order
Pr On Sep Bank Joint Gx Read Logs Layout Arena Bytes Site Buffer eq_refl Live Al Hit H Body)as Out.
- exact(conj Out(Rule en b h z _ ev rec tail(ex_intro _ pc eq_refl)Site eq_refl Bytes C Buffer Hit H Body(ex_intro _ v eq_refl))).
- exact(Out eq_refl).
Qed.
End Cleanup.
End Qdz1.

Module Qdz2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q0F QhC Qb3I QblI QaHA QEr QWL QbzT QFO QeD Qb9 Qas QY Qgg QT QU Qb8 QaK Qap Qbg QaD QQ Qa6 Qab QJ Qac Qaa QmP QN QdY QaE QG Qaz Qbl.
Import Qma QKJ QaIQ QZ.
Import lemmas.
Import QVd QbQ QFC Qaj QbA.
Import QbZ QML QCC QaHA QEr.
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

Theorem YhPU input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+64<=w2n log ->
Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after stop o ev rec ca sender,YaqG t r stop o /\
reached(creation_body second)h(nonce_tail false)after /\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YG ev /\w2n rec+104<=w2n ev /\Yaw after ev rec /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Ya after(strlit "sender_address")sender /\Ycv bs tx msg fence first after sender /\
Ya after(strlit "contract_address")ca /\Yb4 after bs tx msg fence first ca /\
Yaw s ev rec /\
Yab after ev /\record_words s after rec /\YoX s after ev /\
YaT4 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
_ & _ & _ & _ & At & Out & Setup & Generic & Flow & _ & Fr & Gap & Pre & _ & _ & _ & Post & _ & Back & _ & (LivePost & Rec & _ & _ & Log & Zero) &
prior & ca & _ & LiveP & Hp & Al & _ & _ & _ & _ & _ & _ &
_ & entry & after & stop & sender & Witness & LiveU & Record & Fields & R & Tables & Stack & High & Heap & CA & Sender & Key & Next & Run & Final).
pose proof LiveP as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(YaUi prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(Ya3p _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
destruct Setup as(p & c & _ & _ & Original & Old & _ & _ & _ & _ & _ & _ & (tail & root & stack & _ & _ & hp & _ & _ & _ & _ & _ & Up & _) & _).
pose proof(proj1 Pre)as(E0 & C0 & _);pose proof(proj1 Old)as(E1 & C1 & _).
unfold YD in E0,E1;rewrite E0 in E1;injection E1 as <-;rewrite C0 in C1;injection C1 as <-.
split;[exact Original|].
split.
{ destruct(proj1(proj2 LiveU))as(ptr & Name & Base & Len & Fit).
destruct Witness as(_ & Mark & _ & _ & v & fin & RunC & BackC).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site
(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Post Mark)))))as Me.
exists ptr;split.
- rewrite(f_equal globals BackC:globals after=globals fin).
rewrite(Y93 entry fin guestFn_modify_state_commit v(proj1 Me) (or_intror(or_intror eq_refl))RunC
(strlit "frame_mem_ptr")ltac:(cbn[frame_keys List.map List.In];auto 8));exact Name.
- assert(Keep:forall i,i<=40 ->Y8(memory after)ev i=Y8(memory entry)ev i).
{ intros i Small;unfold Y8;rewrite High;[reflexivity|].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Keep by lia;exact(conj Base(conj Len Fit)). }
split.
{ intros i I;unfold Yj.
assert(Slot:w2n(rec+n2w i)%w=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
rewrite High,Record,Rec by lia;exact(proj1(proj2 Up)i I). }
split.
{ intros q H;rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hi) & _);exact(Hi q H). }
exact(YfFM s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ entry after sender
D Site(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))SK Before After HighGap Fr Gap Witness LiveU Stack High(proj1 Heap)).
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Theorem YhPX input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+64<=w2n log ->
mapped h ->Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m site last o,YaqG t r last o /\
reached(creation_body second)h(nonce_tail false)after /\
reached(nonce_tail false)after YTa site /\
Yp7 o /\evaluate(YTa,site)=(o,last) /\
Ya site(strlit "cm")m /\Ya site(strlit "contract_address")ca /\
Ya site(strlit "child_mark")sp /\Ya site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals site=globals after |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender /\Yj site m 32=panSem.Word ca /\
Yj site m 152=Yj after ev 168 /\Yj site m 160=Yj after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\
YG ev /\w2n rec+104<=w2n ev /\Yaw after ev rec /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Ycv bs tx msg fence first after sender /\Yb4 site bs tx msg fence first ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
Yaw s ev rec /\
Yab after ev /\record_words s after rec /\YoX s after ev /\
YaT4 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(YhPU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap Loss)
as(a & stop & o & ev & rec & ca & sender & Return & Path & Run & Flow & Fr & Gap & Stack & Tables & Sender & Key & Ca & New & Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
destruct(Ybdk a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ybdl x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Sp(conj Fp Family))))))))).
refine(Yb2 a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yiz a site bs tx msg fence first owns R(YbN _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.

Theorem YhP2 input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+64<=w2n log ->
mapped h ->Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m en fin o,
Yl t=Yl fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
(evaluate(creation_body second,h)=(r,t) ->Ya5N start t sp fp) /\
reached(creation_body second)h(nonce_tail false)after /\
reached(nonce_tail false)after(Yh guestFn_start_child)en /\
Yp7 o /\evaluate(Yh guestFn_start_child,en)=(o,fin) /\
Ya en(strlit "cm")m /\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "contract_address")ca /\Ya en(strlit "child_mark")sp /\
Ya en(strlit "child_mem_mark")fp /\Ya en(strlit "out_start")(n2w 0) /\
Ya en(strlit "out_size")(n2w 0) /\YiE en Yfw /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
Yj en m 16=panSem.Word sender /\Yj en m 32=panSem.Word ca /\
Yj en m 152=Yj after ev 168 /\Yj en m 160=Yj after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
YG ev /\w2n rec+104<=w2n ev /\Yaw after ev rec /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Ycv bs tx msg fence first after sender /\Yb4 en bs tx msg fence first ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
Yaw s ev rec /\
Yab after ev /\record_words s after rec /\YoX s after ev /\
YaT4 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(YhPX input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap M Loss)
as(a & ev & rec & ca & sender & sp & fp & m & site & last & v & Return & Path & Next & Flow & Tail &
Cm & Ca & Ms & Fs & Low & Bound & Room & Parent & G & From & To & A & B & Outside & Fr & Gap &
Stack & Tables & Key & New & Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(YbE2 site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)
as(en & fin & o & At & Eq & Msg & Kind & Mark & Mem & Start & Size & Contract & Scalar & Run & End & Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back & Exit).
split;[exact Back|split;[exact Exit|]].
split.
{ intro Full.
pose proof(Yn _ _ _ _ _ _ Path Next)as Sub.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Via Sub))as Here.
exists(panLang.Call(Some(None,None))(strlit "start_child")create_args),site,create_args.
split;[eapply reached_child;[exact Here|apply seq_left_run]|].
split;[split;reflexivity|split;[|exact(conj Ms Fs)]].
pose proof(Ya4 _ _ _ _ _ _ _ _ Sub Full Tail).
pose proof(evaluate_clock _ _ _ _ Tail);lia. }
split;[exact Path|split;[exact(Yn _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_ & V)|(ex & -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yj;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ Ptr)))))).
exact(Yb2 site en bs tx msg fence first ca(Ya1 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
End Qdz2.

Module Qdz3.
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
Import Qma Q0F QhC Qb3I QaVn QcId QbzT Qdz2 QbQ Qa9L QSX Qa8s QbwW QE0 QFO QeD QKJ Qvg Q8y Qas QY Qgg QT QU Qb8 Qan QaK QZ QbF Qap Qbg QFC QaD QQ Qa6 Qab Qai QBe QJ Qac Qaa QmP QN QkW QdY QG Qaz Qbl.
Import QML QCC QaHA QEr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yj5V input ctxt initial k sys d(s h t:S)second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(creation_body second)h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yl d=Yl s ->mapped h ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->
Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->
exists a z last ev rec ca sender sp fp m v,
(evaluate(creation_body second,h)=(r,t) ->Ya5N boot t sp fp) /\
reached(creation_body second)h(nonce_tail false)a /\
reached Yz d YfJ z /\evaluate(YfJ,z)=(Some(panSem.Return v),last) /\
Yl t=Yl last /\mapped z /\YG ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
Ybd z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
YiE z(strlit "csnap"::Yfw) /\Ya z(strlit "child_mark")sp /\
Ya z(strlit "child_mem_mark")fp /\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca /\
Yj z m 16=panSem.Word sender /\Yj z m 32=panSem.Word ca /\
Ybu z bs pl rows n bo arr tx log builder msg fence first /\
Ycv bs tx msg fence first z sender /\Yb4 z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
Yaw s ev rec /\Yab a ev /\record_words s a rec /\YoX s a ev /\
YaT4 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb /\
Yb5B s z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss(x & Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhP2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r
D Site Via Order Before After High M Loss)as(a & ev & rec & ca & sender & sp & fp & m & en & fin & o &
Back & Result & Pair & At & Next & Flow & Run & Cm & Kind & Ca & Mark & MemoryMark & Off & Size & Scalars & Low & Bound & Room & _ &
Gl & From & Cell & _ & _ & Outside & Fr & Gap & Stack & T & Sender & K & Sp & Fp & Orig & Placed & Saved & Above & Watch & Step).
destruct Result as[(rv & w & Value & Ret)|(ex & Err & Same)];[|congruence].
pose proof(YafB a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At Next)as Reach.
pose proof(Yn _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YaNj en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)
as(z & last & Loc & Trace & Guard & Rest & Exit).
destruct(YaAu en z last m o(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Flow Rest)
as[(fault & Fail & _)|(v & depth & Done & _ & _ & Open & Eval)];[congruence|].
rewrite Done in Eval.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Ybl0 input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Site Path U P Time Floor(YiR boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Order Before After Me Te K Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(YeK a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
pose proof(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key Yfw ->Ya en key val ->Ya z key val).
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
destruct(Scalars key In)as(w0 & H);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact MemoryMark]|split;[exact Fp|]].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);rewrite Gl,FLOOKUP_UPDATE;exact Fp|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Ca]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgF a z bs tx msg fence first sender _ Sender).
intros owns R;apply Pass.
refine(Yiz a en bs tx msg fence first owns R(YbN _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q H;rewrite Keep by lia;apply Outside;right;exact H|].
refine(conj Orig(conj Placed(conj Saved(conj Above(conj(conj Watch Step)_))))).
exact(YewP input ctxt initial k sys d s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After
Next Gl Low(fun q H=>Outside q(or_introl H))Trace eq_refl Step).
Qed.
End Qdz3.

Module Qdz4.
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
Import QcaI QY Qgg QT Qa2 QU QQ Qmn QBe QJ Qac Qag QB6 Qmh QN.
Import QML QCC QaHA QEr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yif7 {F} root(start z t:state 64 F)m ca ev rec sp ret:
mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->
YiE z(strlit "csnap"::Yfw) ->
Ya z(strlit "child_mem_mark")sp ->Ya z(strlit "out_start")(n2w 0) ->
Ya z(strlit "out_size")(n2w 0) ->Ya z(strlit "contract_address")ca ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
reached root start YfJ z ->evaluate(YfJ,z)=(Some(panSem.Return ret),t) ->
exists en opened child cr entry final out,
reached root start(Yh guestFn_frame_open)en /\Yl en=Yl z /\
Ya en(strlit "msg")m /\Ya en(strlit "kind")(n2w 2) /\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\
Yj entry cr 56=panSem.Word sp /\
(forall mark,Ya z(strlit "child_mark")mark ->Yj entry cr 48=panSem.Word mark) /\

(forall a,~YHY cr a ->memory entry a=memory opened a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yx t=Yx final.
Proof.
intros M Cm Kind Sc Mark Off Sz Ca Ev Cur Reach Run.
destruct(YdpE root start z t m ret(proj1 M)Cm Kind Reach Run)
as(en & opened & frame & ready & Path & Msg & Tag & E & Open & After & B & L & Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y09 en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)
as(child & cr & -> & Act & C & (Parent & Prev & K & Ptr)).
destruct(Ycnr en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)
as(c & r & [= <-] & _ & Cr & Gap & _).
rewrite C in Cr;injection Cr as <-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite B;exact(YP _ _ _ _ Open Me)).
assert(Sr:YiE ready(strlit "csnap"::Yfw))by(unfold YiE,Ya;rewrite L;exact Sc).
destruct(YgU4 root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)
as(entry & final & out & Site & Mp & Ge & Ss & Sp & Links & Other & Call & End).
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
End Qdz4.

Module Qdz5.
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
Import QIQ Q0F Qdz3 QzY QSu Qdz4 QbzT QaDC QSv QE0 Qcbu Qcbv QFO QaRb Qax5 QakG QeD Qb9 Qvg QeH Qas QY QT Qia QeJ Qan QaK QZ QbF Qbg QaE QbQ QaD QQ Qa6 QbS Qai QBe QJ QaW Qac Qag QbA Qaa QN QG Qaz Qad Qbl Qaw.
Import QML QCC QaHA QEr.
Import Qa8C Qaj QcK QiX QcW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YihW input ctxt s0 k sys d(s h t:S)second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let boot:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(creation_body second)h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yl d=Yl s ->mapped h ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->
Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->
forall root stack parent cont tail l,
nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->
exists a fp cr,reached(creation_body second)h(nonce_tail false)a /\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\Y8(memory t)cr 56=fp /\
(evaluate(creation_body second,h)=(r,t) ->YaH5 boot t cr) /\
(forall c,YD t c ->Ya7X t c cr) /\
YbVx d t parent cr lower.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret root stack parent cont tail l Nest X.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(Yj5V input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)
as(a & z & last & ev & rec & ca & sender & sp & fp & m & v & Pair & Nonce & Reach & Eval & Back & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Mark & Fp & Zp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
Orig & Placed & Saved & Above & Commit & LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yif7 Yz d z last m ca ev rec fp v Mz Cm Kind Sc Mark Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
SavedFp & SavedSp & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:YmC z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Start:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(YaJL input ctxt s0 k lower entry final child cr m out D U P TimeE
(Yn _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)
as(Active & Continuation & Watch & Extra & ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yq in I by lia;lia. }
pose proof(proj1 Orig)as(OldEv & OldCur & _).
pose proof(proj1(proj1 X))as(E0 & R0 & _).
unfold YD in OldEv,E0;rewrite OldEv in E0;injection E0 as <-.
rewrite OldCur in R0;injection R0 as <-.
exists a,fp,cr;split;[exact Nonce|split;[exact Fp|split]].
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- assert(LoadMark:Y8(memory t)cr 56=fp).
{ change(theWord(Yj t cr 56)=fp);unfold Yj;rewrite Memory,
(Watch _(Y2L child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
unfold Yj in SavedFp;rewrite SavedFp;reflexivity. }
split;[exact LoadMark|].
split.
{ intro Run;exists sp,fp;split;[|split;[|exact(Pair Run)]].
- unfold Yj;rewrite Memory,(Watch _(Y2L child cr cr 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(SavedSp sp Sp).
- unfold Yj;rewrite Memory,(Watch _(Y2L child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact SavedFp. }
split.
{ assert(Init:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Aop:Y7 op)by(change(Y7(Yl op));now rewrite E).
assert(Sm:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(now rewrite Ge).
assert(Fm:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(now rewrite Ge).
assert(Evop:YD op ev)by(unfold YD;now rewrite Ge).
assert(Low:w2n fp<=w2n m).
{ destruct Aop as(h0 & f0 & s1 & (_ & F & S1) & _ & _ & _ & L & _).
change(FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord s1))in S1.
change(FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord f0))in F.
rewrite Fm in F;rewrite Sm in S1;injection F as <-;injection S1 as <-;exact L. }
pose proof(YFz op opened ev m fp m _ _ Mop Evop Msg Fm Sm Low
(or_intror(N.le_refl _))Bound(Ybo op m 120)Open)as CodeRoom.
pose proof(YeMC input ctxt s0 k lower op opened entry final ev(n2w 2)m fp m _ child cr out
D Init(Yn _ _ _ _ _ _ Site Path)Mop Aop ltac:(unfold Ybd;now rewrite Ge)Evop ltac:(exists rec;now rewrite Ge)
Tag Msg Fm Sm Low(or_intror(N.le_refl _))Bound(Ybo op m 120)CodeRoom Open G Other
(Yn _ _ _ _ _ _ Site At)Act C Fc Link(or_intror Start)U P TimeE Call)as St.
pose proof(Yb74 final t child cr Exit St)as Ready.
intros c A;pose proof(proj1(proj1 Ready))as B;unfold YD in A,B;rewrite B in A;now injection A as <-. }
exists(nonce_tail false),a,YfJ,z,last,v.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Reach))as TL.
rewrite Eval in TL;cbn[snd]in TL.
assert(TA:lower<=clock a).
{ pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Via Nonce))as BeforeRun.
pose proof(evaluate_clock(nonce_tail false)a)as BoundA.
destruct(evaluate(nonce_tail false,a))as[o0 t0]eqn:Ea.
specialize(BoundA _ _ eq_refl);cbn[snd]in BeforeRun;lia. }
refine(conj(or_intror eq_refl)(conj(Yn _ _ _ _ _ _ Via Nonce)(conj TA
(conj(or_intror eq_refl)(conj Reach(conj Eval(conj TL(conj(f_equal globals Back:globals t=globals last)_)))))))).
rewrite LoadMark;split;[exact Fp|split;[exact Zp|]].
destruct Placed as(ptr & Ptr0 & Base & Len & Fit);rewrite Fp in Ptr0;injection Ptr0 as <-.
assert(Fields:forall i,i<=40 ->Y8(memory t)ev i=Y8(memory a)ev i).
{ intros i BoundI;unfold Y8;rewrite AboveChild,High;try reflexivity;
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YbPa;rewrite !Fields by lia;auto.
Qed.
End Qdz5.

Module Qdz6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbup QDj QZi QaJh QLy Q0F Qcjn QbOZ QbzS QbzT Qdz5 QbDs QFO Qart QaE6 Qa9J Q4v QaEf Qvg Qa4m QVK QY QT Q7p Qke Qel QeJ Qan QaK QZ Qa1 QbF Qca QaE QbQ QWz QaD QhE QUu Qbr QaM QQ Qa6 QbS QqM Qab Qai QJ QaW Qac Qaa QN QG Qaz Qad.
Import Qa8C.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.

Lemma Ylsa:
~YD t ev ->
YcM8 s bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Bad e c post St Watch Tail.
pose proof(proj1 St)as(E & R & _).
pose proof(proj1(proj1 X))as(E0 & R0 & _).
unfold YD in E,E0;rewrite E in E0;injection E0 as ->.
rewrite R in R0;injection R0 as ->.
apply Bad.
destruct(YaJ _ _ _ N0)as((Fr & Gap & _) & _).
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->
memory t x=memory s x /\YD t ev).
{ intros x Own High.
destruct(Y4g s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_ & Hand & _).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1(proj1(Watch x Cls Away Hand Cell))))
as((_ & ((Et & _) & _) & _ & Eq) & _).
exact(conj Eq Et). }

destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Prefix.

Section Prefix.
Context(s t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.

Lemma Ylsb(z:S):
(forall q,Yel ev rec q ->(forall i,List.In i Yjf ->q<>(ev+n2w i)%w) ->
Yen ev rec q ->cellP s ev rec q(memory s q) ->Ykc s z bs tx msg fence first ev rec q) ->
Yrj z t ev ->YD t ev.
Proof.
intros Watch Tail.
destruct(YaJ _ _ _ N0)as((Fr & Gap & _) & _).
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->
memory t x=memory s x /\YD t ev).
{ intros x Own High.
destruct(Y4g s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_ & Hand & _).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell))
as((_ & ((Et & _) & _) & _ & Eq) & _).
exact(conj Eq Et). }

destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Ylr6 post last ca o:
Ybmz s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true ->
(forall after stop,reached after_sender post(nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->Yl last=Yl stop ->Yrj after t ev) ->
YD t ev.
Proof.
intros(en & post' & stop & addr & Witness & Lu & _ & _ & _ & _ & St & Keep & (Pass & _) & _ & _ & _ & Next & Run & Finish)Refund.

refine(Ylsb post' _(Refund post' stop Next Run Finish)).
{ intros q Clear Away Hand Cell.
destruct(YaJ _ _ _ N0)as((Fr & Gap & _) & _).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg & _ & Apart & Eq) & _) & _).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & T & Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yj in *.
+ rewrite <-Keep;[exact L8|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
Qed.
End Prefix.

Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma Ylr7(s d h t:S)second r hp root stack parent cont tail l:
Ybjg bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached YU s Yz d ->Yl d=Yl s ->
reached Yz d(creation_body second)h ->Yl h=Yl s ->
mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->
Yo s hp ->w2n hp<=scratchStart ->~YD t parent ->
YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call Result Nest X Hp Hi Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->
Yl t=Yl pre ->
YasR bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back(ev & rec & _ & _ & Stack & _ & _ & _ & Ok & _).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold YD in Act,Parent;rewrite Parent in Act;injection Act as <-.
destruct(YbHk s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l hp Nest X Hp Hi Ok(YWC pre parent))as(K & A).
apply Lost;change(YD(Yl t)parent);rewrite Back;exact A. }
destruct(YO0 h t second r M Result Call)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path & Entry & Site & Out)].
{ destruct Result as[(v & V)|(e & E)].
- subst r.
assert(Cut:prefix_target YiY[] (creation_body second)=Some(YBE second))
by(destruct second;[exact create2_cut|exact Yau3]).
destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u & last & Path & _).
destruct(Yz9 _ _ _ _ _ Path)as(z & Z & _).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl(Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail0 & root0 & stack0 & _ & _ & hp1 & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Failed)|Run].
- exfalso;refine(Fail pre ex _(eq_trans(Throw ex Failed)(eq_trans Back(eq_sym Eq)))Setup).
destruct Out as[(e & E0 & Run0 & _)|(v & w & Run0 & _)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YD in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

End Loss.

Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem YhVj(s h t:S)pc second r input ctxt s0 k kb root stack parent cont tail l sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let d:=Ybj(Ya2 s)pc in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n(YE bs)+64<=w2n log ->mapped d ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yek bs tx msg fence first s ->
Ybjg bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached YU s Yz d ->reached Yz d(creation_body second)h ->
Yl h=Yl s ->evaluate(creation_body second,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) ->
YauP start d t parent lower.
Proof.
intros D start main d Sys Iter U P Clock Floor Order KeyGap M Before After Nest X Layout Fresh Prepare Local Via Eq Run Ret Lost cr Cur.
assert(Flow:((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)))by now left.
pose proof(Yn _ _ _ _ _ _ Iter Local)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaN _ _ _ _ Dispatch))as Time.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof Layout as(ws & item & labels & _ & _ & _ & _ & Prefix & _).
destruct(proj1 Prefix)as(heap & Heap & _ & Hi & _).

pose proof(Ylsa s t parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l heap Nest X Heap Hi Lost)as Safe.
pose proof(Ylr7 bs pl rows n bo arr tx log buf address msg fence first lo s d h t second r heap root stack parent cont tail l
Prepare Local eq_refl Via Eq Mh Run Flow Nest X Heap Hi Lost)as Sender.
assert(Fl:YaU r)by(destruct Flow as[(v & ->)|(ex & ->)];[exact I|reflexivity]).
pose proof(YelI s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb
D Sys Iter U P Clock Floor Order Before After Layout Local Via Eq
(YmY bs tx msg fence first s h Eq Fresh)Fl Safe Sender)as Cases.
destruct(Yfis s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss & Witness)].
- exfalso.
destruct Hit as(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
Exec & EqPre & Origin & Entry & At & Outcome & Setup & Body & InnerFlow & Act & Fr & Gap & St &
Caller & Visit & Read & Post & Tail & Exit & OldWatch & Warm & prior & ca & Cut & PriorLive & Hp &
Align & Room & Limit & LocalKey & Clear & Alloc & Key & Alive & Nonce & Reject).
destruct Setup as(e & c & _ & _ & Stack & Live0 & _).
pose proof(proj1 St)as(E & R & _);pose proof(proj1 Live0)as(E0 & R0 & _).
unfold YD in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-.
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold YD in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
apply Lost.
exact(Ylr6 s t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l heap
Nest X Heap Hi _ last ca o Nonce Reject).
- destruct(YihW input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness Ret
root stack parent cont tail l Nest X)as(a & fp & cr0 & Reach & _ & C & _ & Pair & Ready & Keep).
rewrite Cur in C;injection C as <-;split;[exact Keep|].
split;[|exact Ready].
exact(Yc4E start d t t cr _ _ _ Via Run eq_refl(Pair Run)).
Qed.
End Loss.
End Qdz6.

Module Qdz7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbup Qckk QbDs QbpD QbwN QXH Qart Q8v QayA QaIP QaEf Qa4m Qxq QT Qb8 QeJ QaK QZ Qbu QbQ Qaj Qbr QaM QQ QbZ QbS Qbp QqM Qab Qai QJ Qag Qaa QN QG Qj3 Qad Qaw.
Import Qcvg.
Import QaE Qa8C.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YhVm input ctxt s0 k lower(s d h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh f)h ->reached Yz d(Yh f)h ->lower<=clock t ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yo s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(before_mark YbU(Yh f),h)=(rr,pre) ->YaU rr ->
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
(forall target u en,caller_path YbU target u(Yh f)h ->
reached(Yh f)h Ybm en ->Yx en=Yx u ->
YDt u en ->Yzd en) ->
evaluate(Yh f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
(forall pre,evaluate(before_mark YbU(Yh f),h)=(None,pre) ->Yab pre ev) ->
YauP start d t ev lower.
Proof.
intros D start U P Hit LocalHit Time Kind Nest X Hp Hi Ready Rows HRun Flow Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Stack:forall pre(en:S)rr,evaluate(before_mark YbU(Yh f),h)=(rr,pre) ->YaU rr ->
Yx pre=Yx en ->Yaw en ev rec).
{ intros pre en rr Pre L Data.
apply(Yei pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):QqM.YdW s ev(ev+n2w 88)%w)as Own.
destruct(YDs s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_ & Hand & _).
destruct(Y4g s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(before_mark YbU(Yh f),h)=(rr,pre) ->YaU rr ->
Yrj pre t ev ->YauP start d t ev lower).
{ intros pre rr Pre L Tail.
destruct(YbHk s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K & E).
intro No;contradiction. }
assert(Ga:forall en mid rr,reached(Yh f)h Ybm en ->
evaluate(Ybm,en)=(rr,mid) ->Y7 en).
{ intros en mid rr R Eval.
pose proof(Ya4 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Hit R)ltac:(lia)). }
destruct(Yard h t f r ev(fun _=>True)Kind Flow HRun(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ exact(Reject t _ Early eq_refl(YWC t ev)). }
destruct(classic(Yrj pre t ev))as[Tail|No].
{ exact(Reject pre None Run Logic.I Tail). }
assert(Arenas:forall en,reached(Yh f)h Ybm en ->Y7 en).
{ intros en Here;destruct(evaluate(Ybm,en))as[res z]eqn:E;exact(Ga en z res Here E). }
destruct(YaVG f h t r ev Kind Mh Flow Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & (target0 & Path0) & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
pose proof(Rows target0 u0 en Path0 Reach E Args)as Live.
pose proof(eq_trans Data0(eq_sym E))as Mem.
pose proof(Stack pre en None Run Logic.I Mem)as St.
pose proof(Arenas en Reach)as Arena.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as Root.
pose proof(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Reach HRun Call))as Le.
intros _ cr Ct.
split.
2:{ pose proof(Yc4E start d t mid cr _ _ _(Yn _ _ _ _ _ _ LocalHit Reach)Call(f_equal memory Back) )as FromRun.
rewrite(f_equal globals Back:globals t=globals mid)in Ct.
destruct(YdN6 input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)
Arena Fr Gap St(or_intror Live)U P Le Call cr Ct)as(Origin & ReadyChild & _).
split;[exact(FromRun Origin)|].
intros child ActiveChild;refine(Yb74 mid t child cr(f_equal(@Yx _)Back) (ReadyChild child _)).
unfold YD in ActiveChild|-*;now rewrite(f_equal globals Back:globals t=globals mid)in ActiveChild. }
refine(Yegf d mid t ev cr lower(f_equal(@Yx _)Back)_).
refine(Yev8 input ctxt s0 k lower d en mid ev rec D Root(Yn _ _ _ _ _ _ LocalHit Reach)
(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St(or_intror Live)U P Le Call _ cr _).
- unfold Yab;rewrite <-(f_equal fst Mem:memory pre=memory en),<-(f_equal snd Mem:globals pre=globals en).
exact(Pl pre Run).
- rewrite(f_equal globals Back:globals t=globals mid)in Ct;exact Ct.
Qed.
End Qdz7.

Module Qcbw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbTy QyJ Qcj3 QaeS QcuV Qaf6 QWp QarQ Q6R Qbrt QSD QaeR Qalb QaaU QbOP QeD QKJ Q8M QaEJ QPW QaAU QaZ6 QUK QWK QbpS Qvg Q8y Qas Qxq QY QT Qkb QXl QGP Qb8 Qan Qap QbV Qbu QaE Qgx QbQ Qaj QaD QhE Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa QN QG Qaz Qy8 Qam Qact Qaw Qa7.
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
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YdKY input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(before_mark YbU(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YbvJ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.

pose proof(fun site args x p ls rt v z=>YevU address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
assert(Ev:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ybw1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(YWA start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(Ya68 s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Ybrk start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymf in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(before_mark YbU(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(YpK s x z rec Rx W)|].
exact(YePe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(YaHw op h x site args Op Mh Visit Here _).
destruct(wmark(Ygx op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(Ya4C op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(YcdF start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(YpK s x z rec Rx(YPK x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark YbU(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YZ4 en z val(fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E Dom B(Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(YWA start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh(Lu & Ru & Su);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YcnF start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(YpK s u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(YpK s x y rec Rx Kp)(Pass(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(YpK s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(YiR start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qcbw.

Module Qdz8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbup QbwM Qpx Qdz7 Qbrz QWp QarQ QbpC QblJ Qvg Q8y QcIW QdA Qas Qxq QT Qan QaK Qa1 Qbu QaE Qgx QbQ Qaj QuH QaD Qpb Qkl QQ QbZ QbS Qab Qai QJ Qac Qaa QN QG Qaz Qaw.
Import Qcbw QbYD QSD Q4v Qeu.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.

Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yj2G input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->Yek bs tx msg fence first(dec_clock x) ->
forall d op h t ret ev,
reached YU(dec_clock x)Yz d ->Yl d=Yl x ->
(op=241 \/op=242) ->reached Yz d(Yh(Yaz op))h ->
Yl h=Yl d ->YD x ev ->
evaluate(Yh(Yaz op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->
YauP start d t ev lower.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old
d op h t ret active LocalSite Frame Op LocalHit HH Act Run Flow0.
assert(H:Yl h=Yl(dec_clock x))by exact(eq_trans HH Frame).
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YMu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qkl.Yjt(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):
YjB bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(active=ev)by(change(YD x ev)in Ev;unfold YD in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.

destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.

assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
assert(Pl:(forall pre,evaluate(before_mark YbU(Yh(Yaz op)),h)=(None,pre) ->Yab pre ev)).
{ intros pre Exec.
pose proof(YdKY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op None ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Exec I
Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as LivePre.
exact(proj1(proj2(proj1 LivePre))). }
refine(YhVm input ctxt s0 k lower(dec_clock x)d h t(Yaz op)ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P
(Yn _ _ _ _ _ _ Sys Hit)LocalHit Lt Kind Nest Xs Hp Hi _ _ Run Flow0 Pl).
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(YaIG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YaQK(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(YaJX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YaI4(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YaJY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }
intros target u en Path Reach Data Args.
exact(Yfhf(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en
D Sys Hit U P Time Sponge Order Op H Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Seed Target KeyGap Path Reach Data Args).
Qed.
End Setup.
End Qdz8.

Module Qdz9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbup Qckk QbDs QXH Qart QaIP QaEf Qbcd QT Qb8 QeJ QaK QZ QbQ Qaj QCD Q4k Qbr QaM QQ QbZ QjR QbS Qbp QqM Qab Qai QJ Qag QkZ Qaa QN QG Qj3 Qad Qaw.
Import Qcvg.
Import QaE Qa8C.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YhVn input ctxt s0 k lower(s d h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh f)h ->reached Yz d(Yh f)h ->lower<=clock t ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yo s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(YdN(Yh f),h)=(rr,pre) ->YaU rr ->
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
evaluate(Yh f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) ->
(forall pre,evaluate(YdN(Yh f),h)=(None,pre) ->Yab pre ev) ->
YauP start d t ev lower.
Proof.
intros D start U P Hit LocalHit Time Kind Nest X Hp Hi Ready HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Stack:forall pre(en:S)rr,evaluate(YdN(Yh f),h)=(rr,pre) ->YaU rr ->
Yx pre=Yx en ->Yaw en ev rec).
{ intros pre en rr Pre L Data.
apply(Yei pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):QqM.YdW s ev(ev+n2w 88)%w)as Own.
destruct(YDs s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_ & Hand & _).
destruct(Y4g s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Ga:forall en mid rr,reached(Yh f)h Ybm en ->
evaluate(Ybm,en)=(rr,mid) ->Y7 en).
{ intros en mid rr R Eval.
pose proof(Ya4 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Hit R)ltac:(lia)). }
assert(K:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f))=fst(Yj9(YnY op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0 & Op0 & Args).
assert(Cut:prefix_target Yhe[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f)))QCD.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct Flow as(value & ->);intros Pl No cr Ct.
- destruct(Yafs op0 _ h t value Op0 Args Cut Mh HRun)as(pre & en & mid & flag & post & fin & Prefix & Data & R & E & Q & One & Fp0 & Mp & Tail & Exit).
pose proof(Stack pre en None Prefix Logic.I Data)as St.
pose proof(proj1 St)as(A & Cur & (empty & Empty) & _).
pose proof(Ga en mid _ R E)as Arena.
destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ exfalso;apply No.
refine(proj2(YbHk s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I)_)).
exact(YaY2 h pre en mid post fin t f ev flag value Mh Prefix Data R
(YaoH en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E Fail)Fp0 Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(Yn _ _ _ _ _ _ Hit R)as Reach.
split.
2:{ pose proof(Yc4E start d t mid cr _ _ _(Yn _ _ _ _ _ _ LocalHit R)E(f_equal memory Eq) )as FromRun.
rewrite(f_equal globals Eq:globals t=globals mid)in Ct.
destruct(YdN6 input ctxt s0 k lower en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)
Arena Fr Gap St(or_introl Q)U P(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ R HRun E))E cr Ct)as(Origin & ReadyChild & _).
split;[exact(FromRun Origin)|].
intros child ActiveChild;refine(Yb74 mid t child cr(f_equal(@Yx _)Eq) (ReadyChild child _)).
unfold YD in ActiveChild|-*;now rewrite(f_equal globals Eq:globals t=globals mid)in ActiveChild. }
refine(Yegf d mid t ev cr lower(f_equal(@Yx _)Eq)_).
refine(Yev8 input ctxt s0 k lower d en mid ev rec D Reach(Yn _ _ _ _ _ _ LocalHit R)
(path_mapped _ _ _ _ Mh R)Arena Fr Gap St(or_introl Q)U P _ E _ cr _).
+ exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ R HRun E)).
+ unfold Yab;rewrite <-(f_equal fst Data:memory pre=memory en),<-(f_equal snd Data:globals pre=globals en).
exact(Pl pre Prefix).
+ rewrite(f_equal globals Eq:globals t=globals mid)in Ct;exact Ct.
Qed.
End Qdz9.

Module QdAa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbup QbpA Qpx QblF Qbgj Qdz9 QUK Qvg Q8y QdA Qas QT Qan QaK Qa1 QaE Qgx QbQ Qaj QuH QaD Qpb QQ QbZ QbS Qab Qai QJ Qac QkZ Qaa QN QG Qaz Qaw.
Import Qcbw QbYD QSD Q4v Qeu.
Open Scope N_scope.

Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma YkmN input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->Yek bs tx msg fence first(dec_clock x) ->
forall d op h t ret ev,
reached YU(dec_clock x)Yz d ->Yl d=Yl x ->
(op=244 \/op=250) ->reached Yz d(Yh(Yaz op))h ->
Yl h=Yl d ->YD x ev ->
evaluate(Yh(Yaz op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) ->
YauP start d t ev lower.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old
d op h t ret active LocalSite Frame Op LocalHit HH Act Run Flow0.
assert(H:Yl h=Yl(dec_clock x))by exact(eq_trans HH Frame).
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(active=ev)by(change(YD x ev)in Ev;unfold YD in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.

assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.

assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
assert(Pl:(forall pre,evaluate(YdN(Yh(Yaz op)),h)=(None,pre) ->Yab pre ev)).
{ intros pre Exec.
pose proof(Yb7x(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre(Yaz op)None ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Exec I
Before After Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))
(conj Ix(conj TxOrder(proj1(proj2 Old)))))as LivePre.
exact(proj1(proj2(proj1 LivePre))). }
refine(YhVn input ctxt s0 k lower(dec_clock x)d h t(Yaz op)ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P
(Yn _ _ _ _ _ _ Sys Hit)LocalHit Lt Kind Nest Xs Hp Hi _ Run Flow0 Pl).
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(YaWU input ctxt s0 k sys(dec_clock x)d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YaYW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YaYX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YaYx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick
(ex_intro _ aa(ex_intro _ ak Linked))h(Yaz op)pre r _ eq_refl
(Yn _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }

Qed.
End Setup.
End QdAa.

Module QdAb.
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

Import Qku Qdz1 Qdz6 Qr2 Q1H QhR Qpx Qdz8 Qtj QdAa Qa9J Q4v Qa8r Qvg Q8y QdA Qas QT QeJ Qan Qa1 Qbj QaE Qgx QbQ Qc6 QaD Qpb QbE Qa5 QQ QaQ Qa6 Qcy Qab Qai QJ Qaa QN QG Qbh Qaz Qaw.
Import Qbup QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem YhGM lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yah bs tx ->
QbE.driver_prefix head x ->Yal Yap x=true ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
G x ->Yek bs tx msg fence first x ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
Y7 x ->Yln x ->evaluate(YU,dec_clock x)=(None,y) ->
YSr(dec_clock x)y ->
Yeb1 start x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Run Launch.
refine(YhGK start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Run Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Pr))as Visit.
destruct(YeF x On)as(w & Guard & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in U,P,Sys,Layout,Sep,Bank|-*.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Qother].
{ exact(YkmN bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) (YmY bs tx msg fence first x(dec_clock x)eq_refl Read)
en(w2n b)h z r ev Site Frame Quiet Hit H(proj1 C)Body Flow). }
destruct(classic(w2n b=241 \/w2n b=242))as[Value|Pother].
{ exact(Yj2G bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) (YmY bs tx msg fence first x(dec_clock x)eq_refl Read)
en(w2n b)h z r ev Site Frame Value Hit H(proj1 C)Body(or_introl Flow)). }
assert(Cases:List.In(w2n b)[240;245])by(cbn[List.In]in Kind|-*;intuition congruence).
destruct Pc as(pc & ->).
assert(Cre:exists second,Yaz(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ destruct Cases as[<-|[<-|[]]];[exists false|exists true];reflexivity. }
destruct Cre as(second & Op).
rewrite Op in Hit,Body.
pose proof(YmY bs tx msg fence first x(dec_clock x)eq_refl Read)as TickRead.
pose proof(YiR _ x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(Ycxr bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx)))TickRead(proj1(proj1 Logs)))as Setup.
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l & X) & _).
pose proof Bank as(e & q & rest & root & stack & Live & Nest & Spill & _).
destruct C as(E & R & Chain).
pose proof(proj1 Live)as(Act & Cur & _).
unfold YD in Act;rewrite E in Act;injection Act as <-.
rewrite R in Cur;injection Cur as <-.
pose proof(Ylb x ev rec _ Spill _ Chain)as Same;injection Same as <-.
pose proof(Yhz x(dec_clock x)root stack ev rec rest l Nest eq_refl eq_refl X)as Xt.
exact(YhVj bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
(dec_clock x)h z pc second r input ctxt s0 k kb root stack ev rec rest l sys lower
D Sys Iter U P Time ltac:(lia)Order KeyGap Mx Before After Nest Xt TickLayout TickRead Setup Site Hit H Body Flow).
Qed.
End Cleanup.
End QdAb.

Module Qcbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcYm QHo QT QU QabB QaK Qgx QaV Qaof QQ Qbp QaH QJ Qac QiU QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YeD0(s u:S)op:
let Q:=@YE4 HostMemory.HostMemory in
mapped s ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->
(forall h t r,reached Yz s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(Yh(Yaz op),h)=(r,t) ->
Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t) ->
Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(YaQ YI Yz s)as(j & W).
pose proof(Yis _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgY s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yajb _ s _ z op rv C Cen Hop DL Run)|exact(YaiW _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exact(YapT t(set_locals(locals s)z)Fin(Step h t _ At En Hr I(fun _ _=>Fin))).
- assert(Body:exists h t,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yaja _ s _ z op exn C Cen Hop DL Run)|exact(YaiV _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
pose proof(YP _(YaY s(n2w op))_ _ Run M)as Mz.
exact(YfxD s z u exn Mz
(YapT t z Fin(Step h t _ At En Hr eq_refl ltac:(intros;discriminate)))Handler).
Qed.
End Qcbx.

Module Qcby.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QWp QSD QbYD QKJ Qvg QHo Qafx QoH QaTK Qas QT Qfq Qb8 Qan Qap QbQ QCD QaD QaV Q4k Qbr Qkl QaM QQ QjR Qa6 Qab Qai QoB QJ QaW Qac Qag QkZ QN QG Qaz Qj3 Qaw.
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

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yb2O x ev rec:Live ev rec(ev+n2w 112)%w x ->Yik x ev rec.
Proof. intros(((_ & (St & _) & _) & _) & Buf & _);exact(conj St Buf). Qed.

Lemma Ykm5 input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Qr:=@YE4 HostMemory.HostMemory in
(forall pre en mid,evaluate(YdN(Yh f0),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f0)h Ybm en ->
YlW en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Qr mid) ->
Qr t.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Qr Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(Yb7x s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(YaN _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
-
destruct(Yafs op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ change(YE4(Yl t));rewrite(One Yes).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(YrU pre en ev rec(eq_sym Data)(Yb2O pre ev rec LiveP))as Ben.
destruct(Ya8c en mid ev rec flag(path_mapped _ _ _ _ Mh R)Fr Ben E No)as(_ & Bmid).
pose proof(YrU mid post ev rec(f_equal Yx Fp)Bmid)as Bpost.
pose proof(Yr8 QCD.after_started post fin ev rec 1 _ started_tail_checked Mp Fr Bpost Tail I)as Bfin.
exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(YrU fin t ev rec(f_equal Yx Exit)Bfin).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(Yacn op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(Yb2O t ev rec(proj1(Prefix t _ Early eq_refl))). }
pose proof(YrU pre en ev rec(eq_sym Data)(Yb2O pre ev rec(proj1(Prefix pre None Run I))))as Ben.
pose proof(Ycg5 en mid ev rec exn(path_mapped _ _ _ _ Mh R)Fr Ben E)as Bmid.
exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(YrU mid t ev rec(f_equal Yx F)Bmid).
Qed.
End Loss.
End Qcby.

Module QdAc.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QakS QafM QbQ.
Import QPe QkT QoB Qac Qag Qaky Qzh Qeg.
Import Qgf QalE QdO.
Theorem YhQl input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybm s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->
Yee s bs pl rows n bo arr tx log builder rootmsg fence first ->YcZ s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists en opened child,reached Ybm s(Yh guestFn_frame_open)en /\reached QG.entry_call start(Yh guestFn_frame_open)en /\evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\YG child /\Yab opened child /\w2n child+280<=w2n ev /\
YOB opened child 168 264 /\YOB opened child 176 272 /\(exists childrec,scratchStart<=w2n childrec /\w2n childrec+104<=w2n child /\Ya0 opened child childrec) /\(Yee opened bs pl rows n bo arr tx log builder rootmsg fence first /\YcZ opened bs pl rows n bo arr tx log builder rootmsg fence first child a b) /\
exists ready endcall rv,reached Ybm s Qgg.Ymh ready /\Yl ready=Yl opened /\Qgg.YiE ready(strlit "csnap"::Qgg.Yfw) /\evaluate(Qgg.Ymh,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall /\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,Yj ready child 112=panSem.Word cm /\w2n child+280<=w2n cm /\w2n cm+176<=dimword 64 /\(YlW s ->YiL ready cm).
Proof.
intros D start Site Ev(hp & fp & sp & (Hp & Fp & Sp) & Order)Ar Geo Ix Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeD input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty & Empty).
destruct(Ye1Q s t ev rec tail empty(proj1 Ms)Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S & Fp' & Low & High & G & Addr & Stor & Outer & Keep & Qmsg).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S;injection S as <-.
pose proof(Yn _ _ _ _ _ _ Site R)as At.
destruct(YcVN Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last).
pose proof(Yn _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:Y8(memory en)msg 152=Y8(memory s)ev 168).
{ unfold Y8;rewrite Mem;unfold Yj in Addr;rewrite Addr;reflexivity. }
assert(B:Y8(memory en)msg 160=Y8(memory s)ev 176).
{ unfold Y8;rewrite Mem;unfold Yj in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_ & Limit & Floor & _).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(YbN _ _ _ _ Reach),(YbN _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(exact(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:YpE en)by(exact(YeD input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
destruct(YTy en opened ev(n2w 1)msg hp fp msg frame Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Hend & Old & _).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f & top & _ & T & _ & Cl);rewrite Sp in T;injection T as <-;destruct Geo as(_ & Gap & _);lia. }
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child & -> & Fr & End & SeparatedRanges).
destruct(YbKK input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg D Reach K M
ltac:(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto)Ord(N.le_refl _)Room CodeRoom
ltac:(intros i[->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto])Open)
as(child2 & [= <-] & Active & (H1 & H2) & S1 & S2).
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40) (Ybo en msg 48)Open)as(other & Far & [= <-] & _ & _ & Ptr & _).
destruct(YbZs en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)
as(other & [= <-] & _ & _ & Buffer).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split;[exact Buffer|split]]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Stack & _).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(YsF _ _ _ _(strlit "evm_empty")Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal(@Yx _)Outer)Last)|]]]]].
split.
2:{ exists msg;split;[change(Yj(Yl ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(YiL(Yl ready)msg);rewrite AF;change(YiL opened msg).
apply(YalH site opened msg(w2n msg)Room(N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(YbN _ _ _ _ LocalOpen),(YbN _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal(@Yx _)AF)as Frozen;change(Yx ready=Yx opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_ & Bound);rewrite(YbD key _(Ybw key 10)_ Bound en opened _(proj1 Me)Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do & _ & By & _).
split.
{ apply(YeHm s opened bs pl rows n bo arr tx log builder rootmsg fence first hp Hp Hend Ix);try congruence.
- intros key[<-|[<-|[<-|[]]]];[exact(eq_trans Hend(eq_sym Hp))|apply Keys;now left|apply Keys;right;now left].
- intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|change(w2n hp<=scratchStart)in Limit;lia]. }
apply(YctK s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold Yo in H;rewrite Hp in H;injection H as <-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End QdAc.

Module QdAd.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QaE Qmh QbWP Qgg MessageFields QdX Qcj Qeg.
Import Qma.
Import Ql3 Qgf.
Import QbQ Qet.
Lemma YkLY {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:
reached root start Ymh s ->mapped s ->YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Yab s child ->Ya0 s child rec ->Yee s bs pl rows n bo arr tx log builder msg fence first ->YcZ s bs pl rows n bo arr tx log builder msg fence first child a b ->
YiE s(strlit "csnap"::Yfw) ->evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
exists en last out,reached root start(Yh guestFn_frame_start)en /\mapped en /\
Yab en child /\Ya0 en child rec /\(Yee en bs pl rows n bo arr tx log builder msg fence first /\YcZ en bs pl rows n bo arr tx log builder msg fence first child a b) /\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return out),last) /\Yx t=Yx last /\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap Buffer(Ev & Cur & Empty & Stack)Ix G Keys Run.
destruct(Yc6c root start s t rec ret Site M Cur Keys Run)as(en & last & out & R & Me & Gl & _ & _ & Keep & Body & End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(Outside:forall addr,w2n addr<w2n rec \/w2n child<=w2n addr ->memory en addr=memory s addr).
{ intros addr Where;apply Keep;intros(off & Size & ->);rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Header:forall off,off<=272 ->memory en(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros;apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(StackEn:Ya0 en child rec).
{ split;[unfold YD in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & sp & cap & fp & top & Base & Height & Cap & Rest);exists base,sp,cap,fp,top.
unfold Yj in *;rewrite !Header by lia;rewrite Gl;auto. }
assert(Buf:Yab en child).
{ apply(Yio s en child);[now rewrite Gl| |exact Buffer].
intros i I;apply Header;unfold Ymm in I;lia. }
exists en,last,out;split;[exact R|split;[exact Me|split;[exact Buf|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]]].
split.
{ apply(YQG s en bs pl rows n bo arr tx log builder msg fence first Ix).
- intros;now rewrite Gl.
- now rewrite(YbN _ _ _ _ R),(YbN _ _ _ _ Site).
- now rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site).
- intros addr Bound;apply Outside;left;lia. }
apply(YctK s en bs pl rows n bo arr tx log builder msg fence first child child a b G Fr).
- intros hp H;unfold Yo in *;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- rewrite(YbN _ _ _ _ R),(YbN _ _ _ _ Site);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros addr Hi;apply Outside;left;lia.
- unfold Y8;rewrite Header by lia;reflexivity.
- unfold Y8;rewrite Header by lia;reflexivity.
Qed.
End QdAd.

Module QdAe.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QPe QoB QkT.
Import QakS Qch9 QNK Qgf.
Import QdAc QdAd QbQ Qet.
Theorem YhQm input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybm s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->
Yee s bs pl rows n bo arr tx log builder rootmsg fence first ->YcZ s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists head last out child cr,reached Ybm s(Yh guestFn_frame_start)head /\
YG child /\Yab head child /\w2n child+280<=w2n ev /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
Yee head bs pl rows n bo arr tx log builder rootmsg fence first /\Yg2 head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b /\
evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yx t=Yx last /\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(YlW s -> YiL head(Y8(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run.
destruct(YhQl input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(en & opened & child & _ & _ & Open & Active & Fr & Bo & SeparatedRanges & _ & _ & (cr & Low & Gap & Stack) & (Io & Rows) & ready & endcall & rv & After & AF & Scalars & Resumed & Last & HighReady & cm & Ptr & Csep & Room & Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yix opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF(conj Stack Rows))as(St & Gr).
destruct(YkLY Ybm s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site After))Fr Low Gap(Yej opened ready child(f_equal(@Yx _)AF)Bo)St(YJR opened ready bs pl rows n bo arr tx log builder rootmsg fence first AF Io)Gr Scalars Resumed)as(head & last & out & R & Map & Bh & S & (Ihead & Gout) & Body & End & HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj Bh(conj SeparatedRanges(conj Low(conj Gap(conj Ihead(conj(conj S Gout)(conj Body(conj(eq_trans Last End)_)))))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:Y8(memory head)child 112=cm).
{ unfold Y8;rewrite HighHead.
- unfold Yj in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(YalH ready head cm(w2n child)Room ltac:(lia));[rewrite(YbN _ _ _ _ R),(YbN _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End QdAe.

Module QdAf.
Import QbSP.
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
Import Qua Qhn QvK Qh7 QGt Qnp Qpj ShaEffect RmdEffect QxL Qx4 QGH QeV Qd7 QAP QEh QFa QFI QtL Qap Ql5 QG QJ Qao Qaf QN QT QQ Qae Qad Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition omitted3 := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:
forallb(fun f=>YxO f || memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits:
forallb(fun r=>forallb(fun f=>YboY isW3
(Qhn.bodyof r)(rootS3 r)f(fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.

Local Lemma batch3_helper_cases f:isW3 f=true ->
YxO f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply YqT in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply YqT;exact Other.
- apply YqT in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->Yoh r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yql:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem YjbZ input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed3 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
YaYe ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv0 isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Y67 isW3 wreq3 spT3 _ statT scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)Yql(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _)
(YbDq r Batch)b be de dv s dst v At Raw Address Value).
- exact(Ycir r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YbEg r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YcCh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(YcG s t(strlit "sha256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(Ycit r scratchStart en Batch(proj1 Map)Yql
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(YcG s t(strlit "ripemd160")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(Ycis r scratchStart en Batch(proj1 Map)Yql
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(YbTn isW3(Qhn.bodyof r)en
(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QdAf.

Module QdAg.
Import QbSP.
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
Import Qhn Qua QY0 QvK Qh7 QzU QGt Qnp Qpj QAP QFa QFI QtL Qap QG QJ Qao Qaf QN QT QQ.

Open Scope N_scope.
Local Opaque evaluate.

Local Example batch1_call_check:
forallb(fun r=>YQd isW1
(Qhn.bodyof r)(rootS r)YxO)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check:
YQd isW3
(Qhn.bodyof b2R)b2S YxO=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable r:In r closed ->Yoh r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example Yql:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[b2S rootS].

Theorem YjbN input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
YaYe ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv0 isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y67 isW1 wreq1 spT _[]scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)Yql(N.le_refl _)Heap(Ya20 r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(Ya21 r Batch)).
- exact(Yciy r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW1(Qhn.bodyof r)en
(rootS r)YxO b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YciA r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(YcCh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.



Theorem Yjb5 input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site b2R args ->
QJ.entry_call caller b2R args(Qhn.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
YaYe ev a ->
YnE a caller(Qhn.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:Yoh b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller b2R args
(Qhn.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv0 isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qhn.bodyof b2R)en
[] [] (proj1 Map)Yql(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YbCx).
- exact(Yciu scratchStart en(proj1 Map)Yql(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW3(Qhn.bodyof b2R)en
b2S YxO b be p s f actual(proj1 Map)
batch4_call_check At Called Summary)as Standard.
pose proof(YBm caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(Yciv scratchStart en(proj1 Map)Yql(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YcCh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QdAg.

Module QdAh.
Import QbSP.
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
Import Qyq Qhn QvK Qh7 QGt Qnp Qpj QAP QFa QFI QtL Qap QbJJ QtW Qcr Qax Qaa QeV Qd7 QG QJ Qao Qaf QN QT QQ QaL Ql5 QbU Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:
forallb(YaE byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper f:=YxO f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:
forallb(fun r=>YQd isW1(Qhn.bodyof r)(rootS r)
signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->Yoh r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example Yql:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rootS].
Local Opaque Yi.

Theorem YjbT input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed2 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
YaYe ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv0 isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y67 isW1 wreq1 spT _ statT scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)Yql(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(YbDp r Batch)).
- exact(Ycip r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW1(Qhn.bodyof r)en(rootS r)
signature_helper b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YbEf r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(YcCh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(YEA s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(Yi5 de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qhn.bodyof r)en(Store de dv)u).
{ eapply Yn;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YgEZ caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YWe.
pose proof(Yciq r scratchStart en Batch(proj1 Map)Yql
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(Yeh _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaT _ _ division_without_bytes bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcG s t(strlit "keccak256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(Yij a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yij a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YcpC input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(Yij a(memory s a))Fits Own).
Qed.
End QdAh.

Module QdAi.
Import QbSP.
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
Import Q7o Qhn Qua QvK Qh7 QB1 Qb20 Qnp QAP QEh QFa QFI QlG QtL Qap QG QJ Qao Qaf QN QT Qaa QQ Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition pairing_helper f:=YxO f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:
forallb(fun r=>YQd isWB
(Qhn.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable r:In r closed5 ->Yoh r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yql:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.

Local Lemma entered_equivalent_operands {F}(s:state 64 F)f args body ls rt rewrite_arg:
QJ.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition inverse_summary {F}(s:state 64 F)args body ls rt a:Prop:=
code s=Yi -> QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
YnE a s body ls.

Theorem Yjcb input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed5 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
YaYe ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qhn.bodyof r)en p s ->
YJ p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YKP site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(Yb1d input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qhn.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(Ycv0 isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart
(Qhn.bodyof r)en[] [] (proj1 Map)Yql(N.le_refl _)Heap
(YbnK r Batch)Room(okH5 _ _)(sok5 _)(YbnJ)).
- exact(YbWh r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isWB(Qhn.bodyof r)en nSB
pairing_helper b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YaGg r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)),
(Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)),
(Ordinary(strlit "sha256")ltac:(cbn[map In];auto)),
(Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YcCh s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply Yn;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(Yb1g input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(YaGg r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydi s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QdAi.

Module Qc3h.
Import QbSP.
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
Import Q7H QhN Qhn Qyq Qua QY0 Q7o QdAf QdAg QdAh QdAi QaaP Qcsx QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition dispatch_cases:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked:
forallb(fun f=>memb f dispatch_cases)YaYa=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases f:Yoh f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold Yoh;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(YqT _ _(proj1(forallb_forall _ _)portable_cases_checked f In))as Cases.
unfold dispatch_cases in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev:Yme(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.

Theorem YjcJ input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args YgL ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
YaYe ev a ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(YgL,en)=(r,t) ->Yaf r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code input ctxt initial k Decls)as C0.
pose proof(YN _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)YgL en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(Yzm _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev)
as Preserve.
pose proof(Ybd5 en t r(Yij a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(Yn _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yam _ _(proj1 active_writer_table)YgL en
p s Code Preserve At));exact Active. }
pose proof(YN YgL en Code p s At)as Cs.
pose proof(Qcr.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YjbN input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YjbT input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(YjbZ input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(Yjb5 input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(Yjcb input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply Yn;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(Yb1n input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(Yjdg input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
End Qc3h.

Module QdAj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qam Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN Qc3h Qo6 Qap Qah Qce.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_cell_callee f:=Ya45 f ||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:YeM(Ylk Ya45)dispatch_cell_callee YjT=true.
Proof. vm_compute;reflexivity. Qed.
Import QbSP.
Theorem YjdD input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)YjT mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YG ev ->
scratchStart<=w2n a ->YaYe ev a ->
evaluate(YjT,mid)=(r,last) ->YaU r ->
memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:YdX YjT mid P YjT).
{ refine(YxF _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Yf6 _ Yanq p Q s t rr(YN _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YN _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+ destruct Enter as(vs & _ & L & _);rewrite Cs in L;apply(Same s t);[|exact H].
exact(Yanq _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+ apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(YgL,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args YgL ls rt)by(exists vs;auto).
split.
* pose proof(Yzm _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Yme(strlit "run_precompile")=true))as B.
rewrite(Yao _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
* rewrite(YjcJ input ctxt initial k p s args ls rt ev a rr t D
(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(YZQ a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End QdAj.

Module QdAk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN Qc3h Qo6 Qap Qah Qce.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qak QkT QY QdAj.
Local Opaque guestAst.
Import QbSP.
Theorem YjdJ input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YG ev ->
scratchStart<=w2n a ->YaYe ev a ->
Yj en ev 112=panSem.Word msg ->YiL en msg ->
evaluate(prologue,en)=(r,t) ->Yaf r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(YaJD en t ev msg r C Active Ptr Quiet Good Run)as[(_ & Same)|(mid & last & Prefix & Msg & Same & Dispatch & End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yaor en t ev msg r Active Ptr Run Good)as(Domain & _).
pose proof(YUX en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ya7(strlit "ev")112)(Seq Yug YjT):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Yug YjT)(YBV en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)YjT mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YjdD input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow || contradiction.
Qed.
End QdAk.

Module Qbz3.
Import QlO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QjC Qcp QT Qdd QcA Qax Qiq QbO QiB Qbi Qj5 QcS QQ Qdc Qat Qf9 QdW Qaf QJ QN QlF QLN QG Qjv Qae.

Open Scope N_scope.

Import Qao.
Import QZd QcL Qai Qaw Qbpr Qcf QdX QaE QbK QbF Qap QZ Qac QlK Qah QmT QcO QaQ Qau Qaa QY.
Import QmS QMG Qbrn QdAk QbSP QkT QcK QbA Qam.
Local Opaque evaluate Yi guestAst.
Import Qet QbQ Qel.
Theorem YeAU input ctxt s0 k head last child rec ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)head ->
mapped head -> Ya0 head child rec -> YG child -> w2n rec+104<=w2n child ->
YiL head(Y8(memory head)child 112) ->
evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->
Yab head child ->Yab last child.
Proof.
intros D Root M(Ev & Cur & Em & Placed)Fr Gap Quiet Run Buf.
apply(Yio head last child);[exact(Yaze(Yh guestFn_frame_start)head last _(proj1 M)eq_refl Run)| |exact Buf].
intros off Off;unfold Ymm in Off.
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(High:w2n child<=w2n(child+n2w off)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Away:Yen child rec(child+n2w off)%w).
{ split.
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(a:=(child+n2w off)%w)in *.
refine(proj2(YYN head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YD en child)by(change(YD(Yl en)child);now rewrite Frame).
set(msg:=QbA.Y8(memory head)child 112)in *.
assert(Ptr:Yj en child 112=panSem.Word msg).
{ change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact(QcK.Ybo head child 112). }
assert(Q:YiL en msg)by(change(YiL(Yl en)msg);now rewrite Frame).
refine(YjdJ input ctxt s0 k en child msg a r t D
(Yn _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
* exact(N.le_trans _ _ _(proj1 Fr)High).
* right;exists off;auto.
Qed.
End Qbz3.

Module QdAl.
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
Import QauF Qcbx QXH QaSC QaDT Qcby Q4v Qvg QHo QdAe QoH Qas QT Qkw Qb8 Qan QaK Qbg QaE Qgx QuH QaD Qbz3 Qb9R Qpb QdN QyH QQ QaQ Qbp Qab Qai Qbq QJ QaW Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_dispatch_buffer op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YE4 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (_ & Marks & _)Layout.
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeD0 s t op
Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(Ykm5 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y(Yaz op)r ev rec kb D Root
(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value & Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be en=be pre)by(rewrite B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Ar:child_arena en rec).
{ destruct Aen as(hp0 & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Fit & _).
pose proof(proj1(proj2 St))as(base & cap & top0 & _ & _ & T & Bound & _).
rewrite Sp in T;injection T as <-.
exists fp,sp;exact(conj Fp(conj Sp(conj Fit Bound))). }
assert(Geo:Yi9 ev rec[])by(split;[exact Fr|split;[exact Sep|intros word0 I0;inversion I0]]).
destruct(YhQm input ctxt s0 k en mid ev rec[]bs pl rows n bo arr tx log builder msg fence first a b
D Here(proj1(proj1 St))Aen Ar Geo
(lookup_handles_data pre en _ _ _ _ _ _ _ _ _ _ _ _ IxPre(eq_sym Data)Dom Byte)
(Yoe pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Data)Dom Byte New)Launch)
as(entry & last & out & c & cr & Start & Fc & Placed & _ & _ & Gap & _ & (Sc & _) & Body & Back & _ & Quiet).
pose proof(path_mapped _ _ _ _ Men Start)as Me.
pose proof(Yn _ _ _ _ _ _ Here Start)as Src.
pose proof(YdAT input ctxt s0 k entry last c cr out D Src Me Sc Fc Gap(Quiet Args)Body)as NewStack.
pose proof(YeAU input ctxt s0 k entry last c cr out D Src Me Sc Fc Gap(Quiet Args)Body Placed)as NewBuf.
exists c,cr;exact(conj Fc(conj Gap(YrU last mid c cr Back(conj NewStack NewBuf)))).
Qed.
End QdAl.

Module QdAm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QciV QagM QoH QT Qn9 QU Qap QWz QBF QLv QFp QatO QQ QaC QaY Qj6 QN Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Definition clear_empty:prog 64:=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Section Rejection.
Context {F:Type}(ev rec:word 64).
Local Abbreviation W:=(fun x:state 64 F=>Yik x ev rec).
Hypothesis Fr:YG ev.
Lemma Yh3E(x z:state 64 F):
mapped x ->W x ->evaluate(clear_empty,x)=(None,z) ->W z.
Proof.
intros Mx Q Run.
pose proof(Q)as Sx.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qav.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbI _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
refine(Ycg4 x(set_locals(locals x)u)ev rec Fr G D B _ Q).
intros addr Free;apply Keep;intros i In;apply Free;cbn[Yjf List.In]in *;tauto.
Qed.

Lemma YiUo(s t:state 64 F)p:
(p=Yyd \/p=YAF) ->mapped s ->W s ->evaluate(p,s)=(None,t) ->W t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck & _ & W1 & W2).
destruct(proj2 cr_shape)as(S1 & S2).
assert(Parts:exists q,p=Yas5(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|
exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q & -> & End).
unfold Yas5 in Run.
destruct(Ya3 _ _ _ _ Run)as(m1 & Push & Rest).
pose proof(Yr8 Yamw s m1 ev rec 1 None Ck M Fr Q Push Logic.I)as Q1.
pose proof(YP _ _ _ _ Push M)as M1.
destruct(YdH _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(Ya3 _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(Yh3E d m2 M1(YrU m1 d ev rec eq_refl Q1)Rc)as Q2.
pose proof(YP _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3 & St1 & Rest2).
rewrite S1 in St1.
pose proof(YaMD m2 m3 ev rec _ _ W1 Fr Q2 St1)as Q3.
refine(YrU u(YcP m1 u(strlit "empty"))ev rec eq_refl _).
destruct End as[->| ->].
- rewrite S2 in Rest2;exact(YaMD m3 u ev rec _ _ W2 Fr Q3 Rest2).
- destruct(Ya3 _ _ _ _ Rest2)as(m4 & St2 & IfR).
rewrite S2 in St2.
pose proof(YaMD m3 m4 ev rec _ _ W2 Fr Q3 St2)as Q4.
exact(YdkS m4 u ev rec
(YP _ _ _ _ St2(YP _ _ _ _ St1 M2))Fr Q4 IfR).
Qed.

Lemma YiUw(s t:state 64 F)p ex:
(p=Yyd \/p=YAF) ->mapped s ->W s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->W t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq Yamw q /\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];
unfold Yas5;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q & -> & Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso;exact(Yzt _(YmM 16)_ Safe m t ex(proj1(YP _ _ _ _ Push M))Rest).
- exact(Yr8 Yamw s t ev rec 1 _(proj1 cr_checks)M Fr Q Push eq_refl).
Qed.
End Rejection.
End QdAm.

Module QdAn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbwN QdAm Q8v Qafx QoH QaTK Qxq QT QU Qap QCD QBF QLv QFp QQu Qbr QQ Qbp Qab QJ Qac Qag QN Qj3 Qaw QcE.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Funds.
Context(f:decl 64) (h u last t:S) (ev:word 64).
Local Abbreviation body:=(Yh f).
Context(rec:word 64).
Hypotheses(M:mapped h) (Exit:Yl t=Yl last)
(Fr:YG ev) (Bu:Yik u ev rec) (Bad:~Yik t ev rec).
Lemma YhP4 m r pay:
(pay=cc_pay \/pay=Yum) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(None,m) ->evaluate(QCD.after_started,m)=(r,last) ->
YaU r ->YcnN f h u t ev r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybm en /\Yx en=Yx u /\
evaluate(Ybm,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\YDt u en).
{ exact(YbLI _ _ _ _ _ Pay(proj1 Mu)Site Run). }
destruct C as(en & flag & mid & Reach & En & Gen & Frame & Started & Addresses).
pose proof(YrU u en ev rec En Bu)as Ben.
pose proof(proj1(proj1 Ben))as A.
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y0r _ _ _ Key Tail)as(value & ->).
pose proof(QCD.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj(eq_trans Exit Frame)Addresses)))))).
- exfalso;apply Bad.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(Ya8c en mid ev rec flag Me Fr Ben Gen Fail)as(_ & Bmid).
exact(YrU last t ev rec(f_equal Yx Exit)
(Yr8 QCD.after_started m last ev rec 1 r started_tail_checked
(YP _ _ _ _ Run Mu)Fr(YrU mid m ev rec(f_equal Yx Frame)Bmid)Tail Flow)).
Qed.
Lemma YhP5 pay ex:
(pay=cc_pay \/pay=Yum) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
(forall en,reached body h Ybm en ->Y7 en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybm en /\Yx en=Yx u /\
evaluate(Ybm,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yl last=Yl mid).
{ destruct Pay as[->| ->];[exact(YbDP _ _ _ _ ex(proj1 Mu)Site Run)|exact(YboE _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en & mid & R & En & Gen & Frame).
apply Bad;exact(YrU mid t ev rec(f_equal Yx(eq_trans Exit Frame))
(Ycg5 en mid ev rec ex(path_mapped _ _ _ _ M R)Fr
(YrU u en ev rec En Bu)Gen)).
Qed.
Lemma buffer_suffix reject pay r:
(reject=Yyd \/reject=YAF) ->(pay=cc_pay \/pay=Yum) ->
let test:=If YyF reject pay in
falls_through test=true ->reached body h(Seq test QCD.after_started)u ->
evaluate(Seq test QCD.after_started,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached body h Ybm en ->Y7 en) ->YcnN f h u t ev r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.

pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaU r)by(destruct Flow as[(v & ->)|(ex & ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m & Test & Tail)|(_ & Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ exfalso;apply Bad;exact(YrU last t ev rec(f_equal Yx Exit)
(Yr8 QCD.after_started m last ev rec 1 r started_tail_checked
(YP _ _ _ _ Test Mu)Fr(YiUo ev rec Fr u m reject Reject Mu Bu Test)Tail Fl)).
+ exact(YhP4 m r pay Pay Mu Reach Test Tail Fl).
- pose proof(Yih test FT u last r Test)as Fall.
destruct Flow as[(v & ->)|(ex & ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ exfalso;apply Bad;exact(YrU last t ev rec(f_equal Yx Exit)
(YiUw ev rec Fr u last reject ex Reject Mu Bu Test)).
+ exfalso;exact(YhP5 pay ex Pay Mu Reach Test Arena).
Qed.
End Funds.
End QdAn.

Module QdAo.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdAn QbpD QbwN QXH Q1H QbPg Q8v QcJn QWp QSD Qtj Qcby QeD QKJ Qvg QHo QoH Qas Qxq QT Qfq Qb8 Qan Qap Qbu QaE Qgx QbQ QaD QaV QLv QFp QQu Qbr Qkl QaM QQ Qa6 Qai QJ QaW Qac Qag Qaa QN QG Qaz Qj3 QdZ Qaw.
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

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yj3a head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(op=241 \/op=242) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall pre u en mid val,
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbU target u(Yh f0)h) ->
Yx pre=Yx u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybm en ->YD en ev ->Yx en=Yx u ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YDt u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->YE4 mid) ->
YE4 t.
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre /\Yase head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YePl s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Yard h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L & Q).
exists ev,rec;exact(conj Fr(conj Gap(Yb2O s bs pl rows n bo arr tx log buf address msg fence first lo t ev rec LiveP))). }
destruct(Prefix pre None Run I)as(LiveP & Record & L & Q).
pose proof(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(Yik t ev rec))as[Tail|No].
{ exists ev,rec;auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaN _ _ _ _ A)as T.
destruct(evaluate(Ybm,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Launch:YcnN f0 h u t ev r).
{ pose proof(YrU pre u ev rec(eq_sym Data)(Yb2O s bs pl rows n bo arr tx log buf address msg fence first lo pre ev rec LiveP))as Bu.
destruct Kind as[E|E];rewrite E in Arenas.
- rewrite E in Cut,At;destruct call_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,call_tail_shape in At,Bind.
rewrite E;exact(buffer_suffix _ h u last t ev rec Mh Exit Fr Bu No YAF Yum r
(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Shape Arenas).
- rewrite E in Cut,At;destruct cc_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,cc_tail_shape in At,Bind.
rewrite E;exact(buffer_suffix _ h u last t ev rec Mh Exit Fr Bu No Yyd cc_pay r
(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Shape Arenas). }
destruct Launch as(en & mid & val & Eq & Reach & Act & E & Call & Back & Args).
exact(YapT mid t Back
(Push pre u en mid val Run(ex_intro _ target Path)Data Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End QdAo.

Module QdAp.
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
Import QaVl Q5W QVc QayA QakG QbjP QY QT Qa2 Qb8 QcK QcW QZ QafM QbF Qap Qko Qbg Qcc QaE QbQ QsY QQ QbS QiP QgB QyW QoL Qab Qkv QJ Qac Qag QiX Qj4 QN Qet QxG Qj3 Qad Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Ygzp(s t:S) (rec:word 64):Prop:=
exists entry final child cr msg out,
reached Ybm s(Yh guestFn_frame_start)entry /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yx t=Yx final /\
YD entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
YG child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
Yab entry child /\
Yj entry child 112=panSem.Word msg /\YxK entry child cr msg.

Theorem Yj2v(s t:S)ev rec tail root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yn5 s ev rec ->YbKd false s t ev rec ->
Yzd s ->
Ygzp s t rec.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0((Ev & Old & Emp0 & _) & _)Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len)Rows.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(Ya6T Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(unfold Ybd;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:YpE en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(YP _ _ _ _ Open Me)as Mo.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ya8B Ybm s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y09 en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(YTy en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YD entry child)by(unfold YD;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i & I & ->);rewrite Yq in H by lia;lia. }
pose proof(Ya6M en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:YxK entry child cr msg).
{
- split.
+ apply NNPP;intro Miss.
refine(Ybhn s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbD _ _(Ybw _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(YagO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3)Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5)Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(YtZ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YajI en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
destruct(YbZs en opened ev(n2w 1)msg _ Me
(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(c & _ & Ec & _ & B).
rewrite Act in Ec;injection Ec as <-.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj _(conj Ptr Q)))))))))).
refine(Yio opened entry child _ _ B).
- now rewrite Gentry.
- intros i I;unfold Yj;apply Above.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
unfold Ymm in I;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yj2w(pre en mid:S)ev rec tail root stack:
mapped en ->Y7 en ->Yx en=Yx pre ->
YG ev ->w2n rec+104<=w2n ev ->Yaw pre ev rec ->
YaK pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yn5 pre ev rec ->Yzd en ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Ygzp en mid rec.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(Yei pre en ev rec Data Stack)as St.
assert(L:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(Yj2v en mid ev rec tail root stack C Nest M Arena Fr Sep St L
(Yb7K false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.
End QdAp.

Module QbpU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaRX QakG QY QT Qel QZ QbF QmT Qap QaE QbQ QQ Qab Qai QJ QN QG Qet.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yc1c input ctxt s0 k lower s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->
Ybd s ->YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yj s ev 112=panSem.Word msg ->YxK s ev rec msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
Yab s ev ->
YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yab t ev.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run B.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(Ybh9 input ctxt s0 k lower s t ev rec ret msg D M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run)
as(A & C & _ & Keep).
refine(conj A(conj C(Yio s t ev
(Yaze(Yh guestFn_frame_start)s t _(proj1 Ms)eq_refl Run)_ B))).
intros off Off;unfold Ymm in Off.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(High:w2n ev<=w2n(ev+n2w off)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Away:Yen ev rec(ev+n2w off)%w).
{ split.
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Keep(ev+n2w off)%w ltac:(lia) (or_intror High) (or_intror(ex_intro _ off(conj Off eq_refl)))Away).
Qed.
End QbpU.

Module QdAq.
Import Qlj.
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
Import QaG0 QauF Qcbx QXH QaSC QaDT Q1H Q5W QbwM QaSB QdAo Qbrz QdAp QWp QarQ QbpU QSD QbpC Qtj Qa8B Qaw8 QayA Q4v QblJ QbTD QaIP Qvg QaMZ Quw QHo Qas QT Qb8 Qan QaK Qcc QaE Qgx QuH QaD QbK Qpb Qbr Qkl QQ QaQ Qbp Qab Qai Qcf QJ QaW Qac Qag Qaa QN QG Qet Qaz QdZ Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yj2U cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->YZz start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
(exists e c,Ya0 t e c) ->YE4 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (Target0 & Marks & _)
Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs Post.
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeD0 s t op
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(Yj3a s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X)Layout Init Seed Target SP Nib(YjS input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target & PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact E).
assert(Flow:YaU(@None(result 64)))by exact Logic.I.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaIG s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaQK s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YaJX s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaI4 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YaJY s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

pose proof(Yb5G s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as JointPre.
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ AtEn))as Clock.
assert(Aen:Y7 en).
{ refine(YvP input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yei pre en ev rec Same Stack)as St.
pose proof(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 X)))))as Log.

assert(PreChain:YaK pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables & Journal).
pose proof(YXZ s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:Yzd en).
{ refine(Y1b _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YWw h pre u ev(Yaz op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
destruct(Yj2w pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)
as(entry & final & child & cr & cm & out & SiteF & Body & Back & Ev & Cur & Fc & LowC & GapC & PlacedC & Ptr & Mode).
pose proof(Yn _ _ _ _ _ _ Here SiteF)as RootF.
destruct(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D RootF(or_introl eq_refl))as(empty & Empty).
pose proof(N.le_trans _ _ _ Clock(YaN _ _ _ _ SiteF))as TimeF.
rewrite Body in TimeF;cbn[snd]in TimeF.
destruct(Yc1c input ctxt s0 k lower entry final child cr out cm D M RootF(ex_intro _ empty Empty)
Ev Cur Fc GapC LowC Ptr Mode U P TimeF Body PlacedC)as(V & C0 & B).
destruct Post as(e & c & S0).
pose proof(YpM t mid e c(eq_sym(eq_trans(End value Ret)Out))S0)as S1.
pose proof S1 as(A1 & C1 & _).
unfold YD in V,A1;rewrite(f_equal snd Back:globals mid=globals final),V in A1;injection A1 as <-.
rewrite(f_equal snd Back:globals mid=globals final),C0 in C1;injection C1 as <-.
exists child,cr;exact(conj Fc(conj GapC(conj S1(Yej final mid child Back B)))).
Qed.
End QdAq.

Module Qc3i.
Import Qlj.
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
Import QDj Qqx QaJh QLy Q0F QbTE QbYE Qbxb QauF Qbxc Q1H QaeS QiF QWp QSD Qaxv QaE6 Q4v QKJ Qvg Q8y QaIQ QVK Qas QT Qke Qb8 Qan QaK QbF Qap QaE Qgx QuH QaD QaV Qpb QUu Qkl QaM QQ QaQ Qbp Qab Qai QcO Qcf QJ Qac Qag Qaa QN QG Qaz Qa7.
Import QeD.
Import Q5W QbS Qcc.
Import Qbr Qtj Qpa QcJv Qcbs QdZ.
Import QaDT QaSC.
Import QnJ QbTD Qcu3.
Import QHo QoH Qcby Qcbx QbQ Qet.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YekO(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Ycx bs tx msg fence first s ev ->
Yn5 s ev rec ->
(exists tail root stack,YaK s ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->
caller_path YiY(YBE second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->
reached(creation_body second)h Yby en ->YZf u en mid y r ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->
record_words s pre rec ->YzL s pre ev rec ->Yek bs tx msg fence first pre ->Q pre ->
evaluate(Yby,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Ybjj en mid ev bs tx msg fence first o ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
YE4 y.

Theorem Yigh cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
Ya9 start pl ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
YekO head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YE4 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields)Old
Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0 & Marks & _).
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeD0 s t op
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,Yh(Yaz op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(Yckb s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaU result ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(YjR s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.Ydg in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(YekS s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(YjS input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YO0 h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live & _).
pose proof(Yb5G s y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as Jy.
exists ev,rec;exact(conj Fr(conj Sep(conj(proj1(proj1(proj2(proj1(proj1 Live)))))(proj1(proj2 Live))))). }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
pose proof(Yb5G s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as J.
apply(YapT pre y Y);exists ev,rec;exact(conj Fr(conj Sep(conj(proj1(proj1(proj2(proj1(proj1 Live)))))(proj1(proj2 Live))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YjR s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.Ydg in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(YbXa s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E)
(YM9 _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qc3i.

Module Qc3j.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QDj QaVk QZi Q0F QeL Qke QCD Qbr Qer Qac.
Import QaB Qaa3 QaUD QbGU QFO QPb QPW QaEf QY Qqs QaJ QaF QbV Qak Qaim QQ QeV QgR Qqk QN Qajf Qa7.
Import Qcut QoH QagM QHo Qet.
Import QbF Qag Qap QaE QZ Qcf QWz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition buffer_tail(s t:S)ev:=forall rec,YG ev ->Yik s ev rec ->Yik t ev rec.
Lemma YbU6(s t:S)ev:Yl t=Yl s ->buffer_tail s t ev.
Proof. intros Eq rec _;exact(YrU s t ev rec(f_equal Yx Eq)). Qed.
Lemma YbbX(s t u:S)ev:buffer_tail s t ev ->buffer_tail t u ev ->buffer_tail s u ev.
Proof. intros A B rec Fr H;exact(B rec Fr(A rec Fr H)). Qed.
Lemma YeeI(s t:S)ev stmt fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->YaU r ->buffer_tail s t ev.
Proof.
intros Check M Run Flow rec Fr Live;exact(Yr8 stmt s t ev rec fuel r Check M Fr Live Run Flow).
Qed.

Lemma YjhM(s t:S)ev r:
mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) ->buffer_tail s t ev \/YaqI s t r.
Proof.
intros M Flow Run.
destruct(Ydae _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs s);exact M).
assert(Check:Yd9(effect_function YcE 1)YaBm=true)by(vm_compute;reflexivity).
assert(Fl:YaU r)by(destruct Flow as[(v & ->)|(v & ->)];[exact I|reflexivity]).
exact(YbbX s u t ev(YbU6 _ _ _ Eq)
(YbbX u last t ev(YeeI _ _ ev _ 1 _ Check Mu Rej Fl)
(YbU6 _ _ _ Exit))).
Qed.

Lemma YekP(u en mid t post last:S)ev r:
mapped en ->YaU r ->
YZf u en mid t r ->Yl mid=Yl last ->
buffer_tail post last ev ->buffer_tail post t ev.
Proof.
intros M Flow[(ex & _ & Run & Exit)|(val & w & Run & Tail & Exit)]E A.
- exact(YbbX post last t ev A(YbU6 _ _ _(eq_trans Exit E))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in *.
assert(Mv:mapped v)by exact(YP _ _ _ _ Run M).
exact(YbbX post last t ev A(YbbX last v t ev(YbU6 last v ev E)
(YbbX v w t ev(YeeI _ _ ev _ 1 _ started_tail_checked Mv Tail Flow)
(YbU6 _ _ _ Exit)))).
Qed.
Local Example collision_shape:nonce_tail true=
Seq(Yt5 184 "create_gas")(Seq Yo2 YHU).
Proof. reflexivity. Qed.

Local Example credit_safe:evm_free Yeu Yo2=true.
Proof. vm_compute;reflexivity. Qed.


Lemma Yh6e(s t:S)ev:
evaluate(Yt5 184 "create_gas",s)=(None,t) ->buffer_tail s t ev.
Proof.
intros Run rec Fr X.
pose proof(proj1(proj1 X))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj2(Ybi _ _ _ _ Run))as Gl.
pose proof Run as E;unfold Yt5 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s(Op asm.Add[Ya7(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq[184] (Yfl(strlit "ev")184)
(Op asm.Add[Ya7(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr v eq_refl Ev A V)
as(i & scalar & [<-|[]] & -> & ->).
pose proof(proj2(proj2(YbE _ _ _ _ _ _ A V Run)))as Keep.

destruct X as((V0 & C & B0 & Stack) & Ix).
assert(Cells:forall j,List.In j[8;16;232] ->Yj t ev j=Yj s ev j).
{ intros j J;unfold Yj;apply Keep;intro Eq;apply Ydg in Eq;cbn[List.In]in J;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(Yio s t ev);[now rewrite Gl| |exact Ix].
intros j J;unfold Yj;apply Keep;intro Eq;apply Ydg in Eq;
unfold Ymm in J;change(dimword 64)with 18446744073709551616 in *;intuition lia.
Qed.
Theorem Yh6d(s t:S)ev r:
mapped s ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->buffer_tail s t ev.
Proof.
intros M Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Yt5 184 "create_gas",s)=(None,u) /\
evaluate(Yo2,u)=(None,v) /\evaluate(YHU,v)=(r,t)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(YaB(Yt5 184 "create_gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB Yo2 _ _ _ _ eq_refl Rest)as(w & B & C);exists u,w;auto.
- destruct(YEM(Yt5 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM _ _ u t ex(proj1(YP _ _ _ _ A M))credit_safe Rest)as(w & B & C);exists u,w;auto. }
destruct Split as(u & v & A & B & C).
pose proof(YP _ _ _ _ A M)as Mu.

refine(YbbX s u t ev(Yh6e _ _ ev A)(YbbX u v t ev _ _)).
- intros rec Fr X;exact(YdkS u v ev rec Mu Fr X B).
- refine(YeeI v t ev _ 2 _ reject_push_effect(YP _ _ _ _ B Mu)C _).
destruct Flow as[(val & ->)|(ex & ->)];[exact I|reflexivity].
Qed.
End Qc3j.

Module QdAr.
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
Import Qa5x QPY QZi Qbum QRK QaXW QWp QaEJ QPW Qvg Qas QY QU Qap QWz QaD QQ QgR Qab QJ Qac Qaa QaR QN.
Import QaKI Qtj Qckd QbeP QbTC.
Import QaEf QbGU.
Import QagM Qcke Qc3j.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Theorem Ykre start kb post last ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Yegq s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v /\buffer_tail v last ev) \/
Yegs s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v & final & At & Key & L & Lv & Cv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ybr3 ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
split;[exact L|].
refine(YbbX v final last ev _(YbU6 _ _ _ Exit)).
intros c F0 S0;refine(Ycg4 v final ev c F0 G D B _ S0).
intros x Free;apply W;intros j J;apply Free;cbn[Yjf List.In]in *;tauto.
- right;exists u,stop.
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(YPc post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(YWA start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Yaf0 v u ev Fr Move)Lv)as StoredU.
assert(Cu:Cat u).
{ exact(YbNJ head v u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(path_mapped _ _ _ _ M At)Cv(Yaf0 v u ev Fr Move)ltac:(now rewrite(proj1 Move))). }
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Cu(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End)))))))))).
+ unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QdAr.

Module QdAs.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QGw QIQ QZi QbrM Qaht QazL QE0 QFO Qcbq Qcbr QPb QWp QbKf QeD Qb9 Qvg Q8y Qas QY QT QU Qb8 Qan QaK QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qag Qaa QaR QN QkW QdY QG Qaz.
Import Qtj Qpa Qckf Qc21 QcjQ QdZ.
Import QnJ Qcva.
Import QFC QVd QbQ QbA.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition YhP3(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=
exists u after stop addr,Yab after ev /\Cat after /\ Ys1 bs pl rows n bo arr tx log builder msg fence first after /\
Live ev rec(ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,YZ after bs tx msg fence first owns /\owns ca 24) /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Yaw after ev rec /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
YmC u after bs tx msg fence first /\
Ya after(strlit "contract_address")ca /\Ya after(strlit "sender_address")addr /\
Ycv bs tx msg fence first after addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem Ykq5 input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
YegA s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n YF<=w2n pl ->
w2n bo+72<=w2n fence ->
exists hit,YhP3 start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Stored & Ce & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End)L0 PL OutLog BA FL Nib OriginHead SP FB.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(YfAC s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead Ce)
as(u & t & v & Cu & At & A & KeyU & Lu & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(Ydbd s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT & Step).
destruct(Ybw0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(YeA u t after bs tx msg fence first Keep
(Ya1 t after _ _ _ _ _ E))as Pres.
assert(Commit:Cat t /\Yqj u t bs tx msg).
{ refine(Ydc7 input ctxt s0 k head u t bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address addr v
D M0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At))Cu _ PL Before After OutLog BA FL Order KeyU A Edit).
destruct StoredU as(_ & _ & items & _ & _ & _ & _ & _ & _ & (prior & (rn & State) & Fl)).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl]. }
destruct Commit as(Ct & Reads).
exists hit,u,after,stop,addr;split.
{ destruct(proj1(proj2 Lu))as(ptr & Name & Base & Len & Fit).
exists ptr;split.
- rewrite(f_equal globals E:globals after=globals t).
rewrite(Y93 u t guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ M At)) (or_intror(or_intror eq_refl))Edit
(strlit "frame_mem_ptr")ltac:(cbn[frame_keys List.map List.In];auto 8));exact Name.
- assert(KeepFields:forall i,i<=40 ->Y8(memory after)ev i=Y8(memory u)ev i).
{ intros i Small;unfold Y8;rewrite(f_equal memory E:memory after=memory t),High;[reflexivity|].
destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !KeepFields by lia;exact(conj Base(conj Len Fit)). }
split.
{ exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit t after E Ct). }
split.
{ exact(Y1Q bs pl rows n bo arr tx log builder msg fence first t after E
(Ygsh s u t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Gap Lu Tables St High(proj1(proj1(proj2 Ct)))Reads)). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeb t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yei t after ev rec Data St)|].
split;[exact(YiR start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y5P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QPb.Yk5(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _(proj2(Ygl t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgF u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End QdAs.

Module Qc3k.
Import Qcs Qdj.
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
Import QaUD QbGX Qbun Qa5y Qbrw Q0F QbDv Qbrx QhC Qbum QbeP QblI QbrM QbGY QbKv Qbry QbpT Qbxa Qaht Q5W QFO QbKw QbjQ QeD QaEJ Qvg Qas QY QT QU Qau Qia Qb8 Qqa Qan QaK QZ QbF Qap Qcc QaE Qgx QaD QaV QawO QbY Qbr QQ Qa6 QbS Qbp Qab Qai QcO QJ Qac Qaa QN QdY QG Qaz Qjp.
Import Qtj Qckb Qckc QcJw Qcu7 Qckd Qcke Qcu8 Qcu9 Qckf QcJx QbTC Qah QbM Qew QdZ.
Import QnJ Qcva Qcj8 QbGU Qcut QcJy.
Import QHo QoH Qcby Qcbx QbQ Qet.
Import Qc3i QdAr Qc3j QdAs.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yelm(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YaqG y r stop o ->reached(creation_body second)h(nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaw after ev rec ->
Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->
Ya after(strlit "contract_address")ca ->Yb4 after bs tx msg fence first ca ->
Yn5 after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaK after ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
Yab after ev ->Q after ->YmK s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first after ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->
YE4 y.

Theorem YifM head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n YF<=w2n pl ->
w2n bo+72<=w2n fence ->Yelm head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YekO head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YekO.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail & root & stack & Chain & Nest)Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(Ycj9 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YelJ s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(YjhM _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
refine((YekP u en mid y _ last ev r Me F Out Exit Reject)rec Fr(Yb2O s bs pl rows n bo arr tx log buf address msg fence first lo _ ev rec LivePost)).
- pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YaT9 h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(Yc7 prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YaZc h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(YaUo h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated & Safe).
pose proof(YeVM s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(YeVQ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(Ykre s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & TailR)|Deploy].
{ assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
refine((YekP u en mid y v last ev r Me F Out Exit TailR)rec Fr(Yb2O s bs pl rows n bo arr tx log buf address msg fence first lo v ev rec Lv)). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(YeVN s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YeVO s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YeVP s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(Ykq5 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site(Yn _ _ _ _ _ _ LocalHit(Yn _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)
as(hit & entry & after & stop & sender & Ba & Gaft & ReadA & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
exact(
(YekP u en mid y after last ev r Me F Out Exit
(YbbX after stop last ev(Yh6d after stop ev o Ma Flow RunA)
(YbU6 _ _ _ Final)))rec Fr(conj(proj1 St)Ba)). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(YaUi prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(Ya3p _ _ _ _ _ _ _ Out Body(eq_trans Exit Final))
(Yn _ _ _ _ _ _ At0(Yn _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Ba Stored Step ReadA Gaft).
+ intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YQE _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(YaUv _ _ _(proj1 Me)_ _ Caller).
* unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(Yo4 s after ev rec _ _(proj2(proj2 Chain)) (proj1(Ypi _ _ _ _ _ Nest))_).
intros q0([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End Qc3k.

Module Qc3l.
Import Qcs Qdj.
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
Import QaVn QbwO QbKu QbGZ QbDw QSX Qa8s QbwW QE0 Q8y Qgg Qbg QFC QBe QaW Qag QmP QkW Qbl.
Import Qcka QcJu Qtj Qpa QdZ.
Import QaUD QbGX Qbun Qa5y Qbrw Q0F QbDv Qbrx QhC Qbum QbeP QblI QbrM QbGY QbKv Qbry QbpT Qbxa Qaht Q5W QFO QbKw QbjQ QeD QaEJ Qvg Qas QY QT QU Qau Qia Qb8 Qqa Qan QaK QZ QbF Qap Qcc QaE Qgx QaD QaV QawO QbY Qbr QQ Qa6 QbS Qbp Qab Qai QcO QJ Qac Qaa QN QdY QG Qaz Qjp.
Import QnJ QcJz Qb39 QaSB Qcf.
Import QHo QoH Qcby Qcbx QbQ Qet.
Import Qc3k.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yelb(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall(a z last:S)ev rec ca sender sp m v,
reached Yz s YfJ z /\evaluate(YfJ,z)=(Some(panSem.Return v),last) /\
mapped z /\YG ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
Ybd z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
YiE z(strlit "csnap"::Yfw) /\Ya z(strlit "child_mark")sp /\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca /\
Yj z m 16=panSem.Word sender /\Yj z m 32=panSem.Word ca /\
Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Ycv bs tx msg fence first z sender /\Yb4 z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\Yaw a ev rec /\Yaw z ev rec /\
Yn5 a ev rec /\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaK a ev rec tail /\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yj z m 152=Yj z ev 168 ->Yj z m 160=Yj z ev 176 ->
(exists e c,Ya0 last e c) ->
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->
YE4 last.

Theorem Yihn head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n YF<=w2n pl ->
w2n bo+72<=w2n fence ->
(exists e c,Ya0 t e c) ->
Yelb head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yelm head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold Yelm.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain PlacedA Stored Step Ra Ga.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(YbW6 a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(YafB a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YaNj en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Ybl0 input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(Ycog input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz & Dz).
pose proof(YewL head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz & Replay).
destruct(YeK a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ybfm a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
pose proof(Yf4C a z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec
Ra(proj1(proj1 Stack)) (proj1 Tz)Ready Fr Lo Gap Hi(proj1(proj1(proj2 Gz)))Replay)as Rz.
destruct(YaAu en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
apply(YapT z y E).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Ready)_))).
refine(Yio a z ev _ _ PlacedA).
- rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros i I;unfold Yj;apply Hi;unfold Ymm in I.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YapT last y(eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key Yfw ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold Yj;rewrite(Hi(ev+n2w 168)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold Yj;rewrite(Hi(ev+n2w 176)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];[|congruence].
destruct Post as(e & c & S0).
exists e,c;exact(YpM t last e c(eq_sym(eq_trans(End w Ret)(eq_trans Back Exit)))S0). }
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgF a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yiz a en bs tx msg fence first owns R(YbN _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qc3l.

Module QdAt.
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
Import QIQ QbTo Qb3M QSu QbYF QaDC QSv Qa09 QazL Qf3 Q1H QvN QyV QaRb Qb9 Qamx QbpI QDP Qah QiP QcO Qac Qad Qaw.
Import QhC QaVn QbwO QbKu QbGZ QbDw QSX Qa8s QbwW Qaht QE0 Q5W QeD Qvg Q8y Qas QY Qgg QT QU Qb8 Qan QaK QZ QbF Qap Qbg Qcc QFC QaD QQ Qa6 QbS Qab Qai QBe QJ QaW Qag Qaa QmP QN QkW QdY QG Qaz Qbl.
Import Qaj QV3 Qtj Qa8B QcJt QdZ Qni QbM.
Import QcJA Qc22 Qb39 Qc23 QcJo QbPf QaRX QakG Qpa QbDp QdL QaE QsB QcK QbA QbK.
Import QHo QoH Qcby Qcbx QbQ Qet.
Import Qc3l QafM QbpU.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yi.
Theorem YigT head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
reached QG.entry_call boot main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->w2n YF<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yce s ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 boot pl ->YZz boot pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yelb head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent & pr & _ & _ & _ & E0 & _)L0 PL Out BA FL Nib Input FP FB.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaN _ _ _ _ Dispatch))as Time.
unfold Yelb.
intros a z last ev rec ca sender sp m v(Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior)AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YaAy Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:YmC z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Mode:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D Root(or_introl eq_refl))as Emp.
destruct(YbZs op opened ev(n2w 2)m _ Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(rewrite Ge;exact Ez)ltac:(exists rec;rewrite Ge;exact Cz)Tag Msg Open)as(ch & [= <-] & _ & _ & B).
assert(Bentry:Yab entry child).
{ refine(Yio opened entry child _ _ B).
- now rewrite G.
- intros i I;unfold Yj;apply Other;intros(j & SmallJ & OffEq);apply(f_equal w2n)in OffEq.
destruct Fc as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
unfold Ymm in I;rewrite !Yq in OffEq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yc1c input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call Bentry)
as(Ef & Cf & Bfinal).
destruct Post as(e & c & S0).
pose proof S0 as(A1 & C1 & _).
unfold YD in Ef,A1;rewrite(f_equal snd End:globals last=globals final),Ef in A1;injection A1 as <-.
rewrite(f_equal snd End:globals last=globals final),Cf in C1;injection C1 as <-.
exists child,cr;exact(conj Fc(conj Gap(conj S0(Yej final last child End Bfinal)))).
Qed.
End QdAt.

Module QdAu.
Import Qlj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qqx QauF QaDT QiF Qtj Qa8B QdAl Q4v Qa8r Qvg Q8y QHo QT Qau Qan QaK Qa1 Qbj Qca QaE QbQ Qc6 QaD Qpb QbE Qa5 QQ QaQ Qa6 Qcy Qai QJ Qaa QN QG Qaz QdZ.
Import Qak Qac.
Import QdAq QaIM Q1H QaSB QdA Qku Qpa.
Import QdAt Qc3l Qc3k Qc3i QcO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).

Lemma Yjpk input ctxt s0 k lower sys cut x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->mapped head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
Yah bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->YZz start pl ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yq7 head cut ->
QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Yek bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
YRD start y ->
YSr(dec_clock x)y ->
forall e,YD y e ->Yab y e.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Bank
(pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End).
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
destruct(YeF x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _(Ycf head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:Yut start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev & rec & tail & root & stack & (St & _) & _).
pose proof(Yn _ _ _ _ _ _ Iter Site)as Hit.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Sub.
pose proof(YoT _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)as J.
pose proof(YiR _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n YF<=w2n bs)by lia.
enough(Live:YE4 u).
{ destruct(YapT u y End Live)as(c & rec0 & _ & _ & ((E & _) & Buf)).
intros e A;unfold YD in E,A;rewrite E in A;injection A as <-;exact Buf. }
refine(Yigh cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J
(Y56 msg tx x en eq_refl(proj1(proj2 G))) (YmY bs tx msg fence first x en eq_refl Ready)
L H SP PL ltac:(lia)ltac:(lia)BA Bo Nib
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)_).
refine(YifM head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(YjS input ctxt s0 k sys _ head D Sys Path)SP Bo _).
refine(Yihn head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(YjS input ctxt s0 k sys _ head D Sys Path)SP Bo
(ex_intro _ ev(ex_intro _ rec(YpM y u ev rec(eq_sym End)St)))_).
refine(YigT head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib Input Pl Bo).
destruct J as(_ & (c & r & a & d & Fr & Lo & Gap & Stack & _) & _).
exists c,r;auto. }
2:{
destruct Bank as(ev & rec & tail & root & stack & (St & _) & _).
pose proof(Yj2U cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Paid Fetch Call After B
(YoT _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)
(Y56 msg tx x en eq_refl(proj1(proj2 G))) (YmY bs tx msg fence first x en eq_refl Ready)
(YiR _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)
SP eq_refl PL O BA Low Nib Input Pl Bo
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)
(ex_intro _ ev(ex_intro _ rec(YpM y u ev rec(eq_sym End)St))))as New.
destruct(YapT u y End New)as(c & rec0 & _ & _ & ((E & _) & Buf)).
intros e A;unfold YD in E,A;rewrite E in A;injection A as <-;exact Buf. }
pose proof(YapT u y End(quiet_dispatch_buffer(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B
(YoT _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)
(Y56 msg tx x en eq_refl(proj1(proj2 G))) (YmY bs tx msg fence first x en eq_refl Ready)
(YiR _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)))as(c & rec & _ & _ & ((E & _) & Buf)).
intros e A;unfold YD in E,A;rewrite E in A;injection A as <-;exact Buf.
Qed.
End Switch.
End QdAu.

Module Qc3m.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QOF Qku QasW QatA QaGf Qa9P QY Qia Qf7 Qcc QaE QajJ QbS Qt3 Q96 QTj QeX Qbh Qjp.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.

Import QCC Qkc Qb8 QyZ QZ Qgw.

Import Qap Qa8C QWo QQ QG Qai QdC Qp2.

Lemma YggV(start t:S)lower child rec:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
YG child ->w2n rec+104<=w2n child ->
YaH5 start t rec ->Ya7X t child rec ->
Yaw t child rec.
Proof.
intros M Base U P Cut Fr Gap Origin(Stack & Bank & _).
split;[exact Stack|split;[exact Bank|]].
destruct Stack as(E & R & _ & base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Floor & Fit & _).
destruct Bank as(b & n & old & _ & _ & Old & Bound & _).
rewrite T in Old;injection Old as <-.
exists child,rec;split;[exact E|split;[exact R|split;[exact Fr|split;[lia|split;[exact Gap|right]]]]].
destruct(Ya6w QG.entry_call start lower(lower+1)ltac:(lia)U P)as(U1 & P1).
exact(YerI start t lower rec M Base U1 P1 Cut Origin).
Qed.
End Qc3m.

Module QdAv.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QOF Qku QasW QatA QaGf Qa9P QY Qia Qf7 Qcc QaE QajJ QbS Qt3 Q96 QTj QeX Qbh Qjp.
Import Qa8C Qc3m QG Qai QQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.

Import QCC Qkc Qb8 QyZ QZ Qgw.

Lemma Yjpj(start s t:S)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
YRD start s ->clock t<=clock s ->
(forall ev rec tail,YaK s ev rec tail ->YlF s t ev rec /\
(YD t ev ->Yaw t ev rec) /\
(~YD t ev ->forall base stack older,nested_frames base stack((ev,rec)::older) ->YaJa(memory t)ev rec older=true)) ->
(forall e,YD s e ->~YD t e ->
forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YaH5 start t r /\
(forall c,YD t c ->Ya7X t c r)) ->
YRD start t.
Proof.
intros M Base U P Cut(ev & rec & tail & root & stack & Live & N & Spill & Launch & Banks)T Outcome Origin.
destruct(proj1 Live)as(E & R & _).
assert(C:YaK s ev rec tail)by exact(conj E(conj R Spill)).
destruct(Outcome ev rec tail C)as((Obs & _ & Route) & Active & Extra).
destruct(YTB start s t root stack ev rec tail N Spill Launch T Obs)as(Sp & La).
destruct(YaJ _ _ _ N)as((_ & Gap & _) & _).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YaP2 s t root stack ev rec tail N);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
destruct Route as[(Et & Ct & _)|(child & fresh & kind & m & Et & Ct & Fr & Sep & Below & NZ & Link & _)].
- exists ev,rec,tail,root,stack;exact(conj(Active Et)(conj N(conj Sp(conj La Old)))).
- assert(Diff:~YD t ev).
{ unfold YD in *;intro A;rewrite Et in A;injection A as <-;lia. }
pose proof(Extra Diff root stack tail N)as Parked.
destruct(Origin ev E Diff fresh Ct)as(New & Ready).
exists child,fresh,((ev,rec)::tail),root,(fresh::stack).
refine(conj(YggV start t lower child fresh M Base U P Cut Fr Sep New(Ready child Et))(conj(allocated_child root stack ev rec tail child fresh N Fr Below Sep)
(conj(spill_child t child fresh ev rec kind m _ NZ Link Sp)(conj _ _)))).
+ destruct Link as(_ & Prev & Kind & _).
exact(launch_child start t root fresh rec kind stack Prev Kind NZ New La).
+ cbn[parked_banks];rewrite Parked,Old;reflexivity.
Qed.
End QdAv.

Module Qcvh.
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
Import QuN Qj2 QLx QVS Qa8p Qas QI4 QT Qke QgZ Qjf Qan Qga QaK Qm4 QaV8 Qhk QaV Qsg Qp1 QQ QbZ QbS Qbp Qab Qai QaH QCW QJ QiU Qaa QN QkW QG Qay QgS Que Qae.
Open Scope N_scope.
Import ListNotations.

Import QqG Qcu Qax QbO QfC Qf1 QaS.

Lemma Yeo1 {F}(s t:state 64 F):
mapped s ->evaluate(Yz,s)=(None,t) ->
forall low,YaG low(globals s) ->YaG low(globals t).
Proof.
intros M Run low A.
refine(YWE Yz s t low None(proj1 M)_ _ _ A Run Logic.I);
vm_compute;reflexivity.
Qed.
End Qcvh.

Module Qc3n.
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
Import Qkh Qcvh Qgw Qfq QeJ QaK QZ Qap Qf7 QQ QbS Qbp QqM Qt3 Qjz Q96 QeX QjA QN Qaq Qad QnQ.
Import QaS.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Theorem Yggz {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:
memaddrs t=memaddrs s ->(forall low,YaG low(globals s) ->YaG low(globals t)) ->
nested_frames root stack((ev,rec)::tail) ->Yo s hp ->
xinv ev rec tail l s ->Ycn s bs tx msg fence first((ev,rec)::tail) ->
YeG s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yef s p b len ->
forall x,YA b len x ->memory t x=memory s x) ->
parked_packets s tail ->YdV s t ev rec ->
(forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
YtC t ev rec tail /\parked_packets t tail /\
Ycn t bs tx msg fence first((ev,rec)::tail).
Proof.
intros D Mono N Hp(Stack & Pack & _) (owns & R & Own)Pass Heap Park Obs Hot.
pose proof Pack as(Act & Tl & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(High:forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
{ intros x H;apply Obs;split;[now right|intro E;rewrite E in H;rewrite Yq in H by(pose proof(w2n_lt ev);lia);lia]. }
assert(Keep:forall p r,List.In(p,r)((ev,rec)::tail) ->forall x,YdW s p x ->memory t x=memory s x).
{ intros p r I x Cell.
assert(Full:Ycp s p r)by exact(YccB s ev rec tail Act Tl p r I).
assert(Pr:YG p).
{ destruct I as[E|I];[injection E as <- <-;exact Fr|exact(proj2(Ylf _ _ _ _ _ N p r I))]. }
destruct(YaXP s p r hp(Yev s p r Full)Hp Pr x Cell)as[H|H].
- destruct(YIC s p r hp x(Yev s p r Full)Pr Hp Cell H)as(b & len & Seg & C).
exact(Heap p r I b len Seg x C).
- destruct I as[E|I].
+ injection E as <- <-;apply Hot;[exact Cell|pose proof(Ycz s ev rec Stack);lia].
+ destruct(Ylf _ _ _ _ _ N p r I)as(A & _);apply High;lia. }
split.
-
exact(YQP s t root stack ev rec tail hp N Pack Hp D Mono
(Keep ev rec(or_introl eq_refl))High(fun p r b len I=>Heap p r(or_intror I)b len)).
- split;[exact(YbvQ s t root stack ev rec tail N Tl Park High)|].
destruct(Pass owns R)as(more & T & Add).
exists more;split;[exact T|].
intros p r I b len Seg.
pose proof(Ya8f s t p r b len(YccB s ev rec tail Act Tl p r I)(Keep p r I)Seg)as Old.
destruct(Own p r I b len Old)as(O & B);exact(conj(Add b len O)B).
Qed.
End Qc3n.

Module QdAw.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QaDB Qax2 Qb4a Qas Qgw Qp7 QatP QZ QbS QqM Qt3 QnQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.
Section Family.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Frozen:=(fun x t p=>packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(F:=HostMemory.HostMemory)).
Local Abbreviation Family:=(fun t frames=>YYQ t frames bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma Yjpv(s t:S)ev rec tail root stack:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->
YdV s t ev rec ->
(forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->Frozen s t p) ->
Family t((ev,rec)::tail).
Proof.
intros N(Act & Tl & _)Obs Hot FrozenAll p r I.
destruct(FrozenAll p r I)as(prior & St & Fl & Apart).
exists prior;split;[exact St|split;[exact Fl|]].
intros h q P Q Reg b len d k Alloc.
refine(Apart h q P Q Reg b len d k _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct I as[Pair|I].
- injection Pair as <- <-;exact(Y6a s t ev rec Fr Act Hot b len Alloc).
- destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fp).
refine(YZX s t ev p r _ Fp Above(Tl p r I)b len Alloc).
intros x H;apply Obs;split;[now right|intro Eq;subst x].
rewrite Yq in H by(pose proof(w2n_lt ev);lia);lia.
Qed.



End Family.
End QdAw.

Module QcJK.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QaDB Qax2 Qb4a Qas Qgw Qp7 QatP QZ QbS QqM Qt3 QnQ.
Import Qc3n QdAw Qa8A Qa0a Qcvh Qkh Qa8r Qpx QTj Qku Qcc Qdi QaK Qf7 QeX Qaq QQ QN QjA QaE Qac QeJ QaS Qad Qbp Qa1.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.
Section Family.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Frozen:=(fun x t p=>packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(F:=HostMemory.HostMemory)).
Local Abbreviation Family:=(fun t frames=>YYQ t frames bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).


Definition YdDa(s t:S)ev(rec:word 64)tail :=
YeG s t bs tx msg fence first /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yef s p b len ->
forall x,YA b len x ->memory t x=memory s x) /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->Frozen s t p).

Theorem launch_step(start s t:S)hp:
mapped s ->Yo s hp ->YuN start s bs tx msg fence first ->
YSr(dec_clock s)t -> YcVM s t ->YRD start t ->
(forall ev,YD s ev ->~YD t ev ->forall c r,YD t c ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->Ycp t c r /\Yb5C t c r) ->
(forall ev rec tail,YaK s ev rec tail ->YdDa s t ev rec tail) ->
YuN start t bs tx msg fence first /\
forall c r frames,YaK t c r frames ->Family t frames.
Proof.
intros M Hp((Bank & X) & Res) (pc & op & u & _ & _ & _ & _ & Site & Call & End) (Order & Hist)BankT Child Writes.
destruct Bank as(ev & rec & tail & root & stack & Live & N & Spill & _).
destruct(proj1 Live)as(E & R & _).
assert(C:YaK s ev rec tail)by exact(conj E(conj R Spill)).
destruct(X ev rec tail C)as((l & Inv) & Park).
destruct(Hist ev rec tail C)as(Meter & Place & Hot & Empty).
destruct(Writes ev rec tail C)as(Pass & Heap & Rows).
pose proof(proj1 Meter)as Obs.
assert(D:memaddrs t=memaddrs s).
{ change(memaddrs(Yl t)=memaddrs s);rewrite End;exact(proj1(evaluate_invariants _ _ _ _ Call)). }
assert(Mono:forall low,YaG low(globals s) ->YaG low(globals t)).
{ intros low A;change(YaG low(globals(Yl t)));rewrite End.
exact(Yeo1(Qca.Ybj(Ya2(dec_clock s))pc)u M Call low A). }
destruct(Yggz s t root stack ev rec tail l bs tx msg fence first hp D Mono N Hp Inv
(Res ev rec tail C)Pass Heap Park Obs Hot)as(Pack & Away & Held).
destruct(Yjp3 start s t ev rec tail root stack bs tx msg fence first C N Meter BankT
Order Pack Away Held(proj1 Place) (fun Ne=>conj(Empty Ne)(Child ev E Ne)))as(Full & Shape).
split;[exact Full|].
pose proof(Yjpv bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec tail root stack
N(proj1(proj2 Inv))Obs Hot Rows)as All.
intros c r frames Chain;destruct(Shape c r frames Chain)as[-> | ->];[|exact All].
intros p q I;exact(All p q(or_intror I)).
Qed.
End Family.
End QcJK.

Module QK8.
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
Import QdV QaA Qf8 QaUw Qa5t Qtj Qbh6 Qb9 Qpa QbeA QaV5 Qas QY QT QU QlY Qp7 QaD QQ Qa6 Qsk Qac Qh5 QN Qar Qaz QHF QaO Qad Qbm QaT Qcd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import Qae Qaq QaR.

 
Definition Ykz {F}(x y:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):Prop:=
forall X,YZ x bs tx msg fence first X ->
YZ y bs tx msg fence first X /\
forall b len a,X b len ->sel b len ->w2n msg+176<=w2n b ->YA b len a ->memory y a=memory x a.

Lemma YnN {F}(x y:state 64 F)bs tx msg fence first sel:
Yl y=Yl x ->Ykz x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(Ya1 x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal(@memory _ _)E:memory y=memory x).
Qed.

Lemma YhT {F}(x y z:state 64 F)bs tx msg fence first sel:
Ykz x y bs tx msg fence first sel ->
Ykz y z bs tx msg fence first sel ->
Ykz x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry & I);destruct(B X Ry)as(Rz & J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.

Lemma Yaxd {F}(x y:state 64 F)bs tx msg fence first sel:
Yb1 x y bs tx msg fence first ->
(forall a,w2n msg+176<=w2n a ->w2n a+8<=w2n Yy ->memory y a=memory x a) ->
Ykz x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b len a O S L(Lo & Hi);destruct(Fit b len O)as(_ & _ & Bound);apply K;lia.
Qed.
End QK8.

Module Qc3o.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qaht QcJK Q1H Qpx QK8 Qax2 Qb4a QblB Qvg Qas QatP Qcc QaE QjA.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.
Section Family.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Frozen:=(fun x t p=>packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(F:=HostMemory.HostMemory)).
Local Abbreviation Family:=(fun t frames=>YYQ t frames bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma YjpC(s t:S)start ev kb p:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YD s ev ->Frozen s s p ->
YmK s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Frozen s t p.
Proof.
intros Layout Logs E Packet Step.
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Logs E)
as(ws & item & L0 & Placed & (Gap0 & Act) & Live & Cache).
destruct(YJ1 s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Packet)
as(items & Rows & Apart).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)
as(L & Common & Sub).
assert(Gap:YcOi s bs pl bo tx log msg fence L item).
{ split.
- intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg).
- intros parent A r I;exact(Act parent A r(proj1(Sub r I))). }
exact(YcnI s t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L
(proj1(Step ws item L Placed Gap Common Cache))(fun r I=>Apart r(proj2(Sub r I)))).
Qed.

Definition YeEq(s:S)frames b len :=
exists p r:word 64,List.In(p,r)frames /\Yef s p b len.

Lemma Yjqs(s t:S)start ev rec tail kb:
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YaK s ev rec tail ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YmK s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ykz s t bs tx msg fence first(YeEq s((ev,rec)::tail)) ->
YdDa bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec tail.
Proof.
intros((Bank & Reserve) & _ & Tail)Chain Layout Logs Step Keep.
split.
- intros X R;exists X;exact(conj(proj1(Keep X R))(fun b len H=>H)).
- split.
+ destruct(Reserve ev rec tail Chain)as(X & R & Own).
intros p r I b len Seg a Cell.
destruct(Own p r I b len Seg)as(H & Floor).
exact(proj2(Keep X R)b len a H(ex_intro _ p(ex_intro _ r(conj I Seg)))Floor Cell).
+ intros p r I.
refine(YjpC s t start ev kb p Layout Logs(proj1 Chain)_ Step).
destruct I as[Eq|InTail].
* injection Eq as <- <-;exact(proj2(proj1 Logs)ev(proj1 Chain)).
* exact(Tail ev rec tail Chain p r InTail).
Qed.
End Family.
End Qc3o.

Module QbnD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qig Q3j Qaht QazL QK8 QaGY Qas QT Qah QU QabB QeO QaK Qgx QaD QaV Qaof QQ Qbp QaH QcO Qcf QJ Qac Qag Qni QiU QmP QN Qay Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YarL(s u:S)bs pl rows n bo arr tx log buf address msg fence first lo kb sel :=
YmK s u bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Ykz s u bs tx msg fence first sel.

Lemma Yb2j(s t u:S)bs pl rows n bo arr tx log buf address msg fence first lo kb sel:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yl u=Yl t ->
YarL s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
YarL s u bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros Before After E(Step & Held);split.
- exact(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t u E Step).
- exact(YhT s t u _ _ _ _ _ _ Held(YnN t u _ _ _ _ _ _ E)).
Qed.
Lemma YeEx(s u:S)sel op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let Q:=fun x=>YarL s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->
(forall h t r,reached Yz s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(Yh(Yaz op),h)=(r,t) ->
Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t)) ->
Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(YaQ YI Yz s)as(j & W).
pose proof(Yis _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgY s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yajb _ s _ z op rv C Cen Hop DL Run)|exact(YaiW _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exact(Yb2j s t(set_locals(locals s)z)bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yaja _ s _ z op exn C Cen Hop DL Run)|exact(YaiV _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(YP _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Yb2j s t entry bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Fin Layout)
as(Live & Held).
destruct(YhF t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev & Cur & Empty & _).
destruct(YsT entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(Yb2j s last u bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After End).
split.
2:{ refine(YhT s entry last _ _ _ _ _ sel Held _).
apply Yaxd.
- intros X R;refine(Yiz entry last _ _ _ _ _ _ R D B _ _).
+ intros key I;apply Keys;exact I.
+ intros a H;apply Words;lia.
- intros a _ H;apply Words;change(w2n Yy)with scratchStart in H;lia. }
intros ws item items Placed Sep Seed Prefix.
destruct(Live ws item items Placed Sep Seed Prefix)as(Rows & Cache).
split.
2:{ refine(Yxj ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
* intros key J0;apply Keys;apply in_or_app;now left.
* exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
* intros q Bound;apply Words;lia. }
apply(YaZC bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Before After entry last(Yh guestFn_frame_exception)_ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _((Yh guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
Qed.
End QbnD.

Module QdAx.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Ast.

Import QJf QcJK QbnD Qc3o Q1H QvN Qpx QK8 Qa8r QCE Qvg Qas QT QaK Qa1 Qca Qcc Qgx QaD QaV QQ QcO QJ Qac.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.
Section Family.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem Yjqt(start x y:S)kb ev rec tail:
mapped x ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YaK x ev rec tail ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
YSr(dec_clock x)y ->
(forall pc(b:word 8)u,let en:=Ybj(Ya2(dec_clock x))pc in
reached YU(dec_clock x)Yz en ->
eval en Yan=Some(ValWord(w2w b)) ->
evaluate(Yz,en)=(None,u) ->Yl y=Yl u ->
(w2n b=240 \/w2n b=241 \/w2n b=242 \/w2n b=244 \/w2n b=245 \/w2n b=250) ->
YarL en u bs pl rows n bo arr tx log buf address msg fence first lo kb
(YeEq x((ev,rec)::tail))) ->
YdDa bs pl rows n bo arr tx log buf address msg fence first lo x y ev rec tail.
Proof.
intros M Before After Sep Chain Layout Logs(pc & b & u & Pc & Fetch & Price & Kind & Hit & Call & End)Rule.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
pose proof(Rule pc b u Hit Fetch Call End Kind)as Effect.
destruct(Yb2j en u y bs pl rows n bo arr tx log buf address msg fence first lo kb
(YeEq x((ev,rec)::tail))Before After End Effect)as(Rows & Reservation).
refine(Yjqs bs pl rows n bo arr tx log buf address msg fence first lo x y start ev rec tail kb
Sep Chain Layout Logs _ _).
- intros ws item L Placed Gap Seed Prefix.
apply(Rows ws item L(YnS x en ws bs eq_refl Placed)Gap
(YcK x en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After eq_refl Seed)
(YcD x en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl Prefix)).
- exact(YhT x en y _ _ _ _ _ _(YnN x en _ _ _ _ _ _ eq_refl)Reservation).
Qed.
End Family.
End QdAx.

Module QaKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QbnD QK8 QaEJ QPW Qb9 QaD QmP QN QBl.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.

Import panLang.

Import HostMemory.

Lemma Yad3 {F}(s t:state 64 F)bs tx msg fence first sel:
refund_path s t ->Ykz s t bs tx msg fence first sel.
Proof.
intros Path;apply Yaxd.
- induction Path as[x y(Gl & D & B & Low)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
+ intros X R;refine(Yiz x y _ _ _ _ _ _ R D B _ Low);intros;now rewrite Gl.
+ destruct(Ysx stmt x y ev rec fuel r Check M Fr St Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
intros X R;refine(Yiz x y _ _ _ _ _ _ R D B _ Low).
intros key I;apply Keys;apply in_or_app;now right.
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
intros X R;refine(Yiz x y _ _ _ _ _ _ R D B _ Low).
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+ exact(YeA x y z _ _ _ _ _ IH J).
- intros a _ H;apply(YaJZ s t Path);exact H.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yc4U(s pre t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb sel:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YarL s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
refund_path pre t ->
YarL s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros Before After(Live & Held)Path;split.
- intros ws item L Placed Gap Seed Prefix.
destruct(Live ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(conj(YFZ pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows)
(YFY pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Cache)).
- exact(YhT s pre t _ _ _ _ _ _ Held(Yad3 pre t _ _ _ _ _ _ Path)).
Qed.
End QaKi.

Module Qckl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaKi QXH QbnD QaeS QWp QSD QbYD QKJ QaEf Qbcd Qvg Qa4m Qas QT Qfq Qb8 Qan Qap QaE QbQ QCD QWz QaD QbK QaV Q4k Qbr Qkl QaM QQ QbZ QjR Qa6 Qab Qai QcO QoB QJ QaW Qac Qag QkZ Qaa QN QG Qaz Qj3 Qaw Qa7.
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

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YkoF sel input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let W:=fun x=>YarL s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in
(forall pre rr,evaluate(YdN(Yh f0),h)=(rr,pre) ->YaU rr ->
Live ev rec(ev+n2w 112)%w pre ->W pre) ->
(forall pre en mid,evaluate(YdN(Yh f0),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f0)h Ybm en ->
YlW en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->W mid) ->
W t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout W Write Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(Yb7x s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->Yrj pre t ev ->
W t /\Yce t).
{ intros pre((Watch & _) & _)L Tail.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(Yc4U s pre t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After L Path)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(YaN _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(Yafs op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(Yb2j s mid t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(Write pre None Run I LiveP) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YaoH en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP(Write pre None Run I LiveP) (YaY2 h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:W t /\Yce t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(Yacn op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t LiveP(Write t _ Early eq_refl LiveP)(YWC t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya4 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP(Write pre None Run I LiveP) (Ybar h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End Qckl.

Module Qckm.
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
Import QaA QcH QaNt QbnD Qf3 Qb9 Qvg QDP Qas Qqa QaD Qj8 Qnq QdL QlC Qbf QN Qaq Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YlRP(start origin x z:S)sel hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall ws item,YaA x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YarL origin x bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
YarL origin z bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep
(ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (Step & Hold).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(YkR x ws bs item(proj1 Cache)Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(Yc7 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
2:{ intros X R;destruct(Hold X R)as(Rx & Stay);split.
- refine(YXT x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay T Al Span Bs Ts D B0 _ X Rx).
intros a A;apply Mem;[pose proof(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)].
- intros b len a Own Pick Low Cell;rewrite <-(Stay b len a Own Pick Low Cell).
destruct Rx as(cursor & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(Yc7 x hp cursor P H)as Eq;subst cursor.
destruct(Fit b len Own)as(_ & _ & Bound);unfold YA in Cell;apply Mem;lia. }
intros w q list0 Place Sep0 Seed Initial.
destruct(Step w q list0 Place Sep0 Seed Initial)as(Old & Data).
destruct(live_cache_unique x ws item w q(proj1 Cache)(proj1 Data))as(-> & ->).
split.
2:{ pose proof Cache as((h & H & _ & _ & Base & Ready) & Clear & Buf & _).
pose proof(Yc7 x hp h P H)as E;subst h.
split.
+ exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yh4 x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(Ykw x hp ws item Base Ready b len R)as(_ & _ & End).
unfold YA in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(Ytb x hp item Re b len Seg);lia.
+ refine(conj Clear(conj Buf _)).
destruct Cache as(_ & _ & _ & q & o & f & w & L & Sep).
pose proof(Yc7 x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(Yqk x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)]. }
clear Rows;rename Old into Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
refine(YbZz x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm list0
Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r & b & len & I & Seg & Cell)]]]|J];apply Mem;
try solve[unfold YA in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(Ycu x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold YA in Cell;unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qckm.

Module QblO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaAU QaZ6 QUK QaJj Qvg Qom Qas QT QhS Qap QbQ Qxp QaD QaV QhE QsK Qkl QQ QjM Qao QJ QN QG Qam Qaw.
Import Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import QK8 QaaU Qbo Qv3 Qaq QU Qb8.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YeEd sel(x t:S)bs tx msg fence first:
fresh_step x t ->Ykz x t bs tx msg fence first sel.
Proof.
intros(hp & stop & Frame & _)X R;split;[exact(YsX x t _ _ _ _ _ _ hp stop R Frame)|].
intros ptr len a I _ _ Cell.
destruct R as(q & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct Frame as[P _ _ _ _ _ _ _ Keep].
unfold Yo in H,P;rewrite P in H;injection H as <-.
destruct(Fit ptr len I)as(_ & _ & Bound);apply Keep;unfold YA in Cell;lia.
Qed.
Lemma Ya5K sel(start x t:S)ev rec site args p ls rt r bs tx msg fence first:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
Ykz x t bs tx msg fence first sel.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
apply Yaxd.
- intros X R;pose proof R as(hp & _ & _ & _ & H & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(YsX x t bs tx msg fence first X hp hp R _).
constructor;[exact H|unfold Yo;rewrite(Keys _(or_introl eq_refl));exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply Low;change(w2n hp<=scratchStart)in Max;lia.
- intros a _ H;apply Low;exact H.
Qed.
End QblO.

Module QbeR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qi7 QaA Qas QX0 QU Qb8 Qan QQ Qsk Qn5 Qai QJ Qaa QaG QaR QN QkW QG Qvr QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QK8 Qh5 Qaq.
Theorem YaWC sel input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YF<=w2n bs ->
forall key,account_key_phase true en tx key ->YeJ en bs key ->Ya en(strlit "addr")key ->
Ykz en z bs tx msg fence first sel.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
intros owns Rt.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ en bs tx msg fence first O)by exact(Yp6 en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)
as(RMz & ROz & Fz).
split;[exact(Yd4 z bs tx msg fence first O owns(fun ptr len I=>or_introl I)ROz)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply Fz;split;[unfold YA in Cell;lia|exists ptr,len;exact(conj(or_introl Part)Cell)].
Qed.
End QbeR.

Module Qc3p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV QaA Qf8 Qbe QaB Qkh QT QX0 QU Qbd QaBE Qdl Qbg QLH QaD QrT QQ QcQ Qat Qv3 QOR Qab QbD Qag Q1r QWI QaG QaR QN Qaz QaO Qad Qam QaT Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Import QDM QK8 Qh5 Qaq.
Theorem Yggt {F} sel(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
Ykz s t bs tx msg fence first sel.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yp6 s bs tx msg fence first owns _ Rt Prefix).

assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact(YSi s t _ _ _ _ _ _ Rt Data D B)|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSi s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:YfC en tx buf)by(apply(Yxr s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around).
pose proof(YaI1 entry z bs tx msg fence first O
(YgR en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfC entry tx buf)by(exact(Yxr en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YaCc entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfC u tx buf)by(exact(Yxr z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h & item & P & Slot & Row & Size & Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YbLx u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h(YgR z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write)as(Imid & _ & Keep).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split.
+ exact(Yd4 t bs tx msg fence first O owns(fun b len I=>or_introl I)
(YSi mid t _ _ _ _ _ _ Imid All D B)).
+ intros ptr len a Part _ High Cell.
rewrite(f_equal fst All:memory t=memory mid),(Keep ptr len a(or_introl Part)Cell).
change(memory z a=memory s a).
rewrite(Around a);[exact(f_equal(fun m=>m a)(f_equal fst Before:memory en=memory s))|].
right;unfold YA in Cell;lia.
Qed.
End Qc3p.

Module QaVr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY Qkh Qaa3 QDM Qas QT QU Qb8 Qa4g Qape Qan Qaj QaD Qhk QrT QQ QbZ Qa6 Qab Qai QJ QeR QfY Qac Qaa QaG QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import QbeR Qc3p QK8 Qaw7 QNr QN1.
Lemma Y1E {F}(x y z:state 64 F)bs tx msg fence first sel:
Yl z=Yl y ->Ykz x y bs tx msg fence first sel ->
Ykz x z bs tx msg fence first sel.
Proof. intros E R;exact(YhT x y z _ _ _ _ _ _ R(YnN y z _ _ _ _ _ _ E)). Qed.
Theorem Yggy sel input ctxt s0 k sys ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Ykz ex ef bs tx msg fence first sel.
Proof.
intros D start Sys Visit U P Time Sponge Gap After RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(YJd true ex en tx target eq_refl A)(YCK ex en bs target eq_refl B)). }


destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YaWC sel input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(YhT ex en z _ _ _ _ _ sel(YnN ex en _ _ _ _ _ _ eq_refl)CacheZ)as PostZ.
destruct(Yaar input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfC u1 tx(YE bs))by exact(YiI z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Y1E ex last1 ef bs tx msg fence first sel Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfC en2 tx(YE bs))by exact(YiI u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(Yggt sel en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
pose proof(YhT ex en2 z2 _ _ _ _ _ sel(Y1E ex z en2 _ _ _ _ _ sel eq_refl PostZ)Keep)as Cache2.
apply(Y1E ex last2 last1 bs tx msg fence first sel Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(Y1E ex u2 last2 bs tx msg fence first sel Final(Y1E ex z2 u2 bs tx msg fence first sel eq_refl Cache2)).
Qed.
End QaVr.

Module Qb4b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA QaB Qkh QlV QJf QaAU Qbrr QCE Qbge QaCK Qas QY QT QX0 Qpd QU QE7 Qfq QcK Qap QaD QQ Qgr QOR Qbq Qac QtZ QbA Q9n Qbs QxQ QaR QN Qar Ql2 QaO QcZ Qhz Qad Qcd Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import alignment.

Import ListNotations.

Import QK8 Qh5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YcVT sel(s t:S)ev rec addr ret bs pl rows n bo arr tx log builder msg fence first:
YG ev ->mapped s ->
YfD s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
Ywu s(Y8(memory s)ev 168)addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Ykz s t bs tx msg fence first sel.
Proof.
intros Fr M Setup RelKey Addr Run owns Rt.
pose proof Setup as(_ & _ & (Ev & _) & _ & r & b & Tables & (floor & Rows) & (A & B)).
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)
as(hp & H & Al & Lim & Pa & Pb & Wa & Wb & Row & _).
assert(S168:Yj s ev 168=Word(Yv r))by(rewrite Pa;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv r))by(rewrite Pa,A;apply Ybo).
destruct RelKey as(start & Start & Rel).
rewrite <-Pa in Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & OrdEnd & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
assert(Ft:Yl t=Yl fin)by exact(eq_trans EndFrame Inner).
pose proof(Yhs s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yp6 s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(YbA3 en fin bs tx msg fence first r hp addr(n2w 1)rv O BsR TxR MsgR Men
(YgR s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall)
as(Post & Keep & _).
split.
- exact(Yd4 t bs tx msg fence first O owns(fun b len I=>or_introl I)
(YgR fin t bs tx msg fence first O Ft Post)).
- intros b0 len a Part _ _ Cell;rewrite(f_equal memory Ft:memory t=memory fin).
exact(Keep b0 len a(or_introl Part)Cell).
Qed.
End Qb4b.

Module Qcbz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QWp QKJ Q8M QbTj Qvg Q8y Qas QT Qkb Qb8 Qan Qaj QaD QyH QQ Qa6 Qgf Qab Qai Qao QJ QaW QkZ Qaa QN QG Qaz Qam.
Import QsK.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaVr Qb4b QK8 QUK Qaw Qkl Qap QaV.
Lemma YjpG sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->Ykz x z bs tx msg fence first sel.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN Yhe _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(YhT x en z _ _ _ _ _ sel(YnN x en _ _ _ _ _ _ eq_refl)
(Yggy sel input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After RM C Idx Order Addr Mode Run)).
Qed.

Lemma YeEv sel(x z:state 64 HostMemory.HostMemory)ev rec args p ls rt r bs pl rows n bo arr tx log buf msg fence first:
mapped x ->YG ev ->Y7 x ->Yaw x ev rec ->
Yjt x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YEg(set_locals ls(dec_clock x))ev ->Ykz x z bs tx msg fence first sel.
Proof.
intros M Fr Ga Sx Root Enter Body Fl(addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y0x en z ex(proj1 M)Body). }
pose proof(YIR bs pl rows n bo arr tx log buf msg fence first x en ev rec eq_refl Ga Sx Root)as Setup.
exact(YhT x en z _ _ _ _ _ sel(YnN x en _ _ _ _ _ _ eq_refl)
(YcVT sel en z ev rec addr rv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Fr M Setup Rel Arg Body)).
Qed.
End Qcbz.

Module QdAy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbTy QbOI QaeS Qaf6 QWp QarQ QSD QaeR Qalb QaaU Qbgk QKJ Q8M QaEJ QPW QaAU QaZ6 QUK QWK QbpS Qvg Q8y QauI Qas QY QT Qkb QXl QGP Qb8 Qap QbV QbQ QaD QhE Qbr QpV QdN Qkl QQ QeV Qgf Qab Qao QJ Qac Qag QkZ QN QG Qy8 Qam QKi Qact Qaw Qa7.
Import QK8 QaKi QblO Qcbz QaVr.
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
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YknU sel start h pre f0 r ev rec:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
YbiD bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let Layout:=fun x=>Ykz s x bs tx msg fence first sel in
(forall site args x p ls rt v z,
Yaw x ev rec ->Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z)) ->
Tables s ->Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(YhT s x z _ _ _ _ _ sel Lx(Yad3 x z _ _ _ _ _ sel(refund_memory x z(proj1 D0))))(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN Yhe _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhT s x z _ _ _ _ _ sel Lx0(Ya5K sel start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymf in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(YdN(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YbwK s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yi7 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(YaQ3 opcode h x site args Op Mh Visit Here _).
destruct(wmark(Ygx opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(YbkX opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(YhT s x z _ _ _ _ _ sel Lx0(YeEv sel x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key)). }
2:{ exact(YpK s x z rec Rx(YPK x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(YdN(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YZ4 en z val(fun y=>Live ev rec a y /\record_words s y rec /\Layout y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E D B(Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(YhT s u y _ _ _ _ _ sel Su(Yad3 u y _ _ _ _ _ sel(refund_memory u y _))).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh(Lu & Ru & Su);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YhT s u y _ _ _ _ _ sel Su(YeEd sel u y bs tx msg fence first Fresh))].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(YpK s u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(YpK s x y rec Rx Kp)(Pass(Y1E s x en _ _ _ _ _ sel eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(YpK s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(YnN s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QdAy.

Module Qckn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QWp QSD Qbgk QcJj QcuU QKJ Qvg Qas QT Qb8 Qan Qap QbQ Qaj QaD Qbr Qkl QQ Qa6 Qai QJ Qac QkZ Qaa QN QG Qaz Qaw.
Import QdAy Qcbz QK8 Q8M.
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

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YknV sel input ctxt s0 k sys lower h pre f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Ykz s pre bs tx msg fence first sel.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ya7H s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
enough(A:Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Ykz s pre bs tx msg fence first sel)by exact(proj2(proj2 A)).
refine(YknU s bs pl rows n bo arr tx log buf address msg fence first lo
sel start h pre f0 r ev rec Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec Flow
Before After M Buf Arena Mx Fr Gap St Init Safe Pricing _ Seed).
intros site args x p ls rt v z StX Handles Here At Enter Run Key. split.
- exact(Yb8j input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Hit U P Time Sponge Order Gap StX Handles Here At Enter Run Key).
- intros R;exact(YhT s x z _ _ _ _ _ sel R
(YjpG sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap StX Handles Here At Enter Run Key)).
Qed.
End Loss.
End Qckn.

Module QdAz.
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
Import QaG0 QaVl QauF QXH QbnD QaSC QaDT Qf3 QbpA Q5W QK8 QblF Qbgj QbKn Qckl Q4v QaIP QUK QbzH Qvg QaMZ Qckm QbGW Qas QY QT Qb8 Qan QaK Qbg Qcc QaE Qgx QuH QaD Qpb Qbr QQ QaQ Qbp Qab Qkv Qai QJ QaW Qac QkZ Qaa QN QG Qaz Qad Qae.
Import Qckn.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ykm0 sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n YF<=w2n pl ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
YarL s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (_ & Marks & _)
Layout SP(stop & Hstop & Al & Lim).
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeEx s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YkoF s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h y(Yaz op)r ev rec kb D Root
(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_ _).
{ intros pre rr Prefix Fl((_ & ((Data & _) & _)) & _).
split;[|exact(YknV s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h pre(Yaz op)rr ev rec kb D Root
(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Prefix Fl Before After Buf Arena Ms Fr Sep
(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)))].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Held(value & Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaWU input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YaYW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YaYX s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YaYx s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout
(ex_intro _ aa(ex_intro _ ak L))h(Yaz op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 X))))). }
pose proof(YaYF en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(eq_sym(f_equal fst Data))
(Y4I s pre ev rec tail root stack Chain N Up)))). }
pose proof(YaTW en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ycw5 en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w & q & items & _ & PW & _ & _ & Cache & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:Yo en top)by(unfold Yo;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yo mid stop).
{ change(Yo(Yl mid)stop);rewrite <-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ybo6 en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
refine(YlRP start s pre mid sel top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre Held).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache)Live)as(-> & ->).
destruct Live as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ycee input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia)He HighTop a0 Above Below).
Qed.
End QdAz.

Module Qcvi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbpD QbwN QXH QaeS Q8v QWp Qcbw QSD QeD QKJ QaEJ QaEf Qvg Q8y Qa4m Qas Qxq QT Qfq Qb8 Qan Qap Qbu QaE Qgx QbQ QWz QaD QaV Qbr Qkl QaM QQ Qa6 Qai QcO QJ QaW Qac Qag Qaa QN QG Qaz Qj3 Qaw Qa7.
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

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yj4K input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(op=241 \/op=242) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall pre u en mid val,
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbU target u(Yh f0)h) ->
Yx pre=Yx u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybm en ->YD en ev ->Yx en=Yx u ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YDt u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(YdKY s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->Layout pre ->Yrj pre t ev ->
Layout t /\Yce t).
{ intros pre((Watch & _) & _)L Tail.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(YWA start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }

assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Yard h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L).
destruct(Reject t LiveP L(YWC t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(Yrj pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaN _ _ _ _ A)as T.
destruct(evaluate(Ybm,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YaVG f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
exact(YiR start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L)).
Qed.
End Loss.
End Qcvi.

Module QbYG.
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
Import Qb9 Qn5 Qh5.
Import Qi7 QaA QbL QaB Q8h Q9t Qamx Qcp QT QU QaZ9 Qau Qan Qaj Qlj QMX QQ QbZ Qsk Qc2 QTy Qab Qai QbN QJ Qcn QfY Qac Qe4 Qgh Qnu Qaa QKX QaG QaR QKO QN QoD QG Qad Qvr.
Import QK8 Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Theorem YdC6 sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,((account_key_phase true s tx key /\YeJ s bs key) \/
(YeR s tx 8 20 key /\YeR s bs 72 20 key)) ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\Ykz s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Keys Ka RM.
enough(Out:forall X,YZ s bs tx msg fence first X ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
YZ t bs tx msg fence first X /\
forall ptr len a,X ptr len ->w2n msg+176<=w2n ptr ->YA ptr len a ->memory t a=memory s a).
{ split;[exact(proj1(Out _ RM))|].
intros X RX;destruct(Out X RX)as(_ & R & K);split;[exact R|intros ptr len a I _;exact(K ptr len a I)]. }
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X RM RX)as Tables.

assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: YFA(Yh guestFn_get_account_optional)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW(Rm & Ro & Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yaa4 en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
enough(R:Yak t bs pl rows n bo arr tx log builder msg fence first /\YZ t bs tx msg fence first O /\frozen O bs s t).
{ destruct R as(Post & Own & Keep);split;[exact Post|].
split;[exact(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros ptr len a Part High Cell;pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply Keep;split;[unfold YA in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)]. }
destruct Keys as[(Kp & Kb)|(Kp & Kb)].
- exact(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen(Yh guestFn_get_account_optional)s s t s bs key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
Qed.
End QbYG.

Module QbTG.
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
Import Qi7 QaA QbL QaB Q8h Q9t Qamx Qcp QT QU QaZ9 Qau Qan Qaj Qlj QMX QQ QbZ Qsk Qc2 QTy Qab Qai QbN QJ Qcn QfY Qac Qe4 Qgh Qnu Qaa QKX QaG QaR QKO QN QoD QG Qad Qvr.
Import QbYG QK8 QaVr Qv3 Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).
Theorem YcVP sel input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Yak x bs pl rows n bo arr tx log builder msg fence first in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
88<=w2n ws ->w2n ws+40<=w2n bs ->G s ->Yba start ws ->w2n YF<=w2n bs ->
YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ykz s t bs tx msg fence first sel.
Proof.
intros D start G main Map Sys Path U P Low EndWs Tables Work Sponge Phase Block Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E;exact(Ycd a b bs pl rows n bo arr tx log builder msg fence first E). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last /\Ykz en last bs tx msg fence first sel).
{ intros en last v At E Ad GE Get.
pose proof(Ynf s en tx 8 20 key E Phase)as Tx.
pose proof(Ynf s en bs 72 20 key E Block)as Bs.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(YdC6 sel input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge key(or_intror(conj Tx Bs)) (Ad _ Addr)GE). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite Yvf in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(YdY _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid /\Ykz(set_locals ls(dec_clock s))mid bs tx msg fence first sel).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
destruct Tm as(Tm & Kept).
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaB empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
refine(Y1E s u t _ _ _ _ _ sel(eq_trans Frame(Yjk _ _ _ _ End))_).
refine(YhT s mid u _ _ _ _ _ sel
(YhT s _ mid _ _ _ _ _ sel(YnN s(set_locals ls(dec_clock s))_ _ _ _ _ sel eq_refl)Kept)_).
refine(YhT mid b u _ _ _ _ _ sel(YnN mid b _ _ _ _ _ sel eq_refl)_).
destruct(YpI _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|apply YnN;reflexivity].
assert(At:reached(Yh guestFn_get_account)s YfY b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YpQ YfY panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(hp & os & fs & warm & Ptr & A & Hi & BT & TF & FM & MF & FH & _).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ya8N start b u hp Map(Yad _ _ _ D)
Site Ptr A Hi ltac:(lia)Empty)as(next & Alloc & Keys).
intros X R;split;[exact(YsX b u _ _ _ _ _ _ hp next R Alloc)|].
intros ptr len q I _ _ Cell.
destruct R as(q0 & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Fit ptr len I)as(_ & _ & Bound).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
apply Keep;unfold YA in Cell;lia.
Qed.
End QbTG.

Module QdAA.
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
Import Qi7 QaA Qbe QjY Q8h Qaht QaCM QE0 QaZ8 QeD Qb9 Qamx Qvg Qcjt Qiw Qcp Qas QT QU Qan QZ Qaj QaD Qhk Qlj QMX QQ QbZ Qa6 QbS Qsk Qn5 QTy Qab Qai Qao QJ QaW Qcn Qac Qaa QKX QaG QaR QKO QN Qaq Qa3 QG Qad Qvr Qae.
Import QbYG QK8 QaKi QaEJ QPW.
Import QaVr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yjpi sel ws input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>YmK o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yy<=w2n target /\w2n target+20<=dimword 64) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Yba start ws ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Ykz en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Low End Work Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(YaN _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(Yh2 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfL x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
pose proof(proj2(YdC6 sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(Y1E en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(YhT en y last _ _ _ _ _ sel(YhT en x y _ _ _ _ _ sel(YnN en x _ _ _ _ _ sel eq_refl)Keep) (Yad3 y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End QdAA.

Module QdAB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QDj QbGM QbJ8 QJ3 QWp QarQ QSD Qaw8 QblJ QeD QKJ Qa9H QR9 QUK Qvg Qas Qxq QY QT QU Qkb Qan QZ Qap Qbu QaE Qgx Qaj QaD Qhk QhE Qkl QQ Qa6 QOR Qab Qai Qao QJ Qac Qaa QN QG Qam Qaw Qae.
Import QbOP Qa5C QhC Qcju QvN Qf3 Qamx QjB QaW Qnl QDP Qi7 Q8u Qcn.
Import QbeR QbTG QdAA QK8.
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


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem Yj18 sel input ctxt s0 k sys h op ev rec a lower kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YD h ev ->Yl h=Yl s ->
Y7 s ->Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
YJ site f args ->reached(before_mark YbU(Yh f0))h site x ->Live ev rec a x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->
Ykz x z bs tx msg fence first sel.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
pose proof Layout as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR s ws bs item(proj1 Cx)Placed)as(Low & End).
refine(YhT x(set_locals ls(dec_clock x))z _ _ _ _ _ sel
(YnN x(set_locals ls(dec_clock x))_ _ _ _ _ sel eq_refl)_).
destruct Names as[->| ->].
- destruct(YbwX bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter
(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.

pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:YdQ en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YaWC sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr).
+ assert(Held:Yb4 en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YkJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(YcVP sel input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YVW op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}

destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yjpi sel ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Layout(proj1 Ix)Addr KeyArg Low End Work Run).
Qed.
End Loss.
End QdAB.

Module Qc3q.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbTy QyJ Qcj3 QaeS QcuV Qaf6 QarQ Q6R QSD QaeR Qalb QaaU QbOP QeD QaEJ QPW QaAU QaZ6 QUK QWK QbpS Qxq QY QXl QGP Qap QbV Qbu QaE Qgx QbQ QhE Qbr QpV QdN Qkl QeV Qac Qag Qy8 Qact Qaw Qa7.
Import QK8 QaKi QblO Qcbz QaVr QdAB Qbrt.
Import QWp QKJ Q8M QbTj Qvg Q8y Qas QT Qkb Qb8 Qan Qaj QaD QyH QQ Qa6 Qgf Qab Qai Qao QJ QaW QkZ Qaa QN QG Qaz Qam.
Import QsK.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma YiUh sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(before_mark YbU(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->Ykz x z bs tx msg fence first sel.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(YhT x en z _ _ _ _ _ sel(YnN x en _ _ _ _ _ _ eq_refl)
(Yggy sel input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After RM C Idx Order Addr Mode Run)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YgAf sel input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(before_mark YbU(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\
Ykz s pre bs tx msg fence first sel.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YbvJ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.

set(LayoutAt:=fun x=>Ykz s x bs tx msg fence first sel).
assert(M:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
assert(Ev:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ybw1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(YhT s x z _ _ _ _ _ sel Lx(Yad3 x z _ _ _ _ _ sel(refund_memory x z(proj1 D0))))(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(Ya68 s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhT s x z _ _ _ _ _ sel Lx0(Ya5K sel start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymf in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(before_mark YbU(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
split.
+ exact(proj1(YcnP input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Floor Order Fr Gap St Ix Here' Path Enter' Body' Key)).
+ intros Ry;exact(YhT s y z' _ _ _ _ _ sel Ry
(YiUh sel buf input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log msg fence first
D Sys Handler U P Time Floor Order Before KeyGap After Gap St Ix Here' Path Enter' Body' Key)). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(YpK s x z rec Rx W)|].
exact(YhT s x z _ _ _ _ _ sel Lx0(Yj18 s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(YaHw op h x site args Op Mh Visit Here _).
destruct(wmark(Ygx op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(Ya4C op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(YhT s x z _ _ _ _ _ sel Lx0(YeEv sel x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key)). }
2:{ exact(YpK s x z rec Rx(YPK x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark YbU(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YZ4 en z val(fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E Dom B(Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(YhT s u y _ _ _ _ _ sel Su(Yad3 u y _ _ _ _ _ sel(refund_memory u y _))).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh(Lu & Ru & Su);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YhT s u y _ _ _ _ _ sel Su(YeEd sel u y bs tx msg fence first Fresh))].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(YpK s u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(YpK s x y rec Rx Kp)(Pass(Y1E s x en _ _ _ _ _ sel eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(YpK s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(YnN s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc3q.

Module Qc3r.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbpD QbwN QXH QaeS Q8v QWp Qcbw QSD QeD QKJ QaEJ QaEf Qvg Q8y Qa4m Qas Qxq QT Qfq Qb8 Qan Qap Qbu QaE Qgx QbQ QWz QaD QaV Qbr Qkl QaM QQ Qa6 Qai QcO QJ QaW Qac Qag Qaa QN QG Qaz Qj3 Qaw Qa7.
Import QaKi QbnD Qc3q.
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

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yj40 sel input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(op=241 \/op=242) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let W:=fun x=>YarL s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in
(forall pre u en mid val,
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbU target u(Yh f0)h) ->
Yx pre=Yx u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybm en ->YD en ev ->Yx en=Yx u ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YDt u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->W mid) ->
W t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout W Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(YdKY s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Write:forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->W pre).
{ intros pre result Run Fl.
destruct(YgAf s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target)
as(((_ & ((Data & _) & _)) & _) & _ & Held).
split;[|exact Held].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->Yrj pre t ev ->
W t /\Yce t).
{ intros pre((Watch & _) & _)L Tail.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(Yc4U s pre t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After L Path)|].
exists ev,rec;auto. }

assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Yard h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L).
destruct(Reject t LiveP(Write t _ Early eq_refl)(YWC t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(Yrj pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP(Write pre None Run I)Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaN _ _ _ _ A)as T.
destruct(evaluate(Ybm,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YaVG f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
exact(Yb2j s mid t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L(Write pre None Run I))).
Qed.
End Loss.
End Qc3r.

Module Qa4t.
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



Import QaIN QRE QeH QY Qvz Qba Qnl Qov QmP Qj3 Qad QaT.
Import QaP0 QaP1 Qb9 Qai Qac Qbg.
Import QaFT QaCL Qa2 Qv3 QxN Qbo QZ.
Import QeV.
Import Qa08 QaYU QQN QhN QcA Qcu Qau QfE Qc8 Qth Qae.
Import QIQ Qa1W QMx QaNs Qamx Qas QeL QT Qah Qcr Qc5 Qj7 Qap Qko QaE Qaj QaV QQ Qab Qd7 QkG Qv5 QdW Q07 Qaf Qao QJ Qbv Qag QXv Qaa QN QdY QG QlK.
Import QyV Qaht QazL QaD.
Import QAs QaM0 QaPh Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation Both:=(fun x:S=>Ready x /\Yrk pre x bs tx msg fence first).
Lemma Yjpz(x y:S)hp stop:
Both x ->table_heap_frame x y hp stop ->Both y.
Proof.
intros(R & K)H;split;[exact(YcuZ pre bs pl rows n bo arr tx log builder msg fence first x y hp stop R H)|].
exact(Ypv pre x y _ _ _ _ _ K(Yxg x y _ _ _ _ _ hp stop H)).
Qed.
Lemma Yggw input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG child ->YD x child ->scratchStart<=w2n floor ->YgE x child floor ->
Both x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Both y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(Y9r x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Yjpz x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
refine(YXr input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma YcVK input ctxt s0 k(p:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YD p child ->YG child ->
sourceBase<=w2n bs ->
forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p Both site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YgL)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(YaPU pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x _ ls rt r y At(proj1 Init)Enter Run Flow)as Post.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
split;[exact Post|].
intros X RX;split;[exact(proj1(proj2 Post)X RX)|].
intros ptr len Part High q Cell.
destruct(proj2 Init X RX)as(Rx & Saved).
transitivity(memory x q);[|exact(Saved ptr len Part High q Cell)].
destruct Rx as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Fit ptr len Part)as(_ & _ & Bound).
exact(YcuV input ctxt s0 k p en child bs hp q r y D Root Visit A Fr Bs Ptr Lim
ltac:(unfold YA in Cell;lia)ltac:(unfold YA in Cell;lia)Run Flow).
Qed.
Lemma YcVJ(x y:S):
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init & Old);split.
- exact(YaPV pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- exact(Ypv pre x y _ _ _ _ _ Old(YaoI x y _ _ _ _ _ E D B)).
Qed.
Lemma YeEo input ctxt s0 k(p z:S)child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YD p child ->YG child ->scratchStart<=w2n floor ->YgE p child floor ->
(forall w,w2n floor<w2n w ->Yw2 p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both t) ->
(forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof YbMx as Check.
refine(YtX prologue p Both YcVJ YFt _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y1u f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgE x child floor).
{ apply(YtZ p x child floor Fr Fresh).
intros w Later.
refine(YYA input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcG x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv & ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

exact(Yggw input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M
(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F(YcVJ x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)Body).
Qed.
End Prologue.
End Qa4t.

Module Qbuq.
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
Import QIQ QMx Qbcg Qamx Qas QT Qah QeO Qel QfF Qce QZ QbF Qap QaE QbK QaV QQ QdW QJ Qac QN QdY Qaer QmS QwQ QhH Qae.
Import QAs Qaq Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation Both:=(fun x:S=>Ready x /\Yrk pre x bs tx msg fence first).
Lemma YcVI(x y:S):Yl y=Yl x ->Both x ->Both y.
Proof.
intros E(R & W);split.
- exact(YNk pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- exact(Ypv pre x y _ _ _ _ _ W(Yu6 x y _ _ _ _ _ E)).
Qed.
Lemma YdC8(x y:S)ev rec:
Both x ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YahX ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,Yen ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros(R & Old)Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & MF & FH & _).
pose proof(Ycu4 pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)as Post.
split;[exact Post|].
intros X RX;split;[exact(proj1(proj2 Post)X RX)|].
intros ptr len Part High a Cell.
destruct(Old X RX)as(Rx & Saved).
transitivity(memory x a);[|exact(Saved ptr len Part High a Cell)].
destruct Rx as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Fit ptr len Part)as(_ & _ & Roof).
assert(Bound:w2n a+8<=w2n hp)by(unfold YA in Cell;lia).
apply Keep;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
change(w2n Yy)with scratchStart in Lim;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YeEs(s t:S)ev rec ret:
mapped s ->Ybd s ->YD s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Both z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YRV _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YcVI z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ B Men)).
assert(Em:Ybd st).
{ change(Ybd(Yl st));rewrite Hst;change(Yhq z(strlit "evm_empty")).
refine(YsF _ en z _ _ _ B);change(Ybd(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(YcVI u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
exact(YdC8 st u ev rec(YcVI z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R & Prev).
apply(YcVI last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(YIT _ _ _ _ R Tail)as(G & W).
refine(YdC8 before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qbuq.

Module QVv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QJn Qfm QIQ QhC QcaJ QTX Qb9 QNR Qht QeH QY QT Qah Qau Qc5 QZ Qap Qbg QaU QaE Qaj Qba Qnl QaD Qzu Qb4 Qbk QaV QQ QbZ Qa6 Qab Qai Qbq Qc8 Qd7 QdW QB0 Qaf Qao Qs2 QJ Qaa QN Qaq QdY QG Qaz Qby QaT.
Import Qn5.
Import Qc0G QAs.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

 
Theorem YcVS input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Yb4 en bs tx anchor fence first sender) ->
(YcL bs recipient \/Yb4 en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Yrk en t bs tx anchor fence first.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Qfm.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(buf & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.QTX.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8B en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Yca en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(YcG s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeb en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuU en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb1 en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcL block key \/Yb4 en block tx anchor fence first key ->
YcL block key \/Yb4 m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yb2 en m _ _ _ _ _ _ Preserve K)]. }
destruct(YgNH input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient(Lift _ SR)
(Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(Tables & Keep).
exact(Ypv en m t _ _ _ _ _(proj2 Pre)(proj2 Keep)).
Qed.
End QVv.

Module Qbxd.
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
Import QIQ QS8 QE0 QRE QaPh QMx QaNs Qbcg QR1 Qax5 QakG Qb9 Qas QY QT Qj7 QZ Qap Qbg QaE Qaj QbK QaV QQ Qab Qai QdW Qao QJ QaW Qac Qag Qov Qaa QN QdY QG Qj3.
Import QVv QAs Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).



Lemma YeEh input ctxt s0 k lower(en entry p:S)child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm en ->
Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybm en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->YWx pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word cm ->
reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
Yrk pre p bs tx msg fence first /\
forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Yrk pre t bs tx msg fence first.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ybji pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
assert(Init:Yrk pre p bs tx msg fence first).
{ intros X RX;split;[exact(proj1(proj2 Seed)X RX)|].
intros b len I _ q Cell.
destruct RX as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit b len I)as(_ & _ & Bound).
rewrite(f_equal memory E:memory p=memory entry),Low,(f_equal fst Data:memory en=memory pre);[reflexivity|].
change(w2n hp<=scratchStart)in Lim;unfold YA in Cell;lia. }
split;[exact Init|].
destruct Seed as(Tp & R & K & Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
refine(Ypv pre p t _ _ _ _ _ Init _).
exact(YcVS input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Whole Time ltac:(unfold YD;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)
(YgF entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)C)site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qbxd.

Module Qa5M.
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
Import QIQ QS8 QE0 QRE QaPh QMx QaNs Qbcg QR1 Qax5 QakG Qb9 Qas QY QT Qj7 QZ Qap Qbg QaE Qaj QbK QaV QQ Qab Qai QdW Qao QJ QaW Qac Qag Qov Qaa QN QdY QG Qj3.
Import Qa62 Qa4t Qbuq Qbxd QAs QK8 QST.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yc06(s t:S):Prop:=
exists entry final child cr msg out,
reached Ybm s(Yh guestFn_frame_start)entry /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yx t=Yx final /\
YD entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
YG child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
Yj entry child 112=panSem.Word msg /\YxK entry child cr msg /\
transfer_arguments s entry msg /\
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).



Lemma YeEl sel input ctxt s0 k lower(en t:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm en ->
Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YWx pre en bs tx msg fence first ->Yc06 en t ->
memaddrs t=memaddrs en ->be t=be en ->Ykz pre t bs tx msg fence first sel.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
Ptr & Mode & Args & Keys & Older)Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
enough(Out:Ready t /\Yrk pre t bs tx msg fence first).
{ intros X RX;destruct(proj2 Out X RX)as(Rt & F);split;[exact Rt|intros ptr len q I _ High C;exact(F ptr len I High q C)]. }
apply(YcVJ pre bs pl rows n bo arr tx log builder msg fence first final t End
(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(YeEs pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaN _ _ _ _ Pro))as TimeP.
destruct(YaYJ pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
destruct(YeEh pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Rp & Rel).
assert(A:YD p child)by(change(YD(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(YeEo pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Rp)Body Flow TimeP _
(YcVK pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(YgE(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YYs input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
exact(conj(Move site x args body ls rt Seen Here Enter v y Call Good)
(Rel site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
Lemma YggK sel input ctxt s0 k lower(en t:S)rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm en ->
Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YWx pre en bs tx msg fence first ->YaI7 en t rec ->
memaddrs t=memaddrs en ->be t=be en ->Ykz pre t bs tx msg fence first sel.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & _)Dt Bt.
refine(YeEl sel input ctxt s0 k lower en t D U P Root Data Dom Byte Time Low T J Rows _ Dt Bt).
exists entry,final,child,cr,cm,out.
exact(conj At(conj Run(conj End(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(conj Ptr(conj Mode(conj Args(conj Keys Older)))))))))))).
Qed.
End Prologue.
End Qa5M.

Module QdAC.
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
Import QjB QaG0 Qqx Qbxb Q8L Qh0 QauF QXH Qbxc Q5W QiF QbwM QvN Qbrz QWp QarQ Qcvi QSD QbpC Qaw8 QayA Q4v QbTm QblJ QaIP Q8u QaMZ Quw QDP Qb8 Qp7 QaK Qcc Qgx QuH Qpb Qbr Qkl QaQ Qbp Qaz Qaw.
Import Q1H.
Import Qcjy.
Import QaDT QaSC.
Import Qig QcH QIQ Qf3 Qb3J Qb3K QMx Qb3L QbKo Qa62 QR1 Qax5 Qca1 QakG Qamx QaIu QY QT Qah Qj7 Qan QZ Qbg QaE Qaj QbK QQ Qab Qai QJ QaW Qcn Qac Qag Qaa QN QdY QG Qj3.
Import QST QbO0 QbO1 Qcjx QbO2 QbpI Qvg Qaht QazL Qas QaD Qad Qae.
Import Qc3r QbnD QK8.
Import Qa5M.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yj2Z sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
YarL s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (Target0 & Marks & _)
Layout Good SP.
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeEx s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(Yj40 s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X)Layout Init Seed Target _).
intros pre u en mid value Exec(target & PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Held.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact E).
assert(Flow:YaU(@None(result 64)))by exact Logic.I.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaIG s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaQK s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YaJX s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaI4 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YaJY s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ AtEn))as Clock.
assert(Aen:Y7 en).
{ refine(YvP input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yei pre en ev rec Same Stack)as St.
pose proof(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 X)))))as Log.

assert(PreChain:YaK pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I s pre ev rec tail root stack Chain N Up))). }
pose proof LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables & Journal).
pose proof(YXZ s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:Yzd en).
{ refine(Y1b _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YWw h pre u ev(Yaz op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ybw2 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YYh h pre u en ev(Yaz op)target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

pose proof(Ybh7 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(proj1 Prefix)as PreCache.
destruct(YkR pre ws bs item PreCache Placed)as(Bottom & Ceiling).
pose proof(Yqb pre en ws item PreCache Same De Be)as(hp1 & _ & _ & _ & BaseWs & Name & _).
assert(BaseLow:sourceBase<=w2n bs)by lia.
split.
- exact(YePn pre bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower en mid rec
D U P Root AtEn Before After SP Layout(proj1 Held)Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt).
- exact(YhT s pre mid _ _ _ _ _ sel(proj2 Held)
(YggK pre bs pl rows n bo arr tx log builder msg fence first sel input ctxt s0 k lower en mid rec
D U P(Yn _ _ _ _ _ _ Root AtEn)Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)).
Qed.
End QdAC.

Module Qc3s.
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
Import QDj QaNt Qbru QPl QvN Qaf6 QWp QSD Qbdw Qaxv QKJ QUK Qvg Qas Qqa Qan Qap QbQ QaD QQ QN Qaw Qae.
Import QbJ7 QK8 Qaq Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YF<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YH<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Variable sel:word 64->N->Prop.
Local Abbreviation Has:=(fun x=>Ykz s x bs tx msg fence first sel).

Theorem Yjpm h early second:
mapped h ->YaIV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
Y1H(creation_cut early second)h(fun x=>
((Ykc s x bs tx msg fence first ev rec watch /\
Has x /\Yux s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
YjB bs pl rows n bo arr tx log buf msg fence first x /\Yk1 s x ev msg) /\
Yab x ev /\Y7 x) /\record_words s x rec).
Proof.
intros M Steps;apply(Yasn _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W & Lx & Rest) & Bg) & Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yaa hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YaNn early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(Yc7 x hp q H Q)as ->;exact Bound. }
destruct(YbZw s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
refine(conj(conj(conj Wz(conj _ RestZ))BgZ)Rz).
refine(YhT s x z _ _ _ _ _ sel Lx _).
pose proof(proj1(Ybe8 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out(proj1 I)))as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0 & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(Yc7 x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_ & _ & Top).
apply(fresh_low _ _ _ _ Out);unfold YA in Cell;lia.
Qed.
End Prefix.
End Qc3s.

Module Qc3t.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QDj QLy QhC QJ3 QWp QarQ QSD Qbgm Qaw8 QeD Qa5C Qamx QaAU QUK Qvg Qas QY QT QU Qkb Qan Qap Qaj QaD Qhk QUu QQ Qa6 QOR Qab Qai Qao QJ QaW Qcn Qac Qaa QN QG Qam.
Import QbeR QbTG QK8.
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
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yjpr sel ws input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yl h=Yl s ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
forall site args x p ls rt val z,YJ site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->
QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Yba start ws ->Ykz x z bs tx msg fence first sel.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YaQI h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YiY _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
refine(YhT x en z _ _ _ _ _ sel(YnN x en _ _ _ _ _ sel eq_refl)_).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:YdQ en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YaWC sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr).
+ assert(Held:Yb4 en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YkJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(YcVP sel input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qc3t.

Module Qcvj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa61 QDj Qbub Qca2 Qbrv QLy Qcbo QbKc Qbru Qf3 QvN Qaf6 QWp QSD Qaxv Qbgm QeD QKJ Q8M QaEJ QPW QaAU QaZ6 QUK QWK QbpS Qvg Q8y QDP Qas QY QT Qah Qkb Qau Qel Qb8 Qan QaK Qap QbQ Qaj QaD QhE QawO QbY QUu Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa Qjr QN QG Qaw.
Import Qc3s Qc3t QaKi QblO QK8.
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
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YihC sel input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys Yz d ->
reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yl h=Yl s ->
evaluate(Qaxv.creation_cut early second,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yel ev rec watch ->Yen ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
Live ev rec watch pre /\record_words s pre rec /\
Ykz s pre bs tx msg fence first sel.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(Yn _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(Yn _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
assert(Out:YaIV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(YbBV s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor Ybdd Ybdc).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(Yam _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yam _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold YbY;rewrite A,B;exact Scratch.
}
pose proof(Yjpm s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout sel h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>Ykz s x bs tx msg fence first sel).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

set(a:=watch)in *.
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(YhT s x z _ _ _ _ _ sel Lx(Yad3 x z _ _ _ _ _ sel(refund_memory x z(proj1 D0))))(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YaTR s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(YnN s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x /\YJ q f args).
{ destruct early;[exact(YgN YKv _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YbBH s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YbNc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(YpK s x z rec Rx W)|].
pose proof Layout as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(YkR s ws bs item(proj1 Cx)Placed)as(Low & End).
exact(YhT s x z _ _ _ _ _ sel Lx0
(Yjpr s bs pl rows n bo arr tx log buf address msg fence first lo sel ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)). }
subst f.
{ destruct(YgN YiY _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhT s x z _ _ _ _ _ sel Lx0(Ya5K sel start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End Qcvj.

Module QcJL.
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
Import QDj Qqx QaJh QLy Q0F QbTE QbYE Qbxb QauF Qbxc Q1H QaeS QiF QWp QSD QaE6 Q4v QKJ Qvg Q8y QaIQ QVK Qas QT Qke Qb8 Qan QaK QbF Qap QaE Qgx QuH QaD QaV Qpb QUu Qkl QaM QQ QaQ Qbp Qab Qai QcO Qcf QJ Qac Qag Qaa QN QG Qaz Qa7.
Import QeD.
Import Q5W QbS Qcc.
Import QaDT QaSC.
Import Qcvj QbnD QK8 Qaxv Qbr.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YelW sel(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Ycx bs tx msg fence first s ev ->
Yn5 s ev rec ->
(exists tail root stack,YaK s ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->
caller_path YiY(YBE second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->
reached(creation_body second)h Yby en ->YZf u en mid y r ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->
record_words s pre rec ->YzL s pre ev rec ->Yek bs tx msg fence first pre ->Q pre ->
evaluate(Yby,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Ybjj en mid ev bs tx msg fence first o ->
YarL s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
YarL s y bs pl rows n bo arr tx log buf address msg fence first lo kb sel /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce y).

Theorem YijT sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
YelW sel start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YarL s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields)Old
Layout Good SP Next.
pose proof Old as(Target0 & Marks & _).
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeEx s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,Yh(Yaz op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(Yckb s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Write:forall pre rr,evaluate(creation_prefix second,h)=(rr,pre) ->YaU rr ->
YarL s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel).
{ intros pre rr Prefix Fl0.
destruct(YjR s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.Ydg in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(YihC s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys s lower h pre false second rr ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Prefix Fl0
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))as(((_ & ((Data & _) & _)) & _) & _ & Held).
split;[|exact Held].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
destruct(YO0 h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact(Write y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(Yb2j s pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sel Before After Y(Write pre _ Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YhF pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YjR s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.Ydg in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(YbXa s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E)
(YM9 _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _(Write pre _ Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QcJL.

Module QdAD.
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
Import QhC Q2R Qb9 QT QU Qan Qvz QQ QbZ QaNp Qai QJ Qac Qag Qaa QN Qaq QdY QG Qad.
Import Qc0r QPl QazK QTN Qab QFC Qbo Qqa.
Import Qbci QAs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem Yjpq input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yb4 s bs tx msg fence first ca ->
w2n YF<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last v,reached nonce s commit u /\Ya u(strlit "addr")ca /\
Tables u /\Yb4 u bs tx msg fence first ca /\Yrk s u bs tx msg fence first /\
evaluate(commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D boot Tables Site U P M I Addr Key Floor Call Time.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Yrk s z bs tx msg fence first).
{ intros g z val At E Arg Get.
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya1 s g bs tx msg fence first E)as Pass.
pose proof(Yb2 s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Root.
destruct(YekM input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P L Arg K Floor Get ltac:(lia))as(New & Keep & Words).
exact(conj New(Ypv s g z _ _ _ _ _(Yu6 s g _ _ _ _ _ E)Keep)). }
unshelve epose proof(Yasa s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own).
pose proof(YrL z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
pose proof(Ypv s z u _ _ _ _ _ Own(Yxg z u _ _ _ _ _ hp top Frame))as Step.
exists u,last,v.
exact(conj At(conj A(conj New(conj(Yb2 s u _ _ _ _ _ _(fun X R=>proj1(Step X R))Key)
(conj Step(conj Body End)))))).
Qed.
End QdAD.

Module QbYH.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QdV QaA QaB QhC Qb9 Qbuc QTB QY QT QU QQ Qac Qag Qh5 QxQ Qaq QdY Qar QaO Qad Qbm QaT Qcd Qav Qae.
Import QAs.
Open Scope N_scope.

Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdR 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem YeD9 {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
Yb4 s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
Yrk s t bs tx msg fence first.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaB created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YoG in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybg s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:Yv stored=Yv row)
by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yv stored))in Stored;
change(Yj s tx 56=Word(Yv row))in Cell;congruence).
rewrite Val in Slot.
destruct(YkP s mid 56 "addr" tx(Yv row)addr(proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yv row))
by(change(Yj(Yl en)tx 56=Word(Yv row));rewrite Entry;exact Cell).
pose proof(Yeb s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(Yhs s en hp row(f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(Yajc en bs tx msg fence first addr created_row hp row
(Yb2 s en bs tx msg fence first addr(Ya1 s en _ _ _ _ _ Entry)Safe)
Member eq_refl Ce Pe(proj1 RowE))as Query.
intros X RX.
pose proof(Ya1 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yabr en(Yv row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yati en fin bs tx msg fence first created_row(Yv row)addr(n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(Post & Protected & _).
split.
- exact(Ya1 fin(empty_locals mid)bs tx msg fence first Exit X
(Yd4 fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- intros ptr len Part _ q CellIn.
change(memory(Yl mid)q=memory(Yl s)q).
rewrite Exit,<-Entry.
exact(Protected ptr len q(or_intror Part)CellIn).
Qed.
End QbYH.

Module Qc3u.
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
Import QhC Qbch QciX QzY QVd Qa8s QaRb Qb9 QaJT Qvg QeH Qas QT Qan QaK QFC QGB QaD QQ Qa6 Qab Qai QJ QaW Qaa QN QdY QG.
Import QdAD QbYH Qbnt QAs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem launch_trace input ctxt s0 k d kb(entry z:S)ca lower m
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_start_child)entry ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,d))) ->w2n YF<=w2n bs ->
storage_layout start d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped entry ->Ybu entry bs pl rows n bo arr tx log builder msg fence first ->
Yb4 entry bs tx msg fence first ca ->
FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
creation_trace entry ca z ->
Yrk entry z bs tx msg fence first.
Proof.
intros D start builder Site Dispatch U P Time Floor Layout SK Before After M T K0 Sp
(a & b & c & v0 & e & f & A & (Del & _ & rv & Done) & B & (Mark & Addr0 & val & Mk) & E & (Visit0 & Arg & ret & Run) & F).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta & Ka).
destruct(YbpY input ctxt s0 k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv
D Site(Yn _ _ _ _ _ _ Dispatch Del)eq_refl Layout(path_mapped _ _ _ _ M Del)Ta Ka SK Before After Done)
as(Tb & Kb & Step & High & Msg).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kmark).
pose proof(path_mapped _ _ _ _ M Mark)as Mc.
destruct(YQZ c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk)
as(Tv & Pass0 & Hi0 & _).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first v0 e ca E Tv
(Yb2 c v0 _ _ _ _ _ _ Pass0 Kmark))as(Te & Ke).
pose proof(Yn _ _ _ _ _ _ Dispatch Visit0)as At.
pose proof(path_mapped _ _ _ _ M Visit0)as Me.
pose proof(YaN _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(Yjpq input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D(Yn _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Body & End).
pose proof(Yn _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
destruct(Ylm input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite Block in BG;injection BG as <-.
rewrite <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
pose proof(Ydph en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)
as Write.
refine(Ypv entry a z _ _ _ _ _(Yu6 entry a _ _ _ _ _ A)_).
refine(Ypv a b z _ _ _ _ _(proj2 Step)_).
refine(Ypv b c z _ _ _ _ _(Yu6 b c _ _ _ _ _ B)_).
refine(Ypv c v0 z _ _ _ _ _(YeD9 c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk)_).
refine(Ypv v0 e z _ _ _ _ _(Yu6 v0 e _ _ _ _ _ E)_).
refine(Ypv e en z _ _ _ _ _ Own _).
exact(Ypv en fin z _ _ _ _ _(proj2 Write) (Yu6 fin z _ _ _ _ _(eq_trans F End))).
Qed.
End Qc3u.

Module Qc3v.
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
Import QIQ QhC QS8 Qaht QazL QE0 QbO2 QbO1 QMx QbO0 QeD Qb9 Qvg QbYo Qas QY QT Qdd Qcr Qc5 Qj7 Qan QZ Qap QaE Qaj QaD QbK QQ QbZ Qab Qai QC6 Qaf QJ Qac Qaa QN QdY QG.
Import Qa4t Qbuq QVv QAs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Lemma Yjps sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->
Yrk pre entry bs tx msg fence first ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
YdS(w2n cr)(globals entry) ->YgE entry child(cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Yb4 entry bs tx msg fence first recipient ->
Ready final /\Yrk pre final bs tx msg fence first.
Proof.
intros D start U P Sys Main Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(Yn _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YeEs pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YD p child)by(change(YD(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yb2 entry p _ _ _ _ _ _(Ya1 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yajf input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(Ypv pre entry p _ _ _ _ _ Prior(Yu6 entry p _ _ _ _ _ E))as Initial.
pose proof(YcVS input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key))as Rel.
refine(YeEo pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _
(YcVK pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(YgE(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qcr.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yahv input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(Ypv pre p t _ _ _ _ _ Initial(Rel site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qc3v.

Module Qcvk.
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
Import QIQ QbTo Qb3M QSu QbYF QaDC QSv Qa09 QazL Qf3 Q1H QvN QyV QaRb Qb9 Qamx QbpI QDP Qah QiP QcO Qac Qad Qaw.
Import QhC QaVn QbwO QbKu QbGZ QbDw QSX Qa8s QbwW Qaht QE0 Q5W QeD Qvg Q8y Qas QY Qgg QT QU Qb8 Qan QaK QZ QbF Qap Qbg Qcc QFC QaD QQ Qa6 QbS Qab Qai QBe QJ QaW Qag Qaa QmP QN QkW QdY QG Qaz Qbl.
Import Qc3v QAs Qaq.
Import QV3.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yelh(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall(a z last:S)ev rec ca sender sp m v,
reached Yz s YfJ z /\evaluate(YfJ,z)=(Some(panSem.Return v),last) /\
mapped z /\YG ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
Ybd z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
YiE z(strlit "csnap"::Yfw) /\Ya z(strlit "child_mark")sp /\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca /\
Yj z m 16=panSem.Word sender /\Yj z m 32=panSem.Word ca /\
Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Ycv bs tx msg fence first z sender /\Yb4 z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\Yaw a ev rec /\Yaw z ev rec /\
Yn5 a ev rec /\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaK a ev rec tail /\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YmK s last bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Yrk z last bs tx msg fence first.

Theorem YfJ6 input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
reached QG.entry_call boot main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->w2n YF<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yce s ->Yelh boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent & pr & _ & _ & _ & E0 & _).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaN _ _ _ _ Dispatch))as Time.
unfold Yelh.
intros a z last ev rec ca sender sp m v(Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YaAy Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:YmC z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
split.
{
assert(Keys:forall key,In key YqZ ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:YmK s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Ya1y s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al
(conj(N.le_refl _)Lim) (eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YekT z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(Last:YmK s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Y5P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(YbN _ _ _ _ At);exact(YbN _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
exact Last. }
assert(Initial:Yrk z entry bs tx msg fence first).
{ intros X R;split;[exact(proj1 Sw X R)|].
intros ptr len Part _ q Cell.
destruct R as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr len Part)as(_ & _ & Bound0).
change(w2n h<=scratchStart)in Lim;apply Lower;unfold YA in Cell;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor).
pose proof(Yjps z bs pl rows n bo arr tx log buf msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_ & Final).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
refine(Ypv z final last _ _ _ _ _ Final(YaoI final last _ _ _ _ _ End _ _)).
- rewrite Dl,Df,(YbN _ _ _ _ At);exact(YbN _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
Qed.
End Qcvk.

Module QcJM.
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
Import QaVn QbwO QbKu QbGZ QbDw QSX Qa8s QbwW QE0 Q8y Qgg Qbg QFC QBe QaW Qag QmP QkW Qbl.
Import Qc3u Qcvk QAs QazL Qaq.
Import QaUD QbGX Qbun Qa5y Qbrw Q0F QbDv Qbrx QhC Qbum QbeP QblI QbrM QbGY QbKv Qbry QbpT Qbxa Qaht Q5W QFO QbKw QbjQ QeD QaEJ Qvg Qas QY QT QU Qau Qia Qb8 Qqa Qan QaK QZ QbF Qap Qcc QaE Qgx QaD QaV QawO QbY Qbr QQ Qa6 QbS Qbp Qab Qai QcO QJ Qac Qaa QN QdY QG Qaz Qjp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yelu(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YaqG y r stop o ->reached(creation_body second)h(nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaw after ev rec ->
Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->
Ya after(strlit "contract_address")ca ->Yb4 after bs tx msg fence first ca ->
Yn5 after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaK after ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
Q after ->YmK s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Yrk after y bs tx msg fence first) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce y).

Theorem YjpQ op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->Yelh start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yelu start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold Yelu.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(YbW6 a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(YafB a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YaNj en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Ybl0 input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(Ycog input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz & Dz).
destruct(YeK a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ybfm a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
assert(Rel:Yrk a z bs tx msg fence first).
{ refine(Ypv a en z _ _ _ _ _ _
(launch_trace input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)).
intros X R;split.
- refine(Yiz a en bs tx msg fence first X R(YbN _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
+ intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+ intros q Small;apply Outside;left;lia.
- intros ptr0 len I _ q C0.
destruct R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr0 len I)as(_ & _ & Top0).
change(w2n hp<=scratchStart)in Lim;apply Outside;left;unfold YA in C0;lia. }
assert(EndStep:forall v,Yl y=Yl v ->
YmK s v bs pl rows n bo arr tx log buf address msg fence first lo kb /\Yrk z v bs tx msg fence first ->
YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb /\Yrk a y bs tx msg fence first).
{ intros v E(L & H);split.
- exact(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After v y E L).
- exact(Ypv a z y _ _ _ _ _ Rel(Ypv z v y _ _ _ _ _ H(Yu6 v y _ _ _ _ _ E))). }
destruct(YaAu en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(EndStep z E(conj Dz(Yu6 z z _ _ _ _ _ eq_refl)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yei z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(EndStep last(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key Yfw ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgF a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yiz a en bs tx msg fence first owns R(YbN _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End QcJM.

Module Qc3w.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QDj QbJ9 QaPZ QhC Qf3 QaeS QvN QJ3 QWp QarQ QbjQ QeD Qa5C Qamx Qvg QDP Qas QT QU Qke Qb8 Qan Qap Qaj QaD Qhk QQ Qa6 QgR Qai QJ QaW Qac Qaa QmP QN QG Qa7.
Import QbeR QbTG QaVr QK8 QaKi QPW.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yjqd sel input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys Yby en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yl pre=Yl en ->Live ev rec a pre ->YHA en x ev ->
reached Yby en(Yh guestFn_get_account)g ->
Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
Ykz pre post bs tx msg fence first sel.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_ & ((Rz & Cz) & _) & _) & _).
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:YHA pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold YHA;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YbcE s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR pre ws bs item(proj1 Cx)Placed)as(Low & End).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
refine(Y1E pre z post _ _ _ _ _ sel eq_refl _).
refine(YhT pre g z _ _ _ _ _ sel _ _).
{ refine(Yad3 pre g _ _ _ _ _ sel(refund_memory pre g _)).
destruct Frame as(Gl & Dom & Byte & Words).
refine(conj Gl(conj Dom(conj Byte _)));intros q B;apply Words;intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+ assert(KeyArg:YdQ g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YaWC sel input ctxt s0 k g z val lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr).
+ assert(Key:Yb4 g bs tx msg fence first target).
{ refine(Yb2 en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yiz en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
destruct(YkJ g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(YcVP sel input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qc3w.
