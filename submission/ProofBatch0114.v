From Candidate Require Import ProofBatch0057 ProofBatch0002 ProofBatch0023 ProofBatch0091 ProofBatch0078 ProofBatch0080 ProofBatch0077 ProofBatch0084 ProofBatch0000 ProofBatch0054 ProofBatch0026 ProofBatch0067 ProofBatch0056 ProofBatch0092 ProofBatch0090 ProofBatch0006 ProofBatch0007 ProofBatch0065 ProofBatch0035 ProofBatch0014 ProofBatch0022 ProofBatch0034 ProofBatch0019 ProofBatch0095 ProofBatch0097 ProofBatch0093 ProofBatch0010 ProofBatch0063 ProofBatch0028 ProofBatch0081 ProofBatch0100 ProofBatch0103 ProofBatch0098 ProofBatch0109 ProofBatch0101 ProofBatch0036 ProofBatch0021 ProofBatch0085 ProofBatch0113 ProofBatch0108 ProofBatch0110 ProofBatch0024 ProofBatch0032 ProofBatch0013 ProofBatch0009 ProofBatch0047 ProofBatch0044 ProofBatch0102 ProofBatch0055 ProofBatch0039 ProofBatch0075 ProofBatch0089 ProofBatch0083 ProofBatch0073 ProofBatch0076 ProofBatch0088 ProofBatch0071 ProofBatch0062 ProofBatch0040 ProofBatch0011 ProofBatch0003 ProofBatch0086 ProofBatch0072 ProofBatch0064 ProofBatch0012 ProofBatch0025 ProofBatch0059 ProofBatch0096 ProofBatch0045 ProofBatch0066 ProofBatch0094 ProofBatch0082 ProofBatch0004 ProofBatch0046 ProofBatch0058 ProofBatch0037 ProofBatch0111 ProofBatch0106 ProofBatch0018 ProofBatch0001 ProofBatch0107 ProofBatch0105 ProofBatch0099 ProofBatch0053 ProofBatch0043 ProofBatch0070 ProofBatch0005 ProofBatch0074 ProofBatch0052 ProofBatch0068 ProofBatch0060 ProofBatch0051 ProofBatch0104 ProofBatch0079 ProofBatch0069 ProofBatch0038 ProofBatch0112 ProofBatch0029 ProofBatch0061 ProofBatch0049 ProofBatch0020.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
Module Qc7B.
Import Qce Qah QbV QbQH QbQI QbQG QbQN Q0s Qb8j Qb4L Qb8I QXS Qb6.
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
Import QN QQ Qwc Qar QT Qcv QoF Qdv.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QaR QbQv Qdb QY Qqz Qp6 QaD QbR0 Qac QJ QFz QcR Qhr FrameIterationWork QdY QwM Qpq Qag Qcr QU QhU QmY.
Import QbRA Qyq QbVo Qbak Qbal Qbav Qoc QbRF QoU Qb5S QHf Qb5 QcZ Qxb QaP QoT QaA QbVq.
Import HostMemory.
Import Qbaw Q8Y QbfG QblT Qbb5 QU6 QblS Qbm3.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhZJ(s t:S)msg:Yl t=Yl s ->YxB s msg ->YxB t msg.
Proof.
intros Frame Clear r p Edge Bad.
apply(Clear r p(Ygxx t s r p(eq_sym Frame)Edge)).
change(YJb(Yl s)p msg);rewrite<-Frame;exact Bad.
Qed.
Section StorageFinish.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=storage_layout start(F:=HostMemory.HostMemory).
Let Layout:= (fun x=>C x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
Definition YhZK(x y:S):Prop:=forall ep en z result,evaluate(epilogue_call,x)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu x YfN ep ->evaluate(YfN,ep)=(None,y) ->Yl en=Yl ep ->reached YfN ep Qcv.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcv.finish_body,en)=(Some result,z) ->forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yj en ptr 16=panSem.Word(n2w 2) ->Layout z/\G z.
Lemma YhZL(x y:S):YeA bs tx msg fence first x ->YxB x msg ->YhZK x y ->YgXz start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y.
Proof.
intros(_&_&Saved&_)Clear Create ep en z result Epi Test At Arm Same Visit Men Ge Ce High Exit Run.
right;split.
- intros child rec parent prev kind message rest Chain Link Kind.
exact(proj1(Saved rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Chain(or_introl eq_refl))))))).
- assert(Flow:(exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)).
{ destruct Exit as[(rv&Eq&_)|(ex&Eq&_)];[left;now exists rv|right;now exists ex]. }
split;[intros ptr Ptr Two;exact(proj1(Create ep en z result Epi Test At Arm Same Visit Flow Run ptr Ptr Two))|].
intros _(child&rec&parent&prev&rest&Chain&Overlap);exfalso.
apply(Clear rec parent);[exists child,rec,((parent,prev)::rest);exact(conj Chain(or_introl eq_refl))|now left].
Qed.
End StorageFinish.
End Qc7B.
Module Qc7C.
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
Import QbbU QbxA QbVr Q6P Qbx2 Q8Z QbiE Qyq QbVp QbNo Q96 Qbat Qar QY QyS Qa2 QU QBr QUT QmG QbQG QZ Qap QaF QnW QaD Qbn QQ QNY Qce Qac QN QEL Q8W QbbT Qwc QoF QbP.
Open Scope N_scope.
Local Example tail_registered:forallb(fun k=>call_global_check k(preserves_key k 8)push_address)(Yag true::YiF)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhZM(start s t:S)kb ev rec r bs pl rows n bo arr tx log buf address msg fence first lo(head:S)cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YIH,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow Layout Gs.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgZq s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yzo s x ev rec Slots Bank)as Bk.
assert(Sx:Ya5 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ytj push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
refine(YbI k _(Ybx k 8)push_address _ x z _(proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
split.
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(KeysT:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))tail_registered _ Kk)x z _(proj1 Mx)Push). }
eapply Yvb;[exact M|exact Dom|exact Be|intros;apply KeysT;now right|apply KeysT;now left| |exact Gs].
intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption. }
exact(YgMx start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s t(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx))
(eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))K
ltac:(intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption)Layout).
Qed.
Theorem YhZN(start head u v:S)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let builder:=BuilderKeyBuffer buf in
let lo:=w2n packet+96 in
let Good:=fun s:S=>YfB s bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhJN head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(Yzs,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v.
Proof.
intros builder lo Good Before After Mu Fr Low Gap Above Ch Pl Bo(Gu&Iu&Bank&Cu&Pu&Logs&Fu&ReservedLog&Clear&Capacity)Arm Ok Lu Active.
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YF in E,A.
rewrite A in E;injection E as<-;exact Clear. }
pose proof(Y6Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YpG Ydb YIH _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yg0p head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(Gc&Ic&Fields).
assert(Bc:Ylj c parent previous).
{ apply(Yzo u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YAi;cbn in Hit|- *;tauto. }
pose proof(YQ _ _ _ _ Succ Mu)as Mc.
destruct(YhJ9 start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
u c child parent previous Mu Fr Above Ch Iu Cu Pu
Logs Fu Active Lu Succ)as[Lc|Conflict];[|contradiction].
exact(YhZM start c v kb parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop Before After Mc Fr Low Gap Bc Ic Tail Ok Lc Gc).
Qed.
Lemma YhZO(start head mid u v:S)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let lo:=w2n packet+96 in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(Yfn mid parent previous) ->YhJN head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(Yzs,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v.
Proof.
intros lo Before After Mu Fr Low Gap Above Ch Pl Bo Frame Ready Arm Ok Layout Live.
refine(YhZN start head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
Before After Mu Fr Low Gap Above Ch Pl Bo Ready Arm Ok(YgMy start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After mid u parent previous Frame Layout)_).
destruct Ready as(_&Ix&_&_&_&_&_&Res&_).
assert(Unique:forall e,YF u e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as A;unfold YF in E,A;rewrite A in E;now injection E. }
split;intros ev E;rewrite(Unique ev E);[exact Res|].
exact(switch_packet_live mid u parent previous bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Frame Before After Live).
Qed.
End Qc7C.
Module Qc7D.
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
Import QcI Qjp Qc6n QblR QbwT Qc6L Qc7C QbxA Qbg3 Qc02 Qc6o QhH Qp6 Qbfy Q7h Qc6m Qbfx QU6 QbNb Qyq QbVo QbVp QblT Qar QY Qag Qjr Qcc Qcv Qv3 Qr8 QbQG QaF QaD QbG QJv QQ Qab QJ Qac QaS Qaa QN QG QcJ QbNn Qqz Qwc.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YhZP input ctxt s0 k start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Yka before en ->YxB before msg ->
(exists ws item,YaC before ws item/\YaC en ws item) ->YCr bs pl rows n bo arr tx log buf msg fence first en ->YrH before en child rec parent prev(n2w 2)message rest ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->mapped en ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start Qcv.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
(forall sn mid,Yl sn=Yl en ->evaluate(Ycs,sn)=(None,mid) ->returned_deposit en sn mid child message ->Yj mid child 160=panSem.Word(n2w 0) /\
(forall low,YaJ low(globals en) ->YaJ low(globals mid)) /\
((exists L,Ybw en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\
~Ybw mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\
(exists ws item,YaC en ws item/\Ycf mid ws bs/\Yks pl bs msg item/\
YbG mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->YhXz head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M D Boot Root Result Cache(sn&mid&u&last&Site&Frame&K&Ch&Ms&Pre&Gm&Mm&Records&Replay&High&Keys&Choice&At&Child&Kind&Msg&Shift&Dispatch&End&Mark&Mem&Saved).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root At)as StartU;rewrite Boot in StartU.
destruct(Yez input ctxt s0 k _ _ u(strlit "evm_empty")D StartU(or_introl eq_refl))as(e0&Empty0).
pose proof Target as(_&_&_&_&_&_&_&ParentFrame&_).
assert(Arms:forall t o,evaluate(Yi7,u)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t).
{ intros t o PrefixRun Flow.
destruct(YhI6 _ en u t child e0 o At Kind Child Empty0 PrefixRun Flow)as(p&v&Name&Which&Seen&Run&FrameV).
set(x:=set_var(strlit "empty")(ValWord e0)u)in*.
assert(Eq:Yl x=Yl u)by reflexivity.
enough(BothEnd:storage_layout start v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v).
{ exact(conj(Yjj start v t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After FrameV(proj1 BothEnd))
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v t FrameV(proj2 BothEnd))). }
assert(Cell:Yj u child 160=Yj mid child 160).
{ unfold Yj;rewrite(f_equal memory Shift:memory u=memory mid);reflexivity. }
rewrite Cell in Which.
{ destruct Choice as[F|(Z&Ret&Rest)],Which as[(F' &P)|(Z' &P)];try contradiction.
- subst p.
pose proof Parked as(_&ev&r&par&pr&tag&m& (_&_& (empty&Empty) &_) &_).
pose proof Target as(_&_&_&Fr&_&_&_&_&_&Act&_).
assert(Me:mapped sn)by(change(mapped(Yl sn));rewrite Frame;exact M).
assert(Ae:YF sn child)by(change(YF(Yl sn)child);rewrite Frame;exact Act).
assert(Ee:FLOOKUP(globals sn)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal globals Frame:globals sn=globals en);exact Empty).
pose proof(YhYe start before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest
Parked Target sn Before After Layout ParentLive Frame)as Seed.
destruct(YhYh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
start kb en parent en sn mid child message empty(proj1 M)Me(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre(Yjj start en sn bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Layout)Seed)as[Returned|(Post&State&Grow)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
destruct(YgmC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en sn mid child message empty(proj1 M)Me(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_&Protect&_)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
refine(proj1(YhYi start before en mid x v o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches M Mm Gm Replay(YgmD en sn mid child Frame Protect)Parked Target High State _(eq_trans Eq Shift)(Ygld en u x parent prev bs tx msg fence first Eq Saved)Before After Post _(path_mapped _ _ _ _ M Seen)Name Run Flow)Pl Bo).
+intros low Al;apply Grow;rewrite(f_equal globals Frame:globals sn=globals en);exact Al.
+exact(YhYf before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)child rec parent prev message rest
Parked Target mid High State).
- destruct(Cache sn mid Frame Pre Ret)as(_&Grow&Reduce&Prefix).
destruct Rest as(Live&Setter&Words).
pose proof Prefix as(ws&item&Old&_&_&New).
pose proof(YhJO start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow(eq_trans Eq Shift)(Ygld en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_&_&_&_&Bottom&Room&Ahead&Fr&Gap&_).
subst p.
assert(Both:storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\
packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)).
{ apply NNPP;intro Damage;apply Reduce;exact(YhO2 start before en mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
child rec parent prev message rest Parked Target High Layout ParentLive Prefix Damage). }
refine(YhZO start head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
Before After(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo(eq_trans Eq Shift)Ready Run Flow(proj1 Both) (proj2 Both)).
} }
enough(BothEnd:storage_layout start last bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last).
{ exact(conj(Yjj start last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym End) (proj1 BothEnd))
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last z(eq_sym End) (proj2 BothEnd))). }
change(evaluate(Seq Yi7 Yi6,u)=(Some result,last))in Dispatch;rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yi7,u))as[[q|]t]eqn:Body in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Body).
+exact(Arms last _ Body(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YQ _ _ _ _ Body Mu)as Mt.
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,u)(proj1 Mu)dispatch_before_release_check None t Body);exact(proj1 Saved). }
destruct(Arms t None Body(or_introl eq_refl))as(Lt&Gt).
split;[|exact(Yg0k head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t last parent _ Mt ParentFrame Ev Dispatch Gt)].
exact(YgN0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After t last parent _
Mt ParentFrame Ev Dispatch Lt).
Qed.
End Qc7D.
Module Qc7E.
Import Qcz QdD.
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
Import QIx QblR QblZ Qc6I Qblc Qc6L QbbB Qc7D Qc6K QbjG Qc7B Qp6 QbVs Q6P Qwc Q8Y Qqz Qc6q QU6 Qyq QbVo QblT QY QT Qav Qan FrameIterationWork QaD QQ Qa6 Qab Qai QJ Qac Qaa QN QG QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhZQ input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let lo:=w2n packet+96 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys Ybu mid ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->Yl mid=Yl(dec_clock x) ->clock mid<=clock x ->G mid ->Yg8 bs pl rows n bo arr tx log buf address msg fence first lo mid ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->YAA bs pl rows n bo arr tx log buf address msg fence first lo start x ->YeA bs tx msg fence first mid ->YxB mid msg ->YfB mid bs pl rows n bo arr tx log buf address msg fence first lo ->forall y,YhZK start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb mid y.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr X Cut Gmid L Cmid Bx Rmid Clear Logs
y ep en z result Epi Test ArmPath Arm Same Visit Flow Run ptr Ptr Two.
pose proof(path_mapped _ _ _ _ Mstart(Yn _ _ _ _ _ _ Sys Path))as Mm.
change(Yl mid=Yl x)in X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-X;exact Mm).
pose proof(Ynu bs tx msg fence first mid x(eq_sym X)Rmid)as Ready.
pose proof(YhZJ mid x msg(eq_sym X)Clear)as Safe.
destruct(Ygx9 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid x(eq_sym X)Gmid)
(Yjj start mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym X)Cmid)Bx(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo mid(dec_clock x) (eq_sym X)Logs)Fit Before After Low Addr X Epi Test Same)as(M&Ge&Ce&H&R&Cache&_).
pose proof Bx as(Sep&Bank&Joint).
destruct(YYN start x ep en Bank Test Same H)as(child&rec&parent&prev&kind&message&rest&Target).
pose proof Target as(Chain&Link&_&_&_&_&_&_&_&_&Cur&_&_&Tag&_).
rewrite Cur in Ptr;injection Ptr as<-;rewrite Tag in Two;injection Two as ->.
pose proof(YgxC start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same)as Parked.
pose proof(YhXv start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en child rec parent prev(n2w 2)message rest Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same Target)as ParentLive.
pose proof(YgsY bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mm L Before After Low Addr Epi)as Restore.
pose proof(YgG x mid en tx msg(Ygw x mid tx msg X)
(YgG mid ep en tx msg Restore(Ygw ep en tx msg Same)))as Calls.
pose proof(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ ArmPath Visit))as Here.
assert(Matched:Yj x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YgYi x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:Yg8 bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws&item&L0&_&_&_&_&_&_&prior& (rn&Data) &Base).
exists prior;split;[now exists rn,L0|exact Base]. }
refine(YhZP input ctxt s0 k start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result Pl Bo Bx H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M D eq_refl(Yn _ _ _ _ _ _ Sys Here)Flow _ _).
{ intros sn post Frame Pre Ret.
destruct(YhXy x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS&MatchS&ExS).
exact(YhYk kb input ctxt s0 k lower sys head x en sn post bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
D Mstart(Yae guestAst _ s0 D)Sys Here
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(YhY0 input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Mstart(Yae guestAst _ s0 D)Sys Here
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
Qed.
End Qc7E.
Module Qc7F.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QkL QbMn QXe Qar QY QT Q2P QU QLX Qsq Qr8 QZ QaD QgU QkZ QQ QgH Qab Qbs QJ Qac Qb9 Qb2y Qb89 QbL4 Qi5 QiN QajH Qm3 QaR QN Qaq Qas QG Qaz QaQ Qae QeQ Qcp Qad QbW4 Qbac.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition protected_regions {F}(s t:state 64 F)bs tx msg fence first:Prop:=YeT s t bs tx msg fence first/\
forall extra,Y7 s bs tx msg fence first extra ->forall b len x,extra b len ->w2n msg+176<=w2n b ->YB b len x ->memory t x=memory s x.
Lemma YhZR {F}(s u t:state 64 F)bs tx msg fence first:protected_regions s u bs tx msg fence first ->protected_regions u t bs tx msg fence first ->protected_regions s t bs tx msg fence first.
Proof.
intros(A&K)(B&L);split;[exact(Yqf s u t _ _ _ _ _ A B)|].
intros extra Rt b len x O Low Cell;destruct(A extra Rt)as(more&Ru&Inc).
exact(eq_trans(L more Ru b len x(Inc b len O)Low Cell) (K extra Rt b len x O Low Cell)).
Qed.
Lemma protected_frame {F}(s u t:state 64 F)bs tx msg fence first:Yl t=Yl u ->protected_regions s u bs tx msg fence first ->protected_regions s t bs tx msg fence first.
Proof.
intros E(A&K);split;[exact(YuG s u t _ _ _ _ _ E A)|].
intros;rewrite(f_equal(@memory _ _)E:memory t=memory u);eapply K;eassumption.
Qed.
Theorem YhZS {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->Ybw s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yi guestFn_jset)s/\
evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yi guestFn_jdel)s/\
evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->protected_regions s t bs tx msg fence first.
Proof.
intros Ms Facts Before After Slot T K Cases;split.
{ exact(YgXP start s t bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret Ms Facts Before After Slot T K Cases). }
intros extra Rt base len x Item Low Cell.
destruct Facts as(prior& (rn&N&_&D&_&R&O&_) &_).
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:Y7 s bs tx msg fence first owns)by exact(YqH s bs tx msg fence first extra _ Rt R).
assert(Old:owns base len)by now left.
assert(Outside:forall hp,Yo s hp ->w2n x+8<=w2n hp/\~(w2n log<=w2n x<w2n log+YJ)).
{ intros hp H;destruct Pair as(top&old&fresh&warm&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Bounds base len Old);unfold YB in Cell;lia. }
assert(Own:owns log YJ)by(right;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDE QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgXO s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
assert(Buf:owns(YE bs)64)by(right;left;left;unfold Ybq;right;right;right;left;left;left;split;reflexivity).
destruct(Yf2t en fin bs tx msg fence first(Build_record_table 64 52 56 8)tab(YE bs)value rv owns
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)
(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (Yfxo en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)Se Te Ke Ve Ev)as(_&Words&_).
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin), (Words base len x Old Cell).
destruct(Outside hp H);apply Jf;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(Yfse QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
now rewrite Mem.
+destruct(YgXO s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x(or_introl(proj1(Outside hp H))) (proj2(Outside hp H)))).
refine(proj1(proj2(Yf2G en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields(Build_record_table 64 52 56 8)tab rv owns ltac:(intros;now right)Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te Ev _))base len x Old Cell).
intros _ h q _((_&Field) &_)Ready;change(Yj en tx 64=Word(Yx q))in Field;rewrite Se in Field.
assert(q=r)by(apply(Ya8 en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End Qc7F.
Module Qc7G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QkL QbW4 QDN Qbac QbMy Qar QU QIS Qvl Qr8 Qh2 QaD QQ QiF Qaf Qao QbLA QJ QN QG Qaz Qay Qamr Qc7F.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Theorem YhZT {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=YfyA::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya u(strlit "k")(YE bs) ->Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->protected_regions u t bs tx msg fence first.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeXY u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy9 u f YfyA rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcN u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(protected_frame u z(empty_locals(set_locals(locals u)z))_ _ _ _ _ eq_refl _).
refine(YhZR u en z _ _ _ _ _ _ _).
{ split;[|intros;reflexivity]. intros owns R;exists owns;split;[exact(YWa u en _ _ _ _ _ owns eq_refl R)|auto]. }
refine(YhZS start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiF.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXa)as ->.
destruct(Yfsk false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXb)as ->.
right;exact(conj Visit Body).
Qed.
End Qc7G.
Module Qc7H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QbI Qbe QaB QkL QbW4 QDN QbN0 QbHo QbEj QbgJ Qd0 Qar QY QT Q2P QU QtW QdI Qsq Qr8 QmI Qh2 QaD QQ Qa6 Qaw Qxn Qab Qbs QFp QiF QJ Qac QbgK Qaa QaR QN SiteTracker QG Qaz Qbv QFs Qae Qad.
Import QzJ Qc7F Qc7G Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Theorem YhZU {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start YAj e ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YAj,e)=(Some(panSem.Return ret),t) ->protected_regions e t bs tx msg fence first.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YE2 in Hi;lia).
cbn[YAj Yi guestFn_set_transient_storage body]in Run.
destruct(YwB YAj e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh2.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXe)as ->.
destruct(Yjw(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YED(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(YwB _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbV 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDw e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(Pair2:protected_regions e x2 bs tx msg fence first).
{ split.
2:{ intros extra Rt b len x Reg Low Cell.
destruct Rt as(_&_&_&_&_&_&_&_&TFp&FMp&_).
unfold YB in Cell;apply W;lia. }
intros extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 e bs tx msg fence first owns)by exact(YqH e bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(G:globals x2=globals e)by exact(eq_trans G2 G1).
refine(Ygn5 e x2 bs tx msg fence first h h owns(YE bs)64 RO Hp _ Al(conj(N.le_refl _)Hi) (or_introl Early)ltac:(lia)_ _ _(eq_trans Dom2 D1) (eq_trans B2 B1)_).
- unfold Yo;now rewrite G.
- exists(YE bs),64;split;[|lia]. right;left;left;unfold Ybq;right;right;right;left;left;left;split;reflexivity.
- now rewrite G.
- now rewrite G.
- intros;apply W;lia. }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Move:forall x y,Yl y=Yl x ->protected_regions e x bs tx msg fence first ->protected_regions e y bs tx msg fence first)by(intros x y;apply protected_frame).
eapply(Move t2);[reflexivity|].
destruct(YfiX _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(YhZR e x2 t2 _ _ _ _ _ Pair2 _).
exact(YhZT start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(YwB _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y8S _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnN in D.
injection D as<-;injection E as<-;apply YeN7;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YwG x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(YhZR e x2 t4 _ _ _ _ _ Pair2 _).
refine(YhZR x2 x5 t4 _ _ _ _ _ _ _).
+split.
2:{ intros own R0 b len x Reg Low Cell.
destruct R0 as(h0&_&_&_&Ptr0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Ptr:Yo x2 h).
{ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
unfold Yo in Ptr0,Ptr;rewrite Ptr in Ptr0;injection Ptr0 as<-.
specialize(Bounds b len Reg);unfold YB in Cell;apply Keep;lia. }
intros owns R0;exists owns;split;[|auto].
refine(Ytw x2 x5 _ _ _ _ _ owns h stop R0 _).
constructor.
*unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
*unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
*unfold stop,Yab;apply aligned_align.
*lia.
*apply RestG;discriminate.
*apply RestG;discriminate.
*exact(eq_trans D5 D4').
*exact(eq_trans B5 B4).
*exact Keep.
+exact(YhZT start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qc7H.
Module Qc7I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QiX Qei Qbe QkL QbYA QCV QbN4 Qwd QOZ QbN2 QDN QbHn Qbac QbgL QbN1 QbHq QbNW QbHp Qar QY QT Q2P Qa2 QAS Qr8 QZ Qap QFy Qh2 QaD QaU Qgv Qor QQ Qa6 QB2 Qfb Qxn Qab Qbs QdT QiF QJ Qah QhC QbgK Qb53 Qaa Qm3 QaR QN QvT SiteTracker QG QEL QkJ Qaz Qbv Qae Qad.
Import Qc7F Qc7H Qac Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YhZV {F}(h x:state 64 F)bs tx msg fence first ev rec addr:=protected_regions h x bs tx msg fence first/\cellP x ev rec addr(memory h addr).
Lemma YhZW {F}(h x y:state 64 F)bs tx msg fence first ev rec addr:Yl y=Yl x ->YhZV h x bs tx msg fence first ev rec addr ->YhZV h y bs tx msg fence first ev rec addr.
Proof.
intros E(R&C);exact(conj(protected_frame h x y _ _ _ _ _ E R)
(cellP_data x y ev rec addr _(f_equal(@Yy _)E)C)).
Qed.
Lemma YhZX {F}(s t:state 64 F)bs tx msg fence first:
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->YeT s t bs tx msg fence first ->protected_regions s t bs tx msg fence first.
Proof.
intros Keep Reg;split;[exact Reg|].
intros owns(hp&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)b len x O Low Cell.
specialize(Bounds b len O);unfold YB in Cell;change(w2n hp<=scratchStart)in Bound;apply Keep;lia.
Qed.
Theorem YhZY {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yi guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab) ->scratchStart<=w2n rec ->Yex ev rec addr ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->YhZV h t bs tx msg fence first ev rec addr.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_&
(hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
assert(Adr:YB tx 72(tx+n2w 64)%w)by(unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YB in Cell;change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\protected_regions h x bs tx msg fence first/\(forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ refine(YhZR h x y _ _ _ _ _ PairX _).
apply YhZX;[intros;now rewrite(f_equal fst E:memory y=memory x)|].
intros owns Rt;exists owns;split;[|auto].
apply(Yi0 x y _ _ _ _ _ owns Rt D B);intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(Yyr x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
assert(Id:protected_regions h h bs tx msg fence first)by(split;[intros owns Rt;exists owns;auto|intros;reflexivity]).
refine(Y06(Yi guestFn_op_tstore)h P Move YKE _ M tstore_checked r t(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ refine(YhZR h x z _ _ _ _ _ PairX _).
apply YhZX;[exact LowW|].
intros owns Rt;exists owns;split;[|auto].
pose proof Rt as(top&_&_&_&Ptr&A&Lim&_).
refine(Ytw x z _ _ _ _ _ owns top top Rt _).
constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YCq _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YwG x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbV 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7n x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+refine(YhZR h x z _ _ _ _ _ PairX _).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
split.
2:{ intros extra Rt base len a O Above Cell;unfold YB in Cell.
destruct Rt as(_&_&_&_&_&_&_&BTp&TFp&FMp&_).
apply Words;right;lia. }
intros extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 x bs tx msg fence first owns)by exact(YqH x bs tx msg fence first extra _ Rt RM).
exists owns;split;[|intros;now left].
pose proof RO as(top&_&_&_&Ptr&A&Lim&_).
refine(Ygn5 x z bs tx msg fence first top top owns kb 32 RO Ptr _ A(conj(N.le_refl _)Lim) (or_intror Kgap)ltac:(lia)_ _ _ D B Words).
*unfold Yo;now rewrite G.
*exists(n2w 88),(w2n bs+80-88);split;[right;left;left;unfold Ybq;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
*now rewrite G.
*now rewrite G.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YNO x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current(YJy x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeXn h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(YfiZ h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YNO x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current(YJy x z ev rec Fr Gap(YfiV x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QvT.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXo)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(YfyD start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiF.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfzt bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+refine(YhZR h x z _ _ _ _ _ PairX _).
refine(YhZR x en z _ _ _ _ _ _ _).
{ split;[|intros;reflexivity]. intros owns Rt;exists owns;split;[exact(YWa x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(YhZU start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiF.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qc7I.
Module Qc7J.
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
Import QkL QbW4 Qij QcI QGo Q0x Qjp QCV QhH Qxl QbMY QDN Qyq QbUt QbNW Qc7F Qc7I Qar QY QT Qag QU QUe Qe5 Qd2 QRq QGZ QayV QayU QAS QGc Qr8 QaJ Qap QayX Qwo QaD Qaww QaU Qgv QQ Qbk Qxn Qab Qai QaE Qce Qaf Qc2 QJ Qac Qah QoF Qil Qaa Q8D QN QGf Qdv QG Qat QaQ Qgx Qae Qea.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Theorem YhZZ input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya5 s ev rec ->Yb1 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->Yex ev rec addr ->YeF ev rec addr ->cellP s ev rec addr(memory s addr) ->
(exists w q,YaC s w q/\YaC t w q) /\
protected_regions s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows)Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeYF input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as<-;rename K0s into Key.
destruct(YKh input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
split.
{ exists ws,cache;split;[exact(proj1 Prefix)|].
set(Post:=Ycf t ws bs/\YbG t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Yl2 ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya5 t ev rec).
2:{ destruct Result as(_&Qt&_);exact(proj1(proj2(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)))). }
refine(Y8e Q KeepQ main sys s t ev rec 93 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lo Before After _ Call).
intros h y r Hit Eq Body Good.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(Yh7 s h ev rec(f_equal(@Yy _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yfzu start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&Py&Saved&St).
split;[exact Ry|split;[|exact St]].
destruct(YgLR start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r ws cache
ltac:(lia)ltac:(lia)Sep(conj(Yoi s h ws bs Eq Placed) (YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix))M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Py0&Cy).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yar _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 Ms)eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(Yhe y t ws bs cache kb pl rows n bo arr tx log builder msg fence first Cy Py0).
intros;apply Words;assert(LimHp:w2n hp<=scratchStart)by exact Top;lia.
-
exact(YxV ws cache kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}
set(op:=93).
rename Key into Kbuf.
assert(Byte:List.In op YA5)by(unfold op;cbn;auto 9).
set(en:=YaZ s(n2w op)).
pose proof(YiN _ sys s t _(proj1 Ms)Path Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yi(Yt7 op))h ->Yl h=Yl s ->evaluate(Yi(Yt7 op),h)=(r,y) ->Yaf r ->YhZV s y bs tx msg fence first ev rec addr).
{
intros h y r Hit Eq Body Good.
change(reached main sys(Yi guestFn_op_tstore)h)in Hit.
change(evaluate(Yi guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(Yh7 s h ev rec(f_equal(@Yy _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yy _)Eq)Cell)).
destruct(YhZY start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)as(Reg&Cy).
split;[|now rewrite Mem in Cy].
refine(YhZR s h y _ _ _ _ _(protected_frame s s h _ _ _ _ _ Eq _)Reg).
split;[intros owns Q;exists owns;auto|intros;reflexivity]. }
clear - en op main BodyCell Ms Dispatch Fetch Call Byte Fr Gap Lo Hand.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YhZV s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main sys en z op _ _ ret(YFW op Byte)(YFV op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(YhZW s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main sys en z op _ _ exn(YFW op Byte)(YFV op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(YhZW s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaL YI YA s)as(kk&W).
destruct(Yha s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&WorkDispatch& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(protected_frame s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YQ _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(protected_frame s u t _ _ _ _ _ End _).
refine(YhZR s z u _ _ _ _ _ Reg _).
destruct(YtI entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
apply YhZX;[intros;apply Words;lia|].
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(Ytw z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qc7J.
Module Qc7K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbEh Qsq SiteTracker Qao QdT Qfb QaU Qaz Qbv Qa6 QiF QJ QT QQ QaI QaQ QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbHo QAS Qap Qh2 QvT.
Import QbHn QbHp QKY Qwd QB3 QdN QhC QbBg Qbe QB2 Qor Qah Qbn.
Import QJb Qj2 Qgq Qfa Qei QZ QFy.
Import Qab QY Qaa QbHq Qgv QkJ QbK Qd3 Qpi Qe0 QeF Qam QaF QkM QdZ.
Import ListNotations.
Lemma YhZa {F}(x y:state 64 F)ev rec l:Yy y=Yy x ->placeP x ev rec l/\Yad x ev ->placeP y ev rec l/\Yad y ev.
Proof. intros E(A&B);exact(conj(placeP_data x y ev rec l E A)(Yem x y ev E B)). Qed.
Lemma YhZb {F}(x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->placeP x ev rec l/\Yad x ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->placeP z ev rec l/\Yad z ev.
Proof.
intros Fr Gap((Live&Pl&Cell) &Buf)Keys Words.
pose proof(YcE x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->Yj z ev i=Yj x ev i).
{ intros i I;unfold Yj;apply Words;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(YJy x z ev rec Fr Gap Keys(fun a K=>Words a ltac:(lia))Live)|split].
+intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+now rewrite Same by lia.
- apply(YiV x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold YmO in I;lia|exact Buf].
Qed.
Theorem YhZc {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb l r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->placeP h ev rec l/\Yad h ev ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->placeP t ev rec l/\Yad t ev.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YfJh(Yi guestFn_op_tstore)h(fun x=>placeP x ev rec l/\Yad x ev)
(fun x y H _ _ W=>YhZa x y ev rec l H W)YKE _ M tstore_checked r t
Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At(Bank&Meter)En Body Flow.
split;[exact(Y3R _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex&Cur&Empty&Sx).
unfold YcH in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+exact(Yddp x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(Yddq(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Flow(Yem x _ ev eq_refl Meter)).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args b ls rt(proj1 Mx)En)as(-> &Width).
exact(Yddr(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Flow(Yem x _ ev eq_refl Meter)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbV 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(YhZa x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YhZb x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(YhZb x z ev rec l Fr Gap W).
+exact(YfiV x z args b ls rt o(Yc2 _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YfiZ h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End Qc7K.
Module Qc7L.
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
Import Qwk QiM QKY QVo QbSR Qar QJ9 QT Qkd Qgd Qj2 Qan Qe7 QaJ QnW QbSS QgB QaU QtV Qqv QQ QbS QbO Qbk Qab Qai QaE QCS QJ Qil Qaa QN QkC QG Qat Qf9 Quh Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Import QbHq QGZ QAS QGc FirstDirectRows QB3 Qap QaI Qbv Qaz QaD Qa6.
Import Qah Qac Qe5 Qgx QbSV Qc7K Qgv QbK QDl Qpi Qd3 Qb0 Qt2 Qd2 QY QZ.
Theorem YhZd {F}(s t:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first kb:mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l/\Yad s ev ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->placeP t ev rec l/\Yad t ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP Yh(strlit "op_tstore")=Some([],(Yi guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(YaZ s(n2w 93)))).
pose proof(YhM s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,YaZ s(n2w 93))=(r,z) ->Yaf r ->placeP z ev rec l/\Yad z ev).
{ intros z r Step Good.
refine(YyT(YaZ s(n2w 93))z _ _ _(fun x=>placeP x ev rec l/\Yad x ev)r tstore_route(Yxg _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq;exact(YhZa x y ev rec l Eq).
- intros y o Body Flow.
exact(YhZc h y bs pl rows n bo arr tx log builder msg fence first ev rec kb l o
Ms Ready(proj1(proj1(proj1(proj1 Live))))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
split.
2:{ refine(proj2(YdeP s t ev rec _ Fetch Ms Fr Gap(conj(proj1(proj1(proj1 Live)))(proj2 Live))_ Run)).
intros z r Step Good;destruct(Action z r Step Good)as((St&_) &Buf);exact(conj(proj1 St)Buf). }
set(en:=YaZ s(n2w 93)).
rename Ms into M;rename Run into Call.
destruct(YaL YI YA s)as(kk&W).
destruct(Yha s t(n2w 93)kk(proj1 M)Fetch Call W)as(z&j&Cost& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj1(Action z _ Run Logic.I)).
- destruct(proj1(Action z _ Run eq_refl))as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yep u t ev rec(f_equal(@Yy _)End)(Y7o entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End Qc7L.
Module Qc7M.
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
Import QkL QcI QoU QbT7 QbY6 QfM Q6P QgR QbRc QbXw Qyq QblW QbXL Qar QO6 QY QT QUe Qan QbQG Qn9 QaJ QZ QfQ QaF QaD QoT QQ QaK QbO Qbk Qs5 Qai QJ Qaa QaR QN QG QaQ Qea QbNr QbT3 Qap Qaq Qfa Qc7F Qc19 Qqv Qes Qkk QeN QwS QiJ QoS Qgv Qj2 Qgq Qae.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Import QkL.
Theorem YhZe {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:mapped s ->evaluate(YA,s)=(None,t) ->nested_frames root stack((ev,rec)::tail) ->Yo s hp ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YeT s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yev s p b len ->forall x,YB b len x ->memory t x=memory s x) ->placeP t ev rec l ->Yd1 s t ev rec ->
(forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp(Stack&Pack&_) (owns&R&Own)Pass Heap(Exec&Place)Obs Hot.
pose proof Pack as(Act&Tl&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_).
assert(High:forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
{ intros x H;apply Obs;split;[now right|intro E;rewrite E in H;rewrite Yq in H by(pose proof(w2n_lt ev);lia);lia]. }
assert(Keep:forall p r,List.In(p,r)((ev,rec)::tail) ->forall x,Yed s p x ->memory t x=memory s x).
{ intros p r I x Cell.
assert(Full:Ycu s p r)by exact(YfAT s ev rec tail Act Tl p r I).
assert(Pr:YH p).
{ destruct I as[E|I];[injection E as<- <-;exact Fr|exact(proj2(YlG _ _ _ _ _ N p r I))]. }
destruct(YfAC s p r hp(YeM s p r Full)Hp Pr x Cell)as[H|H].
- destruct(YJH s p r hp x(YeM s p r Full)Pr Hp Cell H)as(b&len&Seg&C).
exact(Heap p r I b len Seg x C).
- destruct I as[E|I].
+injection E as<- <-;apply Hot;[exact Cell|pose proof(YcE s ev rec Stack);lia].
+destruct(YlG _ _ _ _ _ N p r I)as(A&_);apply High;lia. }
split.
- split;[exact Exec|split;[|exact Place]].
exact(YSD s t root stack ev rec tail hp N Pack Hp D(YhPv s t M Run)
(Keep ev rec(or_introl eq_refl))High(fun p r b len I=>Heap p r(or_intror I)b len)).
- split;[|exact Obs].
destruct(Pass owns R)as(more&T&Add).
exists more;split;[exact T|].
intros p r I b len Seg.
pose proof(YfIk s t p r b len(YfAT s ev rec tail Act Tl p r I)(Keep p r I)Seg)as Old.
destruct(Own p r I b len Old)as(O&B);exact(conj(Add b len O)B).
Qed.
Theorem YhZf {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:mapped s ->evaluate(YA,s)=(None,t) ->nested_frames root stack((ev,rec)::tail) ->Yo s hp ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->protected_regions s t bs tx msg fence first ->placeP t ev rec l ->Yd1 s t ev rec ->
(forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp Inv Chain(Pass&Safe)Place Obs Hot.
refine(YhZe s t root stack ev rec tail l bs tx msg fence first hp
M Run N Hp Inv Chain Pass _ Place Obs Hot).
destruct Chain as(owns&R&Own);intros p r I b len Seg x Cell.
destruct(Own p r I b len Seg)as(A&B).
exact(Safe owns R b len x A B Cell).
Qed.
End Qc7M.
Module Qc7N.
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
Import QkL QbW4 Qij QcI QGo Q0x Qjp QCV QhH Qxl QbMY QDN Qyq QbUt QbNW Qc7F Qc7I Qar QY QT Qag QU QUe Qe5 Qd2 QRq QGZ QayV QayU QAS QGc Qr8 QaJ Qap QayX Qwo QaD Qaww QaU Qgv QQ Qbk Qxn Qab Qai QaE Qce Qaf Qc2 QJ Qac Qah QoF Qil Qaa Q8D QN QGf Qdv QG Qat QaQ Qgx Qae Qea QZ Qc7J QbSV Qc7L Qc7M QbXw QO6 QfQ Qs5 Qe7 Qqv QbK QbO.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Theorem YhZg input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya5 s ev rec ->Yb1 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->nested_frames root stack((ev,rec)::tail) ->Ydw s ev ->rj_inv s ev rec tail l bs tx msg fence first s ->Yad s ev ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL Layout Fetch Call N Align(X&C&_)Buf.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeYF input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as<-;rename K0s into Key.
destruct(YKh input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&HiKey).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof X as(Exec&Packet&Place).
destruct(YhZd s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap(conj(conj Exec Place)Buf)R Key Low88 ltac:(lia)Before After Journal Cap K0 Order Fetch Call)as(Post&Bt).
destruct(YgGP s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap(conj Exec Align)R Key Low88 ltac:(lia)Before After Journal Cap K0 Order Fetch Call)as((_&Obs) &_).
split;[|exact Bt].
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n hp<=scratchStart)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Packet)as Full.
assert(KeepOwned:forall x,Yed s ev x ->scratchStart<=w2n x ->protected_regions s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YEw s root stack ev rec tail l hp N X Hp Top x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YyH s ev rec hp x(YeM s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Top;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(YhZZ input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x
D M Base Sys Path Time U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)). }
refine(YhZf s t root stack ev rec tail l bs tx msg fence first hp Ms Call N Hp X C _ Post Obs(fun x A H=>proj2(KeepOwned x A H))).
destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj1(KeepOwned(ev+n2w 88)%w _ ltac:(rewrite Off by lia;change(scratchStart<=w2n ev)in Pf;lia))).
left;exists tab;split;[exact Name|now left].
Qed.
End Qc7N.
Module Qc7O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QoU QgR Qoc Qlw Q8Y QbjR Qbqy Qbr0 Qbqz QbSQ Qyq QbVo Qdb Qar QY QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF QbK Qaj QcM Qwo Qbx Qa1 QQ QaK Qcg Qab Qai QaE Qm9 QJ Qac Qaa QN QG Qat Qea.
Import QbuR Qc7N QfP QbXL QUe Qav QDN QaD QaQ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import Ast.
Import ListNotations.
Lemma YhZh input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=YfE start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yra head edge ->Yb1 x tx ->YkE x ->FLOOKUP(globals x)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(n2w 93)) ->Head y/\YbS start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Meter Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Ix0&W0&_).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(Yh78 input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
destruct(Y3X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YeL x On)as(w&G&Pos&Tick).
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YkU _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yae guestAst _ s0 D)as Base.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in TimeSys;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Fen:Yb1 en tx).
{ apply(YhK x en tx Fields);intros;reflexivity. }
pose proof(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof Len as(ws&item&items&_&_&_&_&_&_&Rows).
split.
- refine(YhZg input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb root stack tail l
D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1(proj1 J)))Fen Key Kpl PL Len Fetch Call N _ J Buf).
destruct Meter as(base&credit& (_&e&r0&Ev&_&Align&_) &_).
change(YF en e)in Ev;unfold YF in Ev;rewrite E in Ev;injection Ev as<-;exact Align.
- split.
+exact(YhEX input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1 J))Fen Rows(Y3X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))Fetch Call).
+right;intros old Ro.
assert(FloorT:forall tab,Yj en tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot;pose proof(Fen(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
exact(proj1(YgQx input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower first(n2w 0)address lo old
D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1(proj1 J)))FloorT Ro Fetch Call)).
Qed.
End Qc7O.
Module Qc7P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QoU Q6P QgR QfP QbuF Qoc QbuH Q8Y Qbv6 Qyq Qdb QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaD Qbx Qa1 QaK Qcg Qbk Qai QaE Qcr QJ QN QiR QG Qat Qea.
Import Qbv7 QbuS Qc7O QUe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Theorem YhZi start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lower<=cut ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yra head cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Yb1 x tx/\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yef=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhFW start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhEY ->YhFW start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhEK.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap PL Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)93)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(YhEZ _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeL x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(YhZh input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo
D U P Sys Path Time Floor Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Fields Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qc7P.
Module Qc7Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbpD Qhr QT QdY QU Qde FrameIterationWork Qba Qbx Q5L Qa1 QaK Qcg QaE QaC QbpE QJ Qac QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation system_body:= (Yi guestFn_process_unchecked_system_transaction).
 
Theorem YhZj {F}(head mid b ep last:state 64 F)rv:code head=Yh ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->reached driver head Ybu mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybu,mid)=(None,b) ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->evaluate(YfN,ep)=(None,b) ->exists z,Qbx.driver_prefix head z/\Yam Yap z=true/\Yl z=Yl b/\clock z=clock b.
Proof.
intros C Drive Hit Done Run Epi Arm.
destruct(Yh4T head mid C Hit)as(x&Past&On&Sel).
set(z:=YcQ(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YU,dec_clock x)=(None,z)).
{ unfold z.
change YU with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YfX Ybu)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(YfX,?st)]=>change(evaluate(YfX,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
assert(Guard:eval z Yap=eval x Yap).
{ pose proof(YfS0(strlit "go")YfX eq_refl _ _ _ Sel Logic.I)as K.
pose proof(YfS0(strlit "go")QdY.epilogue_call eq_refl _ _ _ Epi Logic.I)as Ke.
pose proof(YfS0(strlit "go")YfN eq_refl _ _ _ Arm Logic.I)as Ka.
unfold z;cbn[Yap eval];unfold YcQ;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals(dec_clock x))(strlit "done"));rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;rewrite Ka,Ke,K;cbn[Ya0 set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(prefix_next head x z Past On Step)as Next.
exists z;split;[exact Next|split;[|split;reflexivity]].
destruct(YaL YI driver head)as(k&Work).
destruct(YahW _ _ _ _ Drive Work)as(fin&j&Trace&_).
destruct(Yh4N head fin z j Trace Next)as(cost&Rest).
inversion Rest;subst;try assumption.
destruct(YeL x On)as(w&G&Pos&_).
match goal with H:eval _ Yap=Some(ValWord(n2w 0)) |- _=>rewrite Guard,G in H;injection H as EqW;contradiction end.
Qed.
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
Import Qc7Q QbpD Qp6 QbRF Qoc Qwc Qqz Qdb Qar Qhr QdY QU Qfa Qcv QhU QFz FrameIterationWork Qba Qbx Qa1 QaK QbO QJ Qac QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=Yg8(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition YhZk(start:state 64 F) (x y:state 64 F):Prop:=forall ep,evaluate(QdY.epilogue_call,x)=(None,ep) ->
(G ep ->Live ep ->Yka x ep ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu x YfN ep ->evaluate(YfN,ep)=(None,y) ->YbS start y ->
(exists next,Qbx.driver_prefix head next/\Yam Yap next=true/\
Yl next=Yl y/\clock next=clock y/\
YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)next) ->forall en,Yl en=Yl ep ->reached YfN ep Qcv.finish_body en ->G en ->Live en ->Yka x en ->
(forall z rv,evaluate(Qcv.finish_body,en)=(Some(panSem.Return rv),z) ->Yl y=Yl z ->YgB3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y) /\
(forall z exn,evaluate(Qcv.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg9s en \/YgB3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y)).
Theorem YhZl start x y last rv lower:code head=Yh ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->reached driver head Ybu x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybu,x)=(None,y) ->lower<=clock last ->
(forall pre,Qbx.driver_prefix head pre ->Yam Yap pre=true ->lower<=clock pre ->YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre/\YbS start pre) ->YhZk start x y ->YgB6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros C Run Hit Done Body Time Prefixes Sites ep Epi Ge Le Prot Kind At Arm.
destruct(YhZj head x y ep last rv C Run Hit Done Body Epi Arm)as(z&Trace&On&Eq&T).
pose proof(Yh4P head z lower ltac:(rewrite Run;exact Time)Trace On)as Strict.
destruct(Prefixes z Trace On ltac:(lia))as(Sep&Bank).
pose proof(Yt6 start z y(eq_sym Eq)ltac:(lia)Bank)as By.
split.
- destruct By as(ev&rec&tail&root&stack&X&Nest&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;exact(conj Fr(conj(YcE y ev rec X)(conj Gap(proj1 X)))).
- refine(Sites ep Epi Ge Le Prot Kind At Arm By _).
exists z;auto.
Qed.
End Finish.
End Qc7R.
Module Qc7S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb4M QiM Qdb QA6 QbP QeE QT Qag Qav Qb0 Qan QaJ Qba QaF QbK QcM Qoo Qbx Qa1 QQ QaK Qbk Qab Qai Qcw Qcr QJ QaV Qac QoF Qaa QN QEd QG QbH7 QEI Qae Qau Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import QbT3 QbV3 QbRF Qoc Qc7R Qlw Qfa QbO QbpD.
Theorem YhZm input ctxt s0 k sys head s t lower v hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yo s hp ->w2n hp<=w2n Yz ->Ycl s ->Ymy s v ->eval s Yaq=Some(ValWord(n2w v)) ->evaluate(YA,s)=(None,t) ->Ycl t/\
(forall key,List.In key YiF ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\
(forall key,List.In key Qb4M.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start main M U P Root Path At Time Prefixes H Lim(child&r&Fr&Lo&Gap&E' &R' &_)Kind Fetch Call.
pose proof(Yae guestAst _ s0 D)as Base.
destruct(YWJ start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Prefixes)as(Arena&_&rt&stack&ev&rec&tail&l&_& (X&_) &_&Buf).
pose proof(proj1 X)as(E&R&_);unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgFm input ctxt s0 k s t v ev rec hp D Site Kind(YSl start s M Base Site)Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St&Keys&W).
destruct memory_route_keys as(KT&KF&KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+exact(Keys key I).
+exact(Yar _ _(proj1 accounts_key_preserved)(YA,s)(proj1 Ms)KA _ _ Call).
+exact(Yar _ _(proj1 system_account_index_name)(YA,s)(proj1 Ms)KF _ _ Call).
- split;[exact(Yar _ _(proj1 system_keeps_builder_globals)(YA,s)(proj1 Ms)KT _ _ Call)|].
exact(conj(YR9 s t _ Ms Fetch(YgLi s v Kind)Call)W).
Qed.
Import Qqz Qwc Qp6.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Theorem YhZn start x y z:Qbx.driver_prefix head z ->Yam Yap z=true ->Yl y=Yl z ->clock y=clock z ->YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z ->YbS start z ->YhZk head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y ->YgB6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros Trace On Eq T Sep Bank Sites ep Epi Ge Le Prot Kind At Arm.
pose proof(Yt6 start z y Eq ltac:(lia)Bank)as By.
split.
- destruct By as(ev&rec&tail&root&stack&X&Nest&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;exact(conj Fr(conj(YcE y ev rec X)(conj Gap(proj1 X)))).
- refine(Sites ep Epi Ge Le Prot Kind At Arm By _).
exists z;exact(conj Trace(conj On(conj(eq_sym Eq)(conj(eq_sym T)Sep)))).
Qed.
End Finish.
End Qc7S.
Module Qc7T.
Import Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Q1y QbEt QkL QbW4 Qhe QbVB Qbih QHV Qwc QbgP Qee QbjP Qbip Qbfg Qqz QbgQ QDN Qar QY QT Qkd Qan Qr8 QZ Qaj QnW QaD QgB QaU Qqv QdE QdV QQ Qvv Qa6 QbO Qfq Qab Qai Qb5b QJ QaV Qaa QN QkC QG QEL Qea QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Theorem YhZo input ctxt s0 k sys h t r lower head root stack ev rec tail l bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first cm target address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Rows:=fun x:state 64 HostMemory=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
let body:=Yi guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ycv bs tx msg fence first h target ->Yb1 h tx ->let P:=fun s=>G s/\Rows s/\YeT h s bs tx msg fence first/\
rj_inv h ev rec tail l bs tx msg fence first s/\
Yet s bs pl rows n bo arr tx log builder msg fence first/\
exists a b,Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start builder G Rows main body Sys At U V Time Sponge Nib OriginHead Order PL B After O BA LowDir N Lim C Target TK Fields P Live Run End.
assert(Floor:w2n YG<=w2n bs)by lia.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(_&_&_&J0&Ix0&_).
refine(YgnD body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Gx&Rows0&Rec&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y F Gx)|].
split;[exact(YcN x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After F Rows0)|].
split;[exact(YuG h x y _ _ _ _ _ F Rec)|].
exact(conj(Yjq x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(YjZ x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(Yik x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Gx&Rows0&Rec&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
destruct(Ytj stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[exact(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y
Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(YewQ stmt x y fuel o Check Mx Call Flow)Words Gx)|].
split;[exact(YfgJ stmt x y ev rec fuel o bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Check Mx Fr St Call Flow B After Rows0)|].
split;[exact(YgNp stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(Ytp x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(YqR stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(ex_intro _ a(ex_intro _ b(proj2(Ysr stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid&Fee&Eq)Key(Gx&Rows0&Rec&J&Ix&a&b&L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeX en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
destruct TK as[Sep|TK].
{ assert(Mode:Yd6 en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Yf5 en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split;[exact(Ygrm input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v
D M Sys Visit U V Gx PL B ltac:(lia)O BA LowDir Sponge Nib OriginHead Kp Kb Key Get ltac:(lia))|].
split;[exact(YgLt input ctxt s0 k en z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor B After target Kp Kb Key Rows0)|].
destruct(Y6T input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split;[exact(Yqf h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(Yfb2 input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I&Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:Yb1 en tx).
{ apply(YhK h en tx Fields).
intros spec I;pose proof(YCz spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Ytj YtF h mid ev rec 2%nat None eq_refl(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YR6 h en bs tx msg fence first target Rec TK)as KeyE.
destruct(Ylf en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(Ygkf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&Linked&_&Protected&Pass&Marks&Words).
pose proof(YgnC en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split.
{ refine(proj1(Ygrw input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target v
D M Sys Visit U V Gx _ PL B After O BA LowDir Sponge Nib OriginHead Kp Kb Key Get ltac:(lia))).
destruct Rows0 as(prior& (rn&State) &Bound);exists prior;split;[exists rn,items;exact State|exact Bound]. }
split;[exact(Ygsn input ctxt s0 k lower sys en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items target v
D M Sys Visit U V Rows0 B After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(Yqf h en z _ _ _ _ _ Rec _);intros owns Own;exists owns;exact(conj(Pass owns Own)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End Qc7T.
Module Qc7U.
Import QlU Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbW4 QoU QbT7 QgR Qwc Q8Y Qee Qqz QbMY Qc7T QDN Qar QY QT Qkd Qan Qxq Qr8 QaJ QaF QnW Qwo QaD QoT QdV QQ QaK Qab Qai Qcr Qce QJ Qaa QN QG Qea QdX QbT3 QbmE.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Theorem YhZp input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,s)=(None,t) ->G s ->Live s ->YeA bs tx msg fence first s ->G t/\Ycl t/\Live t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low Fetch Call Before(prior& (rn&items&State) &Floor)Ready.
pose proof(Ykk input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(YWJ start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(_&_&root&stack&ev&rec&tail&l&N&X&C&_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(proj1 Ready ev E)as(cm&target&Ptr&Tgt&Key&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(Keep:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->G x ->G y).
{ intros x y[Eq|(Mx&Dm&Byte&Keys&Idx)]Words Gx.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx Words Gx). }
assert(Result:Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\G t/\Ya5 t ev rec).
2:{ destruct Result as((next& (count&End) &Bound) &Gt&StT).
split;[exact Gt|split;[exists ev,rec;auto|exists next;split;[exists count,items;exact End|exact Bound]]]. }
refine(Y8e G Keep main sys s t ev rec 71 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items(or_introl eq_refl)Hit Fetch Ms Fr Gap Lo B After _ Call).
intros h y result Visit Eq Run Good.
pose proof(f_equal(@memory 64 _)Eq:memory h=memory s)as Mem.
assert(RegH:YeT s h bs tx msg fence first).
{ refine(YuG s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:Yb1 h tx).
{ apply(YhK s h tx(proj2(proj1(proj2 Before))));intros;unfold Yj;now rewrite Mem. }
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Before)as Gh.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After Eq(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as Rh.
pose proof(Yjq s h h root stack ev rec tail l bs tx msg fence first N Eq(conj X(conj C(fun addr _=>f_equal(fun st:state 64 HostMemory=>memory st addr)(eq_sym Eq)))))as J.
assert(Id:YeT h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(YhZo input ctxt s0 k sys h y result lower head root stack ev rec tail l bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first cm target address lo items
D Sys Visit U P Time Sponge Nib OriginHead Order PL B After O BA Low N Lim ltac:(unfold Yj;rewrite Mem;exact Ptr)ltac:(unfold Yj;rewrite Mem;exact Tgt) (Ylu bs tx msg fence first s h target RegH Key)FieldsH(conj Gh(conj Rh(conj Id(conj J(conj(proj2(YjZ s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(Yik s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))))))))))Run Good)as(Gy&Ry&_&Jy&_).
exact(conj Ry(conj Gy(proj1(proj1(proj1 Jy))))).
Qed.
End Qc7U.
Module Qc7V.
Import Qcz QdD.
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
Import Qij QcI QFa QfM QbmV QbmX QI1 QbmY QbmZ QbfZ QNr QbfT Qbmg QbfS Qblo Qbli QY QT QjA Qan QZ Qbg QaF Qaj QbG QQ Qab Qai QJ QaV Qb8 Qac Qah Qaa QN QdC QG Qks QNW Qbmi Qbmj Qbml Qbmm Qbmh Qyq Qbk5 Qbk6 Qar QaD Qae Qad QbyP QbyQ Qbxf QbyS Qwc Qqz QbxM QdX Q6P QbP QeE Qag.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ynj origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhZq head cell dir floor packet stop parent sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ybo en ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->Yy en=Yy pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybo,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YYw pre en bs tx msg fence first ->YgzZ en t rec ->memaddrs t=memaddrs en ->be t=be en ->let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped pre ->G pre ->YF origin parent ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists q,reached(Yi guestFn_process_unchecked_system_transaction)sys q head) ->Y1z start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals)Dt Bt G Mpre Gpre Parent Packet L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final t(YQ _ _ _ _ Run Mi) (eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))_ _ _ _).
{ intros;now rewrite(f_equal snd End:globals t=globals final). }
{ now rewrite(f_equal snd End:globals t=globals final). }
{ intros;now rewrite(f_equal fst End:memory t=memory final). }
refine(YhLL head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(YgkG pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yo entry hp).
{ unfold Yo;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(YgzX origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(Gp:G p).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E).
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre entry Mpre(eq_trans Di Dom) (eq_trans Bi Byte)_ _ _ Gpre).
- intros key I0;rewrite(Keys key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- assert(Check:forallb(Qag.entry_ok(Yag true)Yhr)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(K:keeps_key(Yag true)Yhr Ybo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _ Check _ _ _ _(proj1 Me)K At)),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a Bound;rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(YhK3 pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(proj2(YhLO pre bs pl rows n bo arr tx log head buf cell dir floor packet stop msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Before After FP FB(conj Seed Gp)Body Flow TimeP _(YhLJ pre bs pl rows n bo arr tx log buf msg fence first head cell dir floor packet stop input ctxt s0 k p child sys D Sys HeadPath Visit A Fr Low Front Input PL Before After ltac:(lia)ltac:(lia)BA FB))).
- change(YgX(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y0f input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(proj1(Frame site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End Qc7V.
Module Qc7W.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV Qbdp Qbdr QTF QbbE Q7E Q1z Qc0a QRi Qee QIy QbmH QbXy Qyq QbVo QbY4 Qar Qx7 QT Qfa Qb0 Qan Qap Qbp QaF Qf1 QbK Q0E QaD QaU Qbn Qk3 QaN QQ Qa6 Qai Qcr QJ QaV Qac Qah Qaa QN QG Qaz Qks Qau Qa5 Qwc QbxZ Qqz QbP QeE Qag Qbxt Q6P Qbxm QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhZr head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:let f0:=YaA op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall pre u en mid val,evaluate(before_mark Yb0(Yi f0),h)=(None,pre) ->
(exists target,caller_path Yb0 target u(Yi f0)h) ->Yy pre=Yy u ->r=Some(panSem.Return val) ->reached(Yi f0)h Ybo en ->YF en ev ->Yy en=Yy u ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YEx u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->G mid) ->G t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcE s ev rec St)as Lo.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb0(Yi f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre/\YhKF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YhKR s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Closed:forallb(Qag.entry_ok(Yag true)Yhr)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Reject:forall pre result,evaluate(before_mark Yb0(Yi f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre ->G pre ->YrS pre t ev ->G t/\Ycl t).
{ intros pre result Pre Fl((Watch&_) &_)L Tail.
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i YjD ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Yds in Eq;cbn[YjD List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split.
{ refine(YhJv head pre t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(YQ _ _ _ _ Pre Mh)L Path _).
assert(K1:keeps_key(Yag true)Yhr(Yi f0)=true)by(unfold f0;destruct Op as[->| ->];vm_compute;reflexivity).
assert(K2:keeps_key(Yag true)Yhr(before_mark Yb0(Yi f0))=true)by(unfold f0;destruct Op as[->| ->];vm_compute;reflexivity).
exact(eq_trans(Yar _ _ Closed(Yi f0,h)(proj1 Mh)K1 _ _ Exec)
(eq_sym(Yar _ _ Closed(before_mark Yb0(Yi f0),h)(proj1 Mh)K2 _ _ Pre))). }
exists ev,rec;auto. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygg2 h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L&Q).
destruct(Reject t _ Early eq_refl LiveP(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t Q)(YYE t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&Record&L&Q).
pose proof(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(YrS pre t ev))as[Tail|No].
{ destruct(Reject pre None Run I LiveP Gpre Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yi f0)h Ybo en ->Y8 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(Ywe input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaO _ _ _ _ A)as T.
destruct(evaluate(Ybo,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YggH f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid t Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End Qc7W.
Module Qc7X.
Import QlU.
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
Import QcI Qjp Qbd8 QoU Qby7 QbNb QhH Qb83 QTF Qby8 Q5T QgR QbdI Qxl QbdG Q1z QbbY QI1 Qc1S QRi QbdF QbfI QbfQ Q8Y Qbmo QNr QbfS QbfU QbY7 QbNG Qyq Qbd5 Qty QEP Qar QT Qb0 Qan Qr8 QaJ Qbg QbV QaF Qf1 Qwo QaD QoT Qbn Qk3 QQ QaK Qbk Qab Qai QJ QaV Qb8 Qac Qah Qaa QN QdC QG Qaz Qks Qau Qbk5 Q6P QfM Qbmn QNW Qc7V Qc7W Qbyf QbxM Qwc QdX QbT3 QbmE.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhZs cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->Y1z start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs.
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhLe head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):YjS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Yj4 bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhZr s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target SP Nib(Ykk input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact E).
assert(Flow:YaX(@None(result 64)))by exact Logic.I.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygei s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygk7 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(Ygef s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Yged s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(Yga9 s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YgTe s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(Y8H s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ AtEn))as Clock.
assert(Aen:Y8 en).
{ refine(Ywe input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yy en=Yy pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yep pre en ev rec Same Stack)as St.
pose proof(YSs _ _ _ _ Up(YOQ _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaM pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6M s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y4d pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(YZQ s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YAb en).
{ refine(Y3j _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YYv h pre u ev(YaA op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ygk3 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YYi h pre u en ev(YaA op)target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.
assert(BaseLow:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Floor;lia).
assert(Initial:Ynj s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(Ygzb pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
exact(YhZq pre bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop ev sys
input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt(YQ _ _ _ _ Exec Mh)Gpre E Good L0 PL BO BA FL Nib(Ykk input ctxt s0 k sys driver head D Root Path) (ex_intro _ driver Path)Inp FP FB).
Qed.
End Qc7X.
Module Qc7Y.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QTF QbbE Q1z QRi QbxY QIy QbmH QbXy QbXx Qyq QbVo QbY4 Qar QT Qfa Qb0 Qan Qap QaF QbK QEr Q0E QaD QbG QaU Q8y Qbn Qk3 QaN QQ QbS QjI Qa6 Qab Qai Qcr Qpa QJ QaV Qac Qah Qk7 Qaa QN QG Qaz Qks Qau Qa5 Qwc QbxZ Qqz QbP QeE Qag.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhZt head cell dir floor packet stop input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->G pre) ->
(forall pre en mid,evaluate(YdM(Yi f0),h)=(None,pre) ->Yy pre=Yy en ->reached(Yi f0)h Ybo en ->Ymd en ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->G mid) ->G t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout G Catalog Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcE s ev rec St)as Lo.
pose proof(YhJu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Closed:forallb(Qag.entry_ok(Yag true)Yhr)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Reject:forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre ->Layout pre ->YrS pre t ev ->G t/\Ycl t).
{ intros pre result Pre Fl((Watch&_) &_)L Tail.
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i YjD ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Yds in Eq;cbn[YjD List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split.
{ refine(YhJv head pre t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(YQ _ _ _ _ Pre Mh) (Catalog pre result Pre Fl)Path _).
assert(K1:keeps_key(Yag true)Yhr(Yi f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
assert(K2:keeps_key(Yag true)Yhr(YdM(Yi f0))=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(eq_trans(Yar _ _ Closed(Yi f0,h)(proj1 Mh)K1 _ _ Exec)
(eq_sym(Yar _ _ Closed(YdM(Yi f0),h)(proj1 Mh)K2 _ _ Pre))). }
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(YkC(Yi f0))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target Yhd[] (Yi f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f0)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaO _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfSq op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid t(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(Catalog pre None Run I) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgSb en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre None Run I LiveP L(YgSh h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:G t/\Ycl t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfSr op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t _ Early eq_refl LiveP L(YYE t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya6 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywe input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre None Run I LiveP L(YgSn h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End Qc7Y.
Module Qc7Z.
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
Import Qij QbxS QbxM QbFe QbFu QbFp QbB6 QT QbFh Qag QpI QbFV Qan Qap Qbt QaT QaF QbGG QJo QbFa Qbi QoJ QbFo QbFn QbGF QbFv QbFx QbG7 QbG8 QbGI QbFU QbFQ QgC QY2 QFq QiF QbFi QbFL Qaf Qao QJ QbFy QbG1 QIK QJJ Qaa QN QbFb QG Qq6 Qae QbX QrB.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name:List.In name Yfcx ->name=YfdC \/List.In name YfdH \/name=YYh \/name=YW5 \/name=pR \/name=mR.
Proof.
unfold Yfcx,YfdC,YfdH,YYh,YW5,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.
 
Import QbyK QB0 QhQ.
Theorem YhZu input ctxt s0 k f s head child bs hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi f)s ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yi f)s(Yi guestFn_frame_start)head ->YF head child ->YH child ->w2n YG<=w2n bs ->YLV start bs ->YhA start bs ->Yo head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->Yfbx head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Key Digits Ptr High Above Bound.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbFa.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:Yfc Yd4 ProofBatch0085.QbFa.YfcW ProofBatch0085.QbFa.YfcX(Yi f)=false)by(destruct Kind as[->| ->];assumption).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc4 Yd4 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhLC input ctxt s0 k st bs D InitAt Key Digits)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YP _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YG4 head(w2n a)).
{ refine(YfcI _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(Yfei head hp a(YP _ _ C _ _ Root)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YF entry child)by(unfold YF;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YG4 handler(w2n a))by(unfold YG4;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply Yn;[exact Site|];eapply Yn;[exact Reach|].
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YL5 p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeQo input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:QgC.bodyof(strlit "pre_sha256")=Yi guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfc5 entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yi guestFn_frame_start)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(YeTo input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfcJ head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YD8 entry h x pad)by(unfold YD8;rewrite G;exact RG).
assert(B:QgC.bodyof(strlit "pre_ripemd160")=Yi guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfcG entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Ye0(QgC.bodyof b2R)handler a).
{ refine(Yfcr entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfcy name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _ YeQv _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yo z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfdB YfdF kzg_in entry actual als art child a(proj1 kzg_check)YfdG M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfdZ entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfdl entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeQs input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfdx entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfeF entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfH4 input ctxt s0 k p entry D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry)
(call_child p entry _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yal _ _(YGJ _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfea entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YkL;lia. }
assert(Full:Ye0(QgC.bodyof name)handler a).
{ refine(Yfcw entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
Import Qij Qbd8 QbxT QbxM QY QT Qag Qan QZ Qf1 Qaj QbG QQ Qab QbFL Qaf QJ Qby Qaa QN QG Qks Qae.
Lemma YhZv input ctxt s0 k op h en t ev rec tail root stack ws hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yi(YaA op))h ->
(op=244 \/op=250) ->reached(Yi(YaA op))h Ybo en ->YgeN en t ev rec tail root stack ->YLV(set_clock k s0)ws ->YhA(set_clock k s0)ws ->w2n YG<=w2n ws ->Yo en hp ->w2n hp<=scratchStart ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path(entry&last&child&cr&cm&out&At&Run&Back&Active&Cur&Fr&Lo&Gap&_&_&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low)Key Digits Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(Yn _ _ _ _ _ _ Path At)as Reach.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yez input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
assert(Hp:Yo entry hp)by(unfold Yo;rewrite Keys;[exact Heap|left;reflexivity]).
pose proof(YhZu input ctxt s0 k(YaA op)h entry child ws hp a
D Site Kind Reach Active Fr Front Key Digits Hp Hi Above Below)as Keep.
assert(Link:Yaa(memory entry)child 112=cm).
{ unfold Yaa;unfold Yj in Ptr;rewrite Ptr;reflexivity. }
refine(Yfbz entry last child cr out a(path_mapped _ _ _ _ M Root)Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qc7Z.
Module Qc7a.
Import Qc7Z Qb86 Qb87 QbyN.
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
Import QoU QbT7 Qb83 Qby8 QgR Qc36 QaK Qbk.
Import QmH Qbd9 Qbd8 Qbcu Qbvi Qr3 QbcV Q5T Qoc Q1z QbYH QbcX Qbvj QbmZ Qbcv Qbcw Qbvk Q8Y QbfN QIy Q37 QbY7 Q8O Qbb5 Qbvl QTS Qyq QbVo Qbm3 QblT Qbvm Qbcq Qbd5 Qdb Qar QY QT Qb0 Qan QaJ FrameIterationWork Qbg QbV QaF Qf1 Qaj Qwo QaD QoT Qbn Qk3 QQ QbO Qab QjN Qai Qpa QJ Qac Qah Qk7 QXS Qaa QN QG Qaz Qks Qea Qau.
Import Qby7 Qc37 QbmG QbmQ Qbe1 QTF QfM QcI QaV Qad Qae.
Import alignment.
Import Parameters.
Import Qc7Y Qbyf Qbxl QbxN QbxM QbxU Qwc QZ QbT3 QbmE.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhZw cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->Y1z start pl ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall h pre result,reached YA s(Yi(YaA op))h ->Yl h=Yl s ->evaluate(YdM(Yi(YaA op)),h)=(result,pre) ->YaX result ->G pre) ->G t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim)G PL Input Low O BA FB Pre.
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhLe head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhZt s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit
input ctxt s0 k sys lower h y(YaA op)r ev rec kb D Root(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) (fun pre result=>Pre h pre result Hit Eq)_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Gpre(value&Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygca input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YgcX s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgTW s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgTG s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout(ex_intro _ aa(ex_intro _ ak L))h(YaA op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(Y8H s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(Ywe input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yep pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:YoH en ev rec).
{ unfold YoH,Yj;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YSs _ _ _ _ Up(YOQ _ _ _(proj1(proj1(proj2 X))))). }
pose proof(Ygdk en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaM en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yie pre en ev rec _(eq_sym(f_equal fst Data))
(Y6M s pre ev rec tail root stack Chain N Up)))). }
pose proof(YgeO en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(YhJf en mid _ Men Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yo en top)by(unfold Yo;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yo mid stop).
{ change(Yo(Yl mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Yggm en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Keep:forall p,w2n pl<=w2n p ->w2n p+8<=w2n top ->memory mid p=memory pre p).
{ intros p Above Below.
rewrite(f_equal fst Data:memory pre=memory en).
exact(YhJq input ctxt s0 k op h en mid ev rec tail root stack pl top
D GlobalHit Op Reach Entry Input SP He HighTop p Above Below). }
pose proof Cache as(_&_&_&ptr&_&_&_& (Hptr&_&_&AboveTx&_&_&_&FirstTop&_) &_).
unfold Yo in Hptr;rewrite Htop in Hptr;injection Hptr as<-.
pose proof(w2n_lt top).
destruct Cache as(_&_&_&hpC&oldC&freshC&warmC&Runtime&_).
refine(YhLF head pre mid top stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(YQ _ _ _ _ Prefix(path_mapped _ _ _ _ M GlobalHit))Htop Hz Al(conj Growth Lim)_ _ _ Before ltac:(lia)Low O BA FB _ _(ex_intro _ hpC(ex_intro _ oldC(ex_intro _ freshC(ex_intro _ warmC Runtime))))Gpre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros;apply Keep;lia.
- intros watcha[watchEarly|(watchSmall&watchBound&watchFront&watchWork&_)].
+destruct watchEarly as[<-|[<-|[<-|[<-|[]]]]];apply Keep;rewrite Yq by lia;lia.
+destruct(proj1(Yf28 input ctxt s0 k sys driver head watcha D Root Path)watchWork)as(Dig&KeyA).
rewrite(f_equal fst Data:memory pre=memory en).
exact(YhZv input ctxt s0 k op h en mid ev rec tail root stack watcha top
D GlobalHit Op Reach Entry KeyA Dig watchFront He HighTop watcha(N.le_refl _)ltac:(lia)).
Qed.
End Qc7a.
Module Qc7b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV Qbvr QbY1 QbbE QbW5 Q1z QbbY QRi Q7T QbcQ Q55 Qbcv QIy Q37 QbmH QNO QbXz QbY0 QTS QSP Qbvv Qyq QbVo QbYD Qar QY QT Qkh QYF QEB Qb0 Qap QbU QbK QaD Qgv Qbn QpP QdE Qk3 QQ Qfb Qfq Qab Qao QJ Qac Qah Qk7 QN QG QAs Qam QEs QbRO Qau Qa5 Qbxm QaU QaF Qbxn Qqz Qwc QOZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhZx head cell dir floor packet stop start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yi f0)h ->Yl h=Yl s ->evaluate(YdM(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygdl bs pl rows n bo arr tx log buf msg fence first h f0 ev ->let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Q:=YhKF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\Q x in
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->
(forall site args x p ls rt v z,mapped x ->Yad x ev ->Y8 x ->Yaz x ev rec ->YN site(strlit "extend_memory")args ->reached QG.entry_call start site x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yaf v ->G x ->G z) ->
(forall args x p ls rt v z,mapped x ->YH ev ->YF x ev ->YjS x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YFh(set_locals ls(dec_clock x))ev ->G x ->G z) ->
(forall site args x p ls rt v z,Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
LayoutS Init Safe Price G0 Q0 Layout PL FL O BA FB Gs Expand Warm Lookup Seed.
pose proof(YhKH head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YhKG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx&Qx) &T);exact(conj(conj(YYB start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((YkD s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yhd _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(YhH8 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YQ _ _ _ _ Body Mx)
(Expand site' args x p ls rt v z Mx Bf Ga(proj1(proj2 Wa0))Hc Root Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymj in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(YdM(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygdn s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yid opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgTE opcode h x site args Op Mh Visit Here _).
destruct(wmark(YgV opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgSi opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ split;[exact(YhH9 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key(proj1 Lx0))|].
exact(SeedQ z(YQ _ _ _ _ Body Mx)
(Warm args x p ls rt val z Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Enter Body Key(HereQ x(proj2 Lx0)))). }
2:{ exact(Yqt s x z rec Rx(YRr x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(YdM(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YhKK en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ split;[|refine(ShiftQ u y _(proj2 Su))].
2:{ refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
refine(YYB start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _) (proj1 Su)).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Mu My Fresh(Lu&Ru&Su);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhGz start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh(proj1 Su))|exact(YhKJ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop start u y address lo kb Mu My Fresh PL Before ltac:(lia)FL O BA FB(proj1 Su) (proj2 Su))]].
destruct Fresh as(_&_&_&_&Hi).
exact(Yqt s u y rec Ru(YRr u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yqt s x y rec Rx Kp)(Pass(conj(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(proj1 Lx0)) (ShiftQ x en(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) (proj2 Lx0)))))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yqt s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(conj(Yjj start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)(SeedQ h Mh(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc7b.
Module Qc7c.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QRi Qbcv QbxX Qbvs Qap QbK Qbn Qk3 Qac Qau Q1z QIy Q37 QbmC Qyq QbVo Qar QT Qkh Qb0 Qan Qaj QaD Qyh QQ Qa6 Qfq Qab Qai Qao QJ QaV Qk7 Qaa QN QG Qaz Qam Qqz Qwc Qc7b Qbxo Qbxp Qbxq Qbxm QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhZy head cell dir floor packet stop input ctxt s0 k sys lower h pre f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(YdM(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed SP Nib OriginHead PL O BA Low FB Gs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygdm s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
assert(Q:YhKF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ refine(proj2(proj2(proj2(YhZx s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop start h pre f0 r ev rec kb Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec Flow
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing PL Low O BA FB Gs _ _ _ Seed)))).
- intros site args x p ls rt v z Map Bf Ga Sx Here Path.
exact(YhKL head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site args p ls rt v(proj1 M)Path Here Map Fr Gap Sx Bf Ga).
- intros args x p ls rt v z.
exact(YhKN head x z ev args p ls rt v bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop
Before Low ltac:(lia)ltac:(lia)).
- intros site args x p ls rt v z Sx Handles Here At Enter Run Key.
destruct(YhH0 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap Sx Handles Here At Enter Run Key)as(Rec&Pass).
split;[exact Rec|intros(Lay&Cat);split;[exact(Pass Lay)|]].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Hit At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as Map.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
apply(YhKG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(YQ _ _ _ _ Run Map)).
exact(YhKO input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After SP Nib OriginHead PL O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Cat))RM C Idx Order Addr Mode Run). }
exact(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q).
Qed.
End Loss.
End Qc7c.
Module Qc7d.
Import QlU.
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
Import QoU QbT7 Qb83 Qby8 QgR Qc36 QaK Qbk.
Import QmH Qbd9 Qbd8 Qbcu Qbvi Qr3 QbcV Q5T Qoc Q1z QbYH QbcX Qbvj QbmZ Qbcv Qbcw Qbvk Q8Y QbfN QIy Q37 QbY7 Q8O Qbb5 Qbvl QTS Qyq QbVo Qbm3 QblT Qbvm Qbcq Qbd5 Qdb Qar QY QT Qb0 Qan QaJ FrameIterationWork Qbg QbV QaF Qf1 Qaj Qwo QaD QoT Qbn Qk3 QQ QbO Qab QjN Qai Qpa QJ Qac Qah Qk7 QXS Qaa QN QG Qaz Qks Qea Qau.
Import Qby7 Qc37 QbmG QbmQ Qbe1 QTF QfM QcI QaV Qad Qae.
Import alignment.
Import Parameters.
Import Qc7Y Qbyf Qbxl QbxN QbxM QbxU Qwc QZ Qc7a Qc7c QdX QbT3 QbmE.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhZz cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->Y1z start pl ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybc start pl ->G s ->G t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read
Layout SP Heap G PL Input Low O BA FB Nib Gs.
refine(YhZw cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP Heap PL Input Low O BA FB _).
destruct Orders as(_&Fields);destruct Read as(_&Marks&_).
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
intros h pre result Hit Eq Run Flow.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
exact(YhZy s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower h pre(YaA op)result ev rec kb D Root(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))SP Nib(Ykk input ctxt s0 k sys driver head D Root Path)PL O BA Low FB Gs).
Qed.
End Qc7d.
Module Qc7e.
Import Qcz QdD.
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
Import QbeV Qbms Qby4 QbcF Qbcl Q0m Qby9 Qbcn Qhe Qby0 Qby1 Qbei QbyA Qbmt QbyB Qbcp Qbxz Qby3 Qbk5 Q5T QB9 QbyE Qbfh Qee QbmH Qyq Qar QY QT QU Qav Qh5 Qb0 Qsq Qan QaJ QZ QbD Qap QbV QaF Qf1 QaD QaU QbEM Qcd Qbn QQ Qa6 QbO Qbk Qab Qai Qcr QJ Qac Qaa QN QdC QG Qaz Qi1 Qwc Qbya Qbyg Qbyh Qbyi Qbyk Qbyl Qbyn Qbyo Qbyp Qbys QbxZ Qag QbP QeE QdX.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yha0 head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhLX head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhLf head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YhLf.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhKt s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YhLh s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh0.
assert(Closed:forallb(Qag.entry_ok(Yag true)Yhr)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Ck:keeps_key(Yag true)Yhr(creation_body second)=true)by(destruct second;vm_compute;reflexivity).
assert(Index:forall q v,reached(creation_body second)h q v ->FLOOKUP(globals y)(Yag true)=FLOOKUP(globals v)(Yag true)).
{ intros q v Reach;exact(eq_trans(Yar _ _ Closed(creation_body second,h) (proj1 Mh0)Ck _ _ Run)
(eq_sym(proj2(Yal _ _ Closed _ _ _ _(proj1 Mh0)Ck Reach)))). }
pose proof(Yn _ _ _ _ _ _ At0 Post)as ToPost.
destruct(Ygkg s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(Ygzw _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygzx u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(YhJv head _ y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Mp Gpost Back(Index _ _ ToPost))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(Ygbs h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yc3 prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start _ YA M Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgdR h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgdV h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhLn s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow(YhLk s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(YhLp s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Gv&ToV&Rec&Handles&Reject&Path&_)|Deploy].
{ assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygzx u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(YhJv head v y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(path_mapped _ _ _ _ Mp ToV)Gv Back(Index _ _(Yn _ _ _ _ _ _ ToPost ToV)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhLs s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YhLu s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YhLw s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhM1 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site(Yn _ _ _ _ _ _ LocalHit(Yn _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)as(hit&entry&after&stop&sender&Gaft&_&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(Yghj after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(Ygzv after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygzx u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(YhJv head after y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Ma Gaft Back(Index _ _(Yn _ _ _ _ _ _ ToPost NextA)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgVp prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(YgiF _ _ _ _ _ _ _ Out Body(eq_trans Exit Final))
(Yn _ _ _ _ _ _ At0(Yn _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step Gaft).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YSs _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgdX _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(YpA s after ev rec _ _(proj2(proj2 Chain)) (proj1(YpS _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qc7e.
Module Qc7f.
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
Import Qc7Q QbpD Qp6 QbRF Qoc Qwc Qqz Qdb Qar Qhr QdY QU Qfa Qcv QhU QFz FrameIterationWork Qba Qbx Qa1 QaK QbO QJ Qac QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qc7R Q8Y QbRA Qb8V QbQE Qb5 QbV QaF QY Qc7B Qyq.
Section Finish.
Local Abbreviation F:=HostMemory.HostMemory.
Context(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=Yg8(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition Yha1(start:state 64 F) (x y:state 64 F):Prop:=forall ep,evaluate(QdY.epilogue_call,x)=(None,ep) ->
(G ep ->Live ep ->Yka x ep ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu x YfN ep ->evaluate(YfN,ep)=(None,y) ->YbS start y ->
(exists next,Qbx.driver_prefix head next/\Yam Yap next=true/\
Yl next=Yl y/\clock next=clock y/\
YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)next) ->forall en,Yl en=Yl ep ->reached YfN ep Qcv.finish_body en ->G en ->Live en ->Yka x en ->forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yj en rec 16=panSem.Word(n2w 2) ->
(forall z rv,evaluate(Qcv.finish_body,en)=(Some(panSem.Return rv),z) ->Yl y=Yl z ->
(G z/\YgAm bs pl rows n bo arr tx log buf msg fence first packet address en z)) /\
(forall z exn,evaluate(Qcv.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg9s en \/(G z/\YgAm bs pl rows n bo arr tx log buf msg fence first packet address en z))).
Lemma Yha2 start x y:YeA bs tx msg fence first x ->YJ9 x bs tx msg ->(forall ev,YF x ev ->Ybg x ev msg) ->Yha1 start x y ->YhZk head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y.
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
- intros z exn R;destruct(classic(Yg9s en))as[Room|No];[now left|].
right;right;right;split;[exact Parent|].
intros rec K V;destruct(proj2(Sites rec K V)z exn R)as[Room|Post];[contradiction|exact Post].
Qed.
Lemma Yha3 start kb x y:YhZK start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y ->Yha1 start x y.
Proof.
intros Exit ep Epi Ge Le Prot Kind At Arm By Next en Eq Hit Gen Len Pen rec K V.
specialize(Exit ep en).
assert(Post:forall z result,((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->evaluate(Qcv.finish_body,en)=(Some result,z) ->G z/\Live z).
{ intros z result Flow Run.
destruct(Exit z result Epi Kind At Arm Eq Hit Flow Run rec K V)as((ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor) &Gz).
split;[exact Gz|exists prior;split;[exists rn,items;exact State|exact Floor]]. }
split.
- intros z rv R Z;destruct(Post z _(or_introl(ex_intro _ rv eq_refl))R)as(A&B);exact(conj A(or_introl B)).
- intros z exn R;destruct(Post z _(or_intror(ex_intro _ exn eq_refl))R)as(A&B);right;exact(conj A(or_introl B)).
Qed.
Lemma Yha4 start x y:
(forall z,Qbx.driver_prefix head z ->Yam Yap z=true ->G z/\Live z) ->YhZk head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y.
Proof.
intros Prefix ep Epi Ge Le Prot Kind At Arm By(z&Trace&On&Eq&_)en Same Hit Gen Len Pen.
destruct(Prefix z Trace On)as(Gz&Lz).
assert(Post:G y/\Live y).
{ exact(conj(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z y(eq_sym Eq)Gz)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z y(eq_sym Eq)Lz)). }
split;[intros;now left|intros;right;now left].
Qed.
End Finish.
End Qc7f.
Module Qc7g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QoU Qbr9 Qs9 QsY Q6P QgR QfP QbuF QfL QsZ QT Qan Qba QaD Qbx Qa1 QaK Qcg Qbk Qai QJ Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Theorem Yha5 start head bs pl rows n bo arr tx log buf address msg fence first lo lower input ctxt s0 k sys cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n YG<=w2n bs ->lower<=cut ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yra head cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo) ->YhEE start head cut bs pl rows n bo arr tx log buf address msg fence first lo ->YgCt start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Decl Equal main Sys Path TimeSys U P After Before KeyGap Sponge Le EarlierAt Past Good Pack.
pose proof(YhEF start head cut bs pl rows n bo arr tx log buf address msg fence first lo Good Pack)as Packet.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y(Qbx.prefix_next head x y Prefix On Eval)Active ltac:(lia))as(Sep&Buf&_);exact(conj Sep Buf). }
destruct(YeL x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock y<=clock x-1)in T.
pose proof(Past x Prefix On ltac:(lia))as Bound.
destruct(classical_dec(Yh7Y(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo))as[(NC&pc&b&Pc&Fetch&Range&Scratch)|Other].
{ rewrite Equal in U,P,Root,Head,Bank|- *.
destruct Scratch as[Scratch|Prepared].
2:{ exact(YgF1 input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Range After Bound Prepared). }
exact(Yh7F input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Before After Range Bound Scratch). }
destruct(classical_dec(Yh7B(dec_clock x)y j bs tx))as[Account|Rest].
{ pose proof(proj2(proj2(EarlierAt x Prefix On ltac:(lia))))as Joint.
rewrite Equal in U,P,Sys,Head,Bank|- *.
exact(Yh7C input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Sys Path TimeSys Sponge Before After KeyGap Prefix On Eval ltac:(lia)Head Bank Work Joint Bound Account). }
refine(Packet x y j Prefix On Eval Active Eq Bound Head Bank Work _ Other Rest).
destruct Pending as[Cleanup|(No&pc&b&Pc&Fetch&NE&NS&Kind)];[now left|].
right;split;[exact No|];exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]].
destruct Kind as[Hit|(_&Bad)];[exact Hit|].
exfalso;exact(proj2(proj2(YqM x(dec_clock x)Bound eq_refl))_ Bad).
Qed.
End Qc7g.
Module Qc7h.
Import QzJ.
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
Import QaA QbgV QbMi QbMh Qwc Qb6 Qqz QDN QbN0 QbN7 Qar QB4 QhF Qb5 QY QT QBQ Quw QdI FirstDirectRows Qvl QCy Qr8 Qap QaD QFY QQ Qa6 QgH Qaw QaC Qac Qby QiI QaI QN Qas Qaz Qbv QFs QaQ QuY Qa3 Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
 
Import QKS.
Lemma Yha6 {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G c ->R c ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Yk6 c t bs tx msg fence first sel.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yi guestFn_warm_storage_key body]in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yh)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yh)by exact C;rewrite Cst,YDa in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD9 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yiv c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbE _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yh)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeZ2 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8U x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yao e bs pl rows n bo arr tx log builder msg fence first)by exact(YhM z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YUi e hp fl ev msg old fresh warm a b _ Wm Gr(Yiv z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(YcN z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDw c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(Yj e msg 160=Word(Yx b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Q:YJX(Yx b)(array_order(table_arrays_at b))(YcX(table_arrays_at b))
(YE bs)hp(Yau b)).
{ destruct WarmOrder as(A&B).
unfold Yaa in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Yaa(memory e)msg 152)+88<=w2n(Yx b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Yb8 c e bs tx msg fence first).
{ refine(YJp c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(Yim c e _ bs tx msg fence first sel(YhPz c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(Yim e u2 _ bs tx msg fence first sel _(Yon u2 _ bs tx msg fence first sel Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij e bs tx msg fence first base X Re RX)as Tables.
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YfyR e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables(or_intror Field)Tb2 Hp Q T K V Run2)as(Post&Keep&_).
split;[exact(YdY u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
End Qc7h.
Module Qc7i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbgV QOZ Qwc Qb6 QbHl Qqz QbN3 QbHm QDN QbHn Qbgb Qar QT Qa2 Quw Qvl QAS Qr8 QZ Qap Qh2 QaD QdE QQ Qa6 Qbb Qab Qih Qao QJ QN SiteTracker Qaz Qbv Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yi guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Import QKS Qc7h.
Theorem Yha7 {F} sel(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->lreach(Yi guestFn_op_sload)h site x ->YN site f args ->YF4 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->G x ->R x ->Yk6 x y bs tx msg fence first sel.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YF4 in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
pose proof(YX5 h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiS h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
apply(Yim x c y bs tx msg fence first sel(Yon x c bs tx msg fence first sel eq_refl)).
exact(Yha6 sel head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v ltac:(lia)Mx Fr Ex Sx(Yiv x c fl ev a' b' eq_refl Car)L
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run). }
assert(Foot:globals y=globals x/\
((forall u,w2n u+8<=w2n Yz ->memory y u=memory x u) \/YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YWb x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(Ywr guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
destruct(YKi c y v(YE bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En QAS.charge_lookup)as ->.
destruct(YID c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yz)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YhPz x y bs tx msg fence first sel _ _).
2:{ intros u High End;pose proof RM as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
destruct W as[Heap|[Key|Block]];[apply Heap;exact End|apply Key;right;lia|apply Block;right;lia]. }
refine(YJp x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
Qed.
End Qc7i.
Module Qc7j.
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
Import QaA QbgV QbNC QGo Qjp QbMi Qb8m QbMa Qb91 QbMh Qwc Qb8q QbMc Q9Q Qb6 Qqz QbNK QDN QbNH QbNJ QbN0 QbEk QbNI QbgW QbEl QbEj QbMe Qar QY QT QBQ QU Qbc QnK QdI FirstDirectRows QsD Qsq Qvl Qan Qr8 Qap Qh2 QaD Qsi QQ Qa6 Qab Qbs Qce QJ Qac QiI Qb8E QN Qaq Qas SiteTracker Qaz Qbv QFs QK9 Qb9k Qae Qcp Qay Qamr Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Qeb QaA QgJ QbMa QbMb Qwc QbMc Qb6 Qqz QbNI QbMe Qar QY QT QU QnK Qr8 QaD QQ Qa6 Qs4 Qac QiI QN Qas Qaz QK9 QaQ Qae Qbq QaW Qcp QKS.
Theorem Yha8 {F} sel(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YJ<=w2n tx ->Ygz s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->Yk6 s t bs tx msg fence first sel.
Proof.
intros builder G R M After Ready Before Rows K Run X Rx.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(Yij s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YgnV s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YoV s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(Yib s en h r Entry Row)Q)). }
destruct(YfxR en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YuU s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (YfxL en O tab key TargetE)T Key V Body)as(Final&Protected&_).
pose proof(YuU fin t bs tx msg fence first O Exit Final)as Own.
split;[exact(YdY t bs tx msg fence first O X(fun b len P=>or_intror P)Own)|].
intros ptr size loc Hit _ _ Cell.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
exact(Protected ptr size loc(or_intror Hit)Cell).
Qed.
Theorem Yha9 {F} sel(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YJ<=w2n tx ->Yak bs tx ->G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(YdZ 24 "k",s)=(None,t) ->Yk6 s t bs tx msg fence first sel.
Proof.
intros builder G R M After Order Before Rows K Run X Rx.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(Yij s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybn s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yx item).
set(key:=YE bs).
destruct(Ylk s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YfxP en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:YfxK en O tab key).
{ exact(Yfyk head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(YfxR en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YuU s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final&Protected&_).
pose proof(YuU fin t bs tx msg fence first O Exit Final)as Own.
split;[exact(YdY t bs tx msg fence first O X(fun b len P=>or_intror P)Own)|].
intros ptr size loc Hit _ _ Cell.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
exact(Protected ptr size loc(or_intror Hit)Cell).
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
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import QaA QbgV QbNC QGo Qjp QbMi Qb8m QbMa Qb91 QbMh Qwc Qb8q QbMc Q9Q Qb6 Qqz QbNK QDN QbNH QbNJ QbN0 QbEk QbNI QbgW QbEl QbEj QbMe Qar QY QT QBQ QU Qbc QnK QdI FirstDirectRows QsD Qsq Qvl Qan Qr8 Qap Qh2 QaD Qsi QQ Qa6 Qab Qbs Qce QJ Qac QiI Qb8E QN Qaq Qas SiteTracker Qaz Qbv QFs QK9 Qb9k Qae Qcp Qay Qamr Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QKS Qc7j Qbgk.
Theorem YhaA {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Yfz c YBs mid/\
evaluate(YBs,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
Yk6 c mid bs tx msg fence first sel/\
Ya mid(strlit "addr")addr/\Ygz mid bs addr/\YbG mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB Yfz c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YDa)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:Yb8 c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
refine(YJp c x1(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rc0(N.le_refl 88)_ Order G1 D1 B1(fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
refine(Yim c x1 mid bs tx msg fence first sel(YhPz c x1 _ _ _ _ _ _ Pre _)_).
{ intros a Lo _;apply U1;right;pose proof Rc0 as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_);lia. }
assert(Gx:G x1).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
refine(Yha9 sel head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcN z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDw c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
- split.
+destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YgnZ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YhU c c1 bs addr eq_refl Key))as Kz.
exact(Ygnb x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(YhM z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(YhU z1 x1 bs addr eq_refl Kz) (YQ _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y2T c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfyo head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
*refine(Yfym head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcN z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDw c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End Qc7k.
Module Qc7l.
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
Import Qwc Qb8V Qb9G Qb92 Qbd Qar QT Qav Qb9E Qb8r QO9 Qan Qr8 Qaj QaD QQ Qcz Qab Qai Q2M QJ QeI Qcn Qaa QN Qaq QG Qb9F Qars QaQ Qae QY QZ QbqR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcI QbNT Qb8 Qas QaR QlU QdX.
 
Theorem YhaB input ctxt s0 k sys s t bs pl tx msg fence first ws item lower ret(X:word 64->N->Prop)owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybc start pl ->Yba start ws ->YaC s ws item ->Yaw X item ->Y7 s bs tx msg fence first owns ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->forall b len x,X b len ->owns b len ->w2n msg+176<=w2n b ->YB b len x ->memory t x=memory s x.
Proof.
intros D start Sys At U P SP PL Order Work(hp&H&_&Limit&_&Ready)Gap(h&_&_&_&Ptr&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Bounds)Run Time b len x Region Own Above Cell.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(_&_&_&nib&Nib&_).
pose proof(Ykk input ctxt s0 k sys Ycq s D Sys At)as Eq.
pose proof(Order nib Nib)as Low.
pose proof Cell as(L&_).
refine(Yf5T input ctxt s0 k sys s t ret nib hp x lower X D Sys At U P H Limit(eq_trans Eq Nib)ltac:(lia)ltac:(lia)_ _ Run Time).
- exists b,len;exact(conj Region(conj Cell(Bounds b len Own))).
- refine(YF7 input ctxt s0 k sys s hp ws item lower X D Sys At U P H Limit Work Ready Gap _).
rewrite Run;exact Time.
Qed.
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
Import list.
Import QGo Qjp Qwc Q9Q Qbgk Qbgf Qb6 Qqz QDN QbNG QbEl QbNO Qb9G QbgY Qar QT QU Qan Qr8 QaD QlU QQ Qa6 Qab Qai Q2M QfZ QJ Qb8 Qac Qaa QN SiteTracker QG Qaz QbNT Qbv QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QKS Qc7j Qc7k Qc7l Qas.
Theorem YhaC {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->
(forall before last,reached Yfz c Ycq before ->Ya before(strlit "addr")addr ->YbG before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycq,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Yk6 before last bs tx msg fence first sel) ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->Yk6 c t bs tx msg fence first sel.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YhaA sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&Prefix&A&Km&Cm&Gm&Rm).
apply(Yim c mid t bs tx msg fence first sel Prefix).
refine(Yim mid last t bs tx msg fence first sel _(Yon last t bs tx msg fence first sel Close)).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yfzl Yfz c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yon mid last bs tx msg fence first sel Frame).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Ygnw head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YhU mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Yim mid mark last bs tx msg fence first sel(Yon mid mark bs tx msg fence first sel Entry)).
apply(Yim mark marked last bs tx msg fence first sel(Yha8 sel head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YhU mid mark bs addr Entry Km)Gk Rk K Write)).
apply(Yim marked before last bs tx msg fence first sel(Yon marked before bs tx msg fence first sel Next)).
refine(Yim before done_ last bs tx msg fence first sel _(Yon done_ last bs tx msg fence first sel Exit)).
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcK mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhU mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcK marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(Yfz,c)))<=clock(snd(evaluate(Ycq,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YEn _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YhaD sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ygz c bs addr ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yaw sel item ->Yk6 c t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Apart.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YhaC sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
Sponge(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
intros X RX;split.
2:{ intros b len x Own I High Cell.
exact(YhaB input ctxt s0 k sys before last bs pl tx msg fence first ws item lower v sel X D Sys Visit U P Sponge PL Order Work(proj1 Cb)Apart RX Read End b len x I Own High Cell). }
refine(YgnM input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End X RX).
- destruct KeyOrd;lia.
- apply(YF7 input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfyh before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qc7m.
Module Qc7n.
Import Qb9H QbNb QlU Qcz QdD Qas Qb9G.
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
Import QiX Qei Qbe QbgV QbMV QGo Qjp QbMi QbZ8 Qwd QB3 QOZ QbN2 Qwc QB0 Q9Q Qbgj Qbgl Qb6 Qqz QbMY QbN3 QbMS QbHr Qbgc QbNF QDN QbNG QbHn QbNW QbMR QbHy QbHz QbHx QiA Qar QY QT Qag Qa2 QU QUe Qj2 Qfa QRq QayV QayU Qan Qr8 QaJ Qap Qwo QaD Qaww QaU QdE QQ QbS Qa6 QB2 Qfb Qxn Qab Qai QdT Qce Qaf Qc2 Qao QJ QaV Qb8 Qah Qb53 Qaa Q8D Qm3 QN SiteTracker Qdv QG QEL Qaz Qbv Qae QdX Qad.
Import QKS Qc7i Qc7m Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem YhaE sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yaw(YI9 pl)cache ->Yaw sel cache ->G h ->R h ->lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yk6 x t bs tx msg fence first sel/\G t/\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Apart Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygns head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top&Away)].
- exact(YgVE h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(Yfyf h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(Yfyg x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
apply(Yim x c t bs tx msg fence first sel(Yon x c bs tx msg fence first sel eq_refl)).
exact(YhaD sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Apart).
exact(Ygo1 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y28=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhaF sel input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(Yi guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yaw(YI9 pl)cache ->Yaw sel cache ->G h ->R h ->w2n rec+104<=w2n ev ->YhG h ev rec ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->Yk6 h t bs tx msg fence first sel/\R t/\YdA h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Apart Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfie h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>Yk6 h y bs tx msg fence first sel).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx&Gx&Rx).
split.
{ intros X RX;destruct(Hx X RX)as(RXx&Frame).
split;[|intros;rewrite(f_equal fst Eq:memory y=memory x);eapply Frame;eassumption].
refine(Yi0 x y bs tx msg fence first X RXx Dom Byte _ _).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:Yln x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(Yyr x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(Y06(Yi guestFn_op_sload)h Q Move YM9 _ M sload_checked r t(conj(Yon h h bs tx msg fence first sel eq_refl) (conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YM9 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ refine(Yim h x z bs tx msg fence first sel LiveX _).
refine(YhPz x z bs tx msg fence first sel _(fun u _ H=>LowW u H)).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(Ytw x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
split.
{ refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YwG x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(YbV 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(Ywr guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(Ygnq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
apply(Yim h x z bs tx msg fence first sel LiveX).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YhPz x z bs tx msg fence first sel _ _).
2:{ intros u High ExHi;apply Words;right;lia. }
refine(YJp x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _).
intros u _ I _;exact(Words u I).
- apply bool_decide_spec in Ch.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(YhaE sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Apart Gh Rh Visit Here En Body ltac:(lia))as(Keep&Rest).
exact(conj(Yim h x z bs tx msg fence first sel LiveX Keep)Rest).
+assert(Allowed:YF4 f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Ygnr head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
apply(Yim h x z bs tx msg fence first sel LiveX).
exact(Yha7 sel head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx).
Qed.
Theorem YhaG sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->(YLV start pl \/w2n kb+128<=w2n pl) ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ygz s bs target ->Yba start ws ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Yks pl bs msg cache ->Yaw sel cache ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->Yk6 s t bs tx msg fence first sel.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Apart Rows Gs Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
destruct HeadPath as(phead&AtHead).
pose proof(Ykk input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yef=Some(ValWord kb)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YAL pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=Yk6 s t bs tx msg fence first sel).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Yl2 ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya5 t ev rec).
2:{ destruct Result as(Rt&Qt&St);exact(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
refine(Y8e Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sload)h)in Body.
change(evaluate(Yi guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
assert(Entry:Yfwx start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(Ygns head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Yac _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(Yfap _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(Yfwz input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfwe start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfit start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfiw input ctxt s0 k x(w2n rec)D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(YcE s ev rec(proj1 Live))(Yfwb input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcE s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfir input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(YhaF sel input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(YhU s h bs target Eq Account)Ch Sep OriginHead InputGap Apart Gh Rh Gap Stack Frames Eval Good End)as(Reserve&Ry&Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
refine(Yim s h t bs tx msg fence first sel(Yon s h _ _ _ _ _ _ Eq)_).
refine(Yim h y t bs tx msg fence first sel Reserve _).
refine(YhPz y t bs tx msg fence first sel _(fun u _ H=>Words u H)).
intros X RyX.
pose proof RyX as(top&_&_&_&H&A&Lim&_).
refine(Ytw y t bs tx msg fence first X top top RyX _).
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim).
Qed.
End Qc7n.
Module Qc7o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QkL QbjT QbNr QbY6 Q6P QB3 QbRc QbXw Qwc Q9Q Q8Y QbjV Qbgm QbNs Qq8 QbZo QbZp QbNG Qyq Qar QT QUe Qes Qan Qxq QbQG Qn9 Qcx QaJ QaF QaD QoT QQ QbO Qs5 Qai QJ QeN QaR QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import Qab Qaa Qbv9 Qc7M Qc7n QblT QbV Qgv Qqv Qkk.
Theorem YhaH input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yd9 s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->YeA bs tx msg fence first s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaM s ev rec tail ->YxB s msg ->placeP t ev rec l ->rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target((Res&Pack) &Clear&Capacity)Layout Chain Susp Place.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:YhG s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
destruct(YgFy input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)as((_&Obs) &_).
assert(Keep:forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(YEw s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Watch).
exact(YgW9 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(YhFc s ev rec tail bs pl tx msg fence first ws cache Chain C(proj1 Prefix)Loc(Clear ev E)Susp)as CacheGap.
refine(YhZe s t root stack ev rec tail l bs tx msg fence first hp(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))Call N Hp X C _ _ Place Obs Keep).
- intros O0 R0;exists O0;split;[|auto].
exact(Ygo6 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache initial cm target D M Base Sys Site Time U P Sponge Nib(or_intror Early)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account
Work Prefix Sep0 Loc Rows0 Before Fetch Call O0 R0).
- intros p q I base len Seg x CellX.
destruct C as(owns&Rt&Protect).
destruct(Protect p q I base len Seg)as(Hit&Above).
exact(proj2(YhaG(Yev s p)input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache initial cm target D M Base Sys Site Time U P Sponge Nib HeadPath(or_intror Early)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account
Work Prefix Sep0 Loc(CacheGap p q I)Rows0 Before Fetch Call owns Rt)base len x Hit Seg Above CellX).
Qed.
End Qc7o.
Module Qc7p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qei Qbe Qwd QKY QB3 QbHb QbHm QbEk QbHc QbEl QbHn QbHq QJb QbBg QY QT Qag Qa2 Qj2 Qfa FirstDirectRows Qb9C Qvl QZ Qap QFy Qh2 QaU Qor QdE QQ Qa6 QB2 Qfb Qg2 QdT Qao QJ QdN QhC QN SiteTracker Qaz Qbv Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YFr k))(Yi guestFn_warm_storage_key))frame_keys=true.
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
Import QbEh Qsq SiteTracker Qao QdT Qfb QaU Qaz Qbv Qa6 QiF QJ QT QQ QaI QaQ QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbHo QAS Qap Qh2 QvT.
Import QbHn QbHp QKY Qwd QB3 QdN QhC QbBg Qbe QB2 Qor Qah Qbn.
Import QJb Qj2 Qgq Qfa Qei QZ QFy.
Import Qab QY Qaa QbHq Qgv QkJ QbK Qd3 Qpi Qe0 QeF Qam QaF QkM QdZ.
Import ListNotations.
Import QbHr Qc7K.
Lemma YhaI {F}(x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->placeP x ev rec l/\Yad x ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,w2n rec<=w2n a ->memory z a=memory x a) ->placeP z ev rec l/\Yad z ev.
Proof.
intros Fr Gap((Live&Pl&Cell) &Buf)Keys Words.
pose proof(YcE x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->Yj z ev i=Yj x ev i).
{ intros i I;unfold Yj;apply Words;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(YJy x z ev rec Fr Gap Keys(fun a K=>Words a ltac:(lia))Live)|split].
+intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+now rewrite Same by lia.
- apply(YiV x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold YmO in I;lia|exact Buf].
Qed.
Local Transparent Yh.
Local Lemma storage_lookup_body:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
Theorem YhaJ {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 l r:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->YhG h ev rec ->placeP h ev rec l/\Yad h ev ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->placeP t ev rec l/\Yad t ev.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Live Run Good.
destruct(Yfie h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Run Good)as(_&_&Sites).
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
refine(YfJh(Yi guestFn_op_sload)h(fun x=>placeP x ev rec l/\Yad x ev)
(fun x y H _ _ W=>YhZa x y ev rec l H W)YM9 _ M sload_checked r t
Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YM9 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At(Bank&Meter)En Body Flow.
split;[exact(Y3R _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex&Cur&Empty&Sx).
unfold YcH in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+exact(Yddp x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(Yddq(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Flow(Yem x _ ev eq_refl Meter)).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args b ls rt(proj1 Mx)En)as(-> &Width).
exact(Yddr(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Flow(Yem x _ ev eq_refl Meter)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbV 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(YhZa x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Ywr guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YhZb x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKi(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YhZb x z ev rec l Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+destruct(YfiU h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
apply(YhZb x z ev rec l Fr Gap W).
-- intros k In;exact(YbI k _(@YmU F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- exact(YfaX(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(Sites site x At))as H.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfhX(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(YhaI x z ev rec l Fr Gap W).
-- exact(Yfid(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(Yfab(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v
Mx R' K Order(YcE x ev rec(proj1(proj1 W)))
(Yfhh(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcE x ev rec(proj1(proj1 W)))H)Body).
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
Import Parameters.
Import SourceSemantics.
Import Qwk QKY QB3 QVo QBo QbMS QbMR QbHz Qfa QbHy QbHd QbHx QbHr QbHm QT Qag Qgd QUe Qj2 QRq QayV QayU Qe7 QaJ Qap QayX Qwo Qaww QaU QtV QdE QQ Qa6 Qbk Qab Qaf Qc2 QJ Qaa Q8D QN QG Qf9 Qaz Quh Qbv.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Example sload_route:exists cost,YfU(n2w 84)dispatcher=Some(cost,Some(Ykj(strlit "op_sload"))).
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
Import Qwk QiM QKY QVo QbSR Qar QJ9 QT Qkd Qgd Qj2 Qan Qe7 QaJ QnW QbSS QgB QaU QtV Qqv QQ QbS QbO Qbk Qab Qai QaE QCS QJ Qil Qaa QN QkC QG Qat Qf9 Quh Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Import QbHq QGZ QAS QGc FirstDirectRows QB3 Qap QaI Qbv Qaz QaD Qa6.
Import Qah Qac Qe5 Qgx QbSV Qc7K Qgv QbK QDl Qpi Qd3 Qb0 Qt2 Qd2 QY QZ Qc7p Qq8.
Theorem YhaK {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb a b l:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->let h:=set_locals FEMPTY(dec_clock(YaZ s(n2w 84)))in(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->placeP s ev rec l/\Yad s ev ->placeP t ev rec l/\Yad t ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Order h All Frames Fetch Run Init.
assert(Fn:FLOOKUP Yh(strlit "op_sload")=Some([],(Yi guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
assert(Action:forall z r,evaluate(dispatcher,YaZ s(n2w 84))=(r,z) ->Yaf r ->placeP z ev rec l/\Yad z ev).
{ intros z r Step Good.
refine(YyT(YaZ s(n2w 84))z _ _ _(fun x=>placeP x ev rec l/\Yad x ev)r sload_route(Yxg _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq;exact(YhZa x y ev rec l Eq).
- intros y o Body Flow.
exact(YhaJ h y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b l o
Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Kb Lo Hi All Order Frames Live Init Body Flow). }
split.
2:{ refine(proj2(YdeP s t ev rec _ Fetch Ms Fr Gap(conj(proj1(proj1(proj1 Init)))(proj2 Init))_ Run)).
intros z r Step Good;destruct(Action z r Step Good)as((St&_) &Buf);exact(conj(proj1 St)Buf). }
set(en:=YaZ s(n2w 84)).
rename Ms into M;rename Run into Call.
destruct(YaL YI YA s)as(kk&W).
destruct(Yha s t(n2w 84)kk(proj1 M)Fetch Call W)as(z&j&Cost& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj1(Action z _ Run Logic.I)).
- destruct(proj1(Action z _ Run eq_refl))as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yep u t ev rec(f_equal(@Yy _)End)(Y7o entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import Qai QaV QJe.
Import Qjp QZ4 QbMV QbHl Qb8 Qac SiteTracker Qao.
Import QcI Qaq.
Theorem YhaL input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YOf start(Yl s)bs pl rows n bo arr tx log builder msg fence first ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->placeP s ev rec l/\Yad s ev ->placeP t ev rec l/\Yad t ev.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Run Init.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&_&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YKh input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP Yh(strlit "op_sload")=Some([],(Yi guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YPT main sys s t _ _ _ sload_route Fn Path Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaZ s(n2w 84)))).
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(YgFx start h bs pl rows n bo arr tx log builder msg fence first ev kb a b
Ms Ready(proj1(proj1(proj1 Live)))Fr Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi(proj2(All _ _ Path))Order Head)as Entry.
pose proof(Yfwz input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfwe start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfit start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfiw input ctxt s0 k x(w2n rec)D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(YcE s ev rec(proj1 Live))(Yfwb input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcE s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfir input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
refine(YhaK s t ev rec bs pl rows n bo arr tx log builder msg fence first kb a b l
Ms Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi Order _ Frames Fetch Run Init).
intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))).
Qed.
End Qc7q.
Module Qc7r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QkL QbjT QbNr QbY6 Q6P QB3 QbRc QbXw Qwc Q9Q Q8Y QbjV Qbgm QbNs Qq8 QbZo QbZp QbNG Qyq Qar QT QUe Qes Qan Qxq QbQG Qn9 Qcx QaJ QaF QaD QoT QQ QbO Qs5 Qai QJ QeN QaR QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import Qaa Qbv9 Qc7M Qc7n QblT QbV Qgv Qqv Qkk Qr8 Qc7o QbK Qc7q Qab.
Theorem YhaM input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yd9 s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->YeA bs tx msg fence first s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaM s ev rec tail ->YxB s msg ->Yad s ev ->
(rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev) /\
forall items,Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->exists kept,Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo kept/\
forall q,List.In q kept ->List.In q items.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint
Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Pack Layout Chain Susp Buf.
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:YhG s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
destruct(YhaL input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower l
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call(conj(conj(proj1 X)(proj2(proj2 X)))Buf))as(Place&BufT).
split.
- split;[|exact BufT].
exact(YhaH input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Pack Layout Chain Susp Place).
- intros old Rold.
destruct(Yg1J s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial old Rows0 Rold)as(items&Rows&Both).
assert(Sep:YgC bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
destruct(Ygsx input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib HeadPath(or_intror Early)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(_&_&RowsT&_).
exists items;exact(conj RowsT(fun q I=>proj2(Both q I))).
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
Import Ast HostMemory.
Import Qjt QoU QgR Qoc Qlw Q8Y QbjR Qbqy Qbr0 Qbqz QbSQ Qyq QbVo Qdb Qar QY QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF QbK Qaj QcM Qwo Qbx Qa1 QQ QaK Qcg Qab Qai QaE Qm9 QJ Qac Qaa QN QG Qat Qea.
Import QbuR Qc7N QfP QbXL QUe Qav QDN QaD QaQ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import Ast.
Import ListNotations.
Import QjN Qaz Qc7r Qbul Qwc Qqz Q6P QbVs QfP Q8Y QblT Qc7B QoT QdX.
Lemma YhaN input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=YfE start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yra head edge ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->
(1<clock x ->YxB x msg) ->YkE x ->FLOOKUP(globals x)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(n2w 84)) ->Head y/\YbS start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Joint).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(Yh77 input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
assert(Nonzero:clock en<>0).
{ intro Zero;pose proof Call as E.
rewrite evaluate_eqn in E;cbn[YA evaluate_body extra.OPT_MMAP]in E;rewrite Fetch in E.
change(extra.OPT_MMAP(eval en) [])with(@Some(list(panSem.v 64)) [])in E.
cbn[option.OPTION_BIND]in E.
lazymatch type of E with context[lookup_code ?c ?f ?vs]=>destruct(lookup_code c f vs)as[[? [? ?]]|];[rewrite Zero in E|];discriminate E end. }
change(clock x-1<>0)in Nonzero;specialize(Clear ltac:(lia)).
destruct(YeL x On)as(w&G&Pos&Tick).
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YkU _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yae guestAst _ s0 D)as Base.
assert(FromHead:reached driver head YA en).
{ refine(YkU _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(Ynu bs tx msg fence first x en eq_refl Targets)as Ready.
destruct(YhaM input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Here TimeSys N(proj1 J) (proj1(proj2 J)) (proj1(YqM x en Meter eq_refl))Je
SP Nib(ex_intro _ driver Path)PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key Ready(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)Len(conj(proj1 Cs)(conj(proj1(proj2 Cs))(Yie(dec_clock x)en ev rec((ev,rec)::tail)eq_refl(proj2(proj2 Cs))))) (YhZJ x en msg eq_refl Clear)Buf)as(Post&Rows).
split;[exact Post|split;[|now right]].
refine(YhEy input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path FromHead TimeSys _ Je SP Nib PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key ltac:(lia)Ready Len).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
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
Import QoU Q6P QgR QfP QbuF Qoc QbuH Q8Y Qbv6 Qyq Qdb QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaD Qbx Qa1 QaK Qcg Qbk Qai QaE Qcr QJ QN QiR QG Qat Qea.
Import Qbv7 QbuS Qc7O QUe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Import Qc7s Qbum Qwc QblT Qqz QdX Qaz QbVs.
Theorem YhaO start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lower<=cut ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yra head cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\
YeA bs tx msg fence first x/\YfB x bs pl rows n bo arr tx log buf address msg fence first lo/\
(1<clock x ->YxB x msg) /\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yef=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhFW start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhEz ->YhFW start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhEY.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After Le Prior Credit Snap PL Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)84)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(sload_partition _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeL x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx&Targets&Pack&Clear&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(YhaN input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop
D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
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
Import QbRb Qoc QbRD QbRB Qlw Qbr0 Qdb Qar Qkd Qgq Qh5 Qb0 Qes QaJ QcW FrameIterationWork Qba QbZ Qak QbV QaF QbK Qaj QcM Qqv Qbx Qa1 QQ QaK QbO Qcg Qab Qai QaE QqQ Qm9 QJ Qac Qah QXS QeN Qaa QN QG Qat Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.
 
Lemma YhaP input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=YfE start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->
~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->let en:=Ybk(Ya0(dec_clock x))pc in(forall root stack ev rec tail l u,YaM(dec_clock x)ev rec tail ->reached QG.entry_call start YA en ->nested_frames root stack((ev,rec)::tail) ->rj_inv en ev rec tail l bs tx msg fence first en ->Yad en ev ->evaluate(YA,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u/\Yad u ev) /\
YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u/\
(Y0J en tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y0J u tail bs pl rows n bo arr tx log buf address msg fence first lo)) ->Head y/\YbS start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof Live as(Rd&_&_).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaM(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
destruct(Yjq(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first Nest eq_refl(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen&Cen&_).
assert(Buf:Yad en ev).
{ destruct Bx as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
pose proof(fun u Site=>Body root stack ev rec tail l u Cs Site Nest(conj Xen(conj Cen(fun a _=>eq_refl)))Buf)as Effects.
split.
2:{ apply(YgCE input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E&R&_).
change(Yaz en child prev)in S.
pose proof(proj1 S)as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
destruct(Effects u Site Call)as((((St&_) &_&Obs) &Buffer) &_).
exact(conj(conj St Obs)Buffer). }
destruct(YeL x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(YkU _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(YmY(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Effects u Site Call)as(((Xu&Cu&Ob) &_) &Owned&Rows).
assert(MG:Yy y=Yy u)by exact(f_equal(@Yy _)End).
assert(Cy:Ycr y bs tx msg fence first((ev,rec)::tail))by exact(Yku u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(Yhq u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yd1(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yl y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfYQ start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YVs start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End(Yh76 u _ _ _ _ _ _ _ _ _ _ _ _ Owned)). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(YlC y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(YgAw u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
apply Rows.
exact(YgAw(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo
eq_refl(proj2(proj2 Live)ev rec tail Cs)).
Qed.
End Qc7u.
Module Qc7v.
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
Import QaA QKS Qb6 QZl QT QU Qan Qaj QOL QQ QbS Qs4 Qn5 QWq Qab Qai QJ QiI QnS Qaa QNq QaI QaR QNe QN Qaq QG QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YhaQ sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yk6 s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5z en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yi guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(Post&Own&Keep).
split;[exact(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply Keep;split;[unfold YB in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.
Theorem YhaR sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yk6 s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)as(Post&Own&Keep).
split;[exact(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply Keep;split;[unfold YB in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.
End Qc7v.
Module Qc7w.
Import Qcz QdD.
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
Import Qhe Qbgu QbTm QbMh Qc7v QKS Qwc Qb6 Qqz QbTa QDN QbTJ Qar QT QU Qan Qr8 QaD QQ QbS Qs4 Qn5 Q5I Qab Qai QJ QeI Qac Qaa QN QG QEg QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem YhaS sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->account_key_phase true s tx target ->YeW s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YE0 s ->YE0 en) /\Yk6 s en bs tx msg fence first sel/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFS en tx prior log kb address lo items hp outer registry count/\
evaluate(YqD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgJo input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Yk6 s after bs tx msg fence first sel).
{ apply(Yim s account after bs tx msg fence first sel(Yon s account bs tx msg fence first sel Entry)).
exact(YhaQ sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgJV head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(Yim s after x bs tx msg fence first sel Save(Yon after x bs tx msg fence first sel E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem YhaT sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ycb s bs tx msg fence first target ->YbZ s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YE0 s ->YE0 en) /\Yk6 s en bs tx msg fence first sel/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFS en tx prior log kb address lo items hp outer registry count/\
evaluate(YqD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya4 s account bs tx msg fence first Entry)as Pre.
destruct(Ylf account bs tx msg fence first target(Yca s account bs tx msg fence first target Pre Created)
(YdO s account bs tx Entry Ix))as(Phase&Block).
destruct(YgoS input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Yk6 s after bs tx msg fence first sel).
{ apply(Yim s account after bs tx msg fence first sel(Yon s account bs tx msg fence first sel Entry)).
exact(YhaR sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase
Block Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgJV head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(Yim s after x bs tx msg fence first sel Save(Yon after x bs tx msg fence first sel E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End Qc7w.
Module Qc7x.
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
Import QaA QbTS Qbji Qbgr QbTf QbTe QbTa QU QLu QMU Qr8 QaD Qax0 QQ Qb9 QaI QaR QN Qaq Qas QEg Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YhaU {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YFS s tx floor log kb address lo items hp outer registry count ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->forall b len x,X b len ->YV b len log YJ ->YB b len x ->memory t x=memory s x.
Proof.
intros RX Away M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgoN s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YzJ s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgJa s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YSM outer active).
assert(Group:Yc1 s hp owns(outer::(items++rest))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrU _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))]. }
destruct(YgtJ s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
intros b len x Part;exact(Keep b len x(or_intror Part)).
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YSM r items).
assert(Group:Yc1 s hp owns(r::(rest++active))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrU _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yx r<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeLF s hp kb r Al Tr Earlier)as Q.
destruct(YgJG s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
intros b len x Part;exact(Keep b len x(or_intror Part)).
Qed.
End Qc7x.
Module Qc7y.
Import Qcz QdD.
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
Import Qhe Qbju Qc7w Qwc Qc7x QbZf Qar QT QU Qan Qr8 Qm5 QaD QQ Qs4 Qn5 Qai QJ QeI QaR QN Qaq Qas QG QaQ QaW QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YhaV input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->YcL bs target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Y7 y bs tx msg fence first X ->(forall q,List.In q L ->Yaw X q) ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->forall b len x,X b len ->w2n msg+176<=w2n b ->YB b len x ->memory z x=memory y x.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target/\YeW y bs target).
{ destruct Position as[Early|Hi].
- exact(YgVw y bs pl rows n bo arr tx log builder msg fence first target(Yqh y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase&Block).
destruct(YhaS X input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(Ygtj head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf&Query).
destruct(Save X RY)as(RX&Keep).
intros b len x Part High Cell.
pose proof RY as(_&_&_&_&_&_&_&_&TF&FM&_).
rewrite(f_equal(@memory _ _)Frame:memory z=memory fin),<-(Keep b len x Part Part High Cell).
exact(YhaU en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X
RX Sep Me We Selected A K T(fun _=>Query)Update b len x Part ltac:(right;lia)Cell).
Qed.
Theorem YhaW input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->Ycb y bs tx msg fence first target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Y7 y bs tx msg fence first X ->(forall q,List.In q L ->Yaw X q) ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->forall b len x,X b len ->w2n msg+176<=w2n b ->YB b len x ->memory z x=memory y x.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
destruct(YhaT X input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof Selected as(_&_&_& (_&Slot&_&_&Ptr&_&_&_& (Ro&_) &_) &_).
pose proof(YgVr en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer(Yca y en bs tx msg fence first target(fun O H=>proj1(Save O H))Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl(proj2 Slot)Ptr(proj1 Ro))as Query.
destruct(Save X RY)as(RX&Keep).
intros b len x Part High Cell.
pose proof RY as(_&_&_&_&_&_&_&_&TF&FM&_).
rewrite(f_equal(@memory _ _)Frame:memory z=memory fin),<-(Keep b len x Part Part High Cell).
exact(YhaU en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X
RX Sep Me We Selected A K T(fun _=>(or_intror(or_introl(or_intror Query))))Update b len x Part ltac:(right;lia)Cell).
Qed.
End Qc7y.
Module Qc7z.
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
Import QGo Qjp QbSX QKS Qwc Q9Q Qbgk Qbgf Qqz QDN QbNG Qc7j QbgY Qc7l Qar QT QU Qan Qr8 QaD QlU QQ Qa6 Qab Qai Q2M QfZ QJ Qb8 Qac Qaa QN Qas QG Qaz QbNT Qbv QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem YhaX {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->
(forall before last,reached original c Ycq before ->Ya before(strlit "addr")addr ->YbG before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycq,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Yk6 before last bs tx msg fence first sel) ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->Yk6 c t bs tx msg fence first sel.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YZ2 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yon c t bs tx msg fence first sel Frame).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Ygnw head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YhU c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Yim c mark t bs tx msg fence first sel(Yon c mark bs tx msg fence first sel Entry)).
apply(Yim mark marked t bs tx msg fence first sel(Yha8 sel head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YhU c mark bs addr Entry Key)Gk Rk K Write)).
apply(Yim marked before t bs tx msg fence first sel(Yon marked before bs tx msg fence first sel Next)).
refine(Yim before done_ t bs tx msg fence first sel _(Yon done_ t bs tx msg fence first sel Exit)).
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcK c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(YhU c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcK marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycq,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YEn _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YhaY sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ygz c bs addr ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yaw sel item ->Yk6 c t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Apart.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YhaX sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
intros X RX;split.
2:{ intros b len x Own I High Cell.
exact(YhaB input ctxt s0 k sys before last bs pl tx msg fence first ws item lower v sel X D Sys Visit U P Sponge PL Order Work(proj1 Cb)Apart RX Read End b len x I Own High Cell). }
refine(YgnM input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End X RX).
- destruct KeyOrd;lia.
- apply(YF7 input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfyh before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qc7z.
Module Qc80.
Import Qb9H Qcz QdD Qas Qb9G.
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
Import QGo Qjp Qc7m QhH QbZ8 Qc7z Qxl QKS Qwc Q9Q Qbgo Qbgp Qbgl Qqz QbNb QbTq QbTr QbTy QbUX QDN QbNG QiA Qar QY QT QU Qan Qr8 Qap QaD QdE QQ Qa6 Qab Qai Qao QJ Qb8 Qac Qaa QaR QN Qas SiteTracker QG Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem YhaZ sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yaw(YI9 pl)cache ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(Yaw sel cache ->Yk6 x t bs tx msg fence first sel).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YgoJ head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YMc x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(Ygo9 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
- intros Apart.
apply(Yim x c t bs tx msg fence first sel(Yon x c bs tx msg fence first sel eq_refl)).
exact(YhaY sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Apart).
Qed.
Theorem Yhaa sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Ygz x bs target ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Y7 h bs tx msg fence first sel ->Yaw sel cache ->
(G t/\R t) /\Yk6 x t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Own Away.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YMd h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgoJ head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b YoR read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YMc u target read_args op ol ort(Yc2 _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ygo9 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(YhU u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhe h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgoD input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YhU u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof(YhU x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJz x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
{ exact(Ygo1 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YhU z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YAL pl bs msg next ltac:(lia)ltac:(lia)LocZ)
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time). }
{
destruct Own as(base&_&_&_&Hbase&_&_&_&_&_&_&_&_&_&_&_&_&_&_&FitX).
assert(Apart:Yaw sel next).
{ refine(First base _ sel Away FitX).
intros u0 Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yo in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgKr h u0 base(proj1 M)Hbase Bound(Yn _ _ _ _ _ _ Original Path))as(top&Pt&Growth&_).
exists top;auto.
}
apply(Yim x c t bs tx msg fence first sel(Yon x c bs tx msg fence first sel eq_refl)).
exact(YhaD sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YhU z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time Apart). }
Qed.
End Qc80.
Module Qc81.
Import Qb9H Qcz QdD.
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
Import Qjp QbMi Qhe QhH QbZ8 Qbjv QbMh QKS Qwc QbqP QbuJ QbqR Q9Q Qbgw Qbgp Qb6 Qqz Qbgy Qbh1 QbN6 QbNb QbTq QbTt QbUE QbTu QDN QbNG Qc7h QbuT Qc80 Qbuf Qar QY QT Quw Qcc Qvl Qan Qr8 Qap Qh2 Qm5 QaD QaU QAK QdE QQ Qa6 Qab Qai Qao QJ Qb8 Qaa QaR QN Qaq Qas SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Yhab sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->
(Ycb h bs tx msg fence first target \/YcL bs target) ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Y7 h bs tx msg fence first sel ->Yaw sel cache ->sel base len ->w2n msg+176<=w2n base ->YB base len loc ->G h ->R h items ->let Live:=fun u=>G u/\Yoo origin u bs tx msg/\memory u loc=memory h loc/\YZ7 h u bs pl rows n bo arr tx log builder msg fence first in
Yoo origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->YN site(strlit "set_storage")args ->Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->memory t loc=memory h loc.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Part High CellX Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_).
pose proof(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
pose proof Own as(top0&_&_&_&_&_&Hi0&_&TF0&FM0&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds base len Part)as(_&_&End0).
destruct CellX as[Lx Hx].
change(w2n top0<=scratchStart)in Hi0.
assert(Done:Live t);[|exact(proj1(proj2(proj2 Done)))].
refine(YgKT h t ev Live r lower M Ev Fr _ _(conj Gh(conj Ih(conj eq_refl(fun _ _ RX=>RX))))Run Good Time).
- intros x y Mx Op(Gx&Ix&Mem&Pre).
pose proof(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
assert(My:memory y loc=memory h loc)by(rewrite(proj2(proj2(proj2 Op))loc ltac:(lia));exact Mem).
refine(conj Gy(conj _(conj My(Ygoe h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre)))).
destruct Op as(_&Dm&B&W).
pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(Y57 origin x y bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM y Gy)
(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x y hp(RM x Gx)(RM y Gy)H Dm B _))Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here(Gx&Ix&Mem&Pre)En Body Bound.
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx(conj Gl(conj Dom(conj Byte _)))Gx).
intros ptr H;change scratchStart with(w2n Yz)in H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- exact(YfyM head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia)Before ltac:(lia)O BA Low Gl Dom Byte W).
- exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL(proj1 Order)Gap ltac:(lia)O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(Y57 origin x z bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM z Gz)_ Dom Ix).
pose proof(RM x Gx)as(top&_&_&_&H&_&Cap&_).
destruct Eff as[S|[W|W]].
- refine(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- refine(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros;apply W;right;lia.
- exact(YhEO x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
split.
{ rewrite<-Mem;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(Yur ev loc Fr Bad)as LL;change(scratchStart<=w2n loc)in LL;lia.
- apply W;right;lia.
- apply W;right;lia. }
refine(Ygod h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(Ygoh head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_&Rx).
destruct(proj2(YgoI head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(YhEb origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML Order(RM e Ge)
(proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix)Body). }
pose proof(Yha6 sel head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low Ge(YcN x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)as Wp.
assert(Next:Yk6 x z bs tx msg fence first sel)by exact(Yim x e z bs tx msg fence first sel(Yon x e bs tx msg fence first sel eq_refl)Wp).
split.
{ rewrite<-Mem;exact(proj2(Next sel(Pre(RM x Gx)sel Own))base len loc Part Part High(conj Lx Hx)). }
intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+destruct(YgoY input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
destruct(YhaZ sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as(_&Next).
destruct(YhEq origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz&_) &Keep). refine(conj Gz(conj(Keep Ix) (conj _ _))).
*rewrite<-Mem;exact(proj2(Next Away sel(Pre Rx sel Own))base len loc Part Part High(conj Lx Hx)).
*intros _;exact(YeO h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:Ygz x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(Ylf x bs tx msg fence first target(Yca h x bs tx msg fence first target(Pre(RM x Gx))Created)Index))as(hq&item&Pq&Sq&Rq&Wq&Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(Ygtm x bs pl rows n bo arr tx log builder msg fence first target(RM x Gx)Index Pos). }
destruct(Yhaa sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Own Away)as(_&Next).
destruct(YhEr origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz&_) &Iz).
refine(conj Gz(conj Iz(conj _ _))).
*rewrite<-Mem;exact(proj2(Next sel(Pre(RM x Gx)sel Own))base len loc Part Part High(conj Lx Hx)).
*intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+exact(Write site args x p ls rt v z At Here(conj Gx(conj Ix(conj Mem Pre)))En Body Bound).
Qed.
End Qc81.
Module Qc82.
Import Qcz QdD.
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
Import Qjp Qhe Qbuh Qbgu Qbgz QhH Qbud QbZ8 Qbjv QbMh Qwc QbqR Q9Q Qb6 Qqz QbhC Qc7y QbNb QbZN QbUa QDN QbNG Qc81 Qty QiA Qar QY QT Qan Qr8 Qap Qm5 QaD QaU QdE QQ Qa6 Qab Qai QJ Qb8 QeI Qaa QaI QaR QN Qaq Qas SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Yhac sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->
(Ycb h bs tx msg fence first target \/YcL bs target) ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Yf9 h tx ->Y7 h bs tx msg fence first sel ->Yaw sel cache ->
(forall q,List.In q items ->Yaw sel q) ->lo<=w2n stop ->sel base len ->w2n msg+176<=w2n base ->YB base len loc ->G h ->R h items ->Yoo origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->memory t loc=memory h loc.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Own Away Apart Packet Part High CellX Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(Yhab sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Part High CellX Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here(Gx&Pins&Mem&Pre)En Body Bound.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YSr h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(Ygof input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_&Rows&_) &_);exact Rows.
- destruct(Ygtn input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_&Rows&_);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YDf y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdO x y bs tx eq_refl Ix)as Iy.
assert(Result:G z/\Yoo origin z bs tx msg/\
(Yao z bs pl rows n bo arr tx log builder msg fence first ->Yb8 y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(YgoU input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
destruct(YhEu origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)
(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz Post)).
- destruct(YhEo origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz(Ygp4 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz&Iz&Post).
refine(conj Gz(conj Iz(conj _ _))).
{ rewrite<-Mem.
pose proof(Ya4 x y bs tx msg fence first eq_refl sel(Pre(RM x Gx)sel Own))as RY.
destruct Position as[Position|Pos].
- exact(YhaW input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v sel
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg RY Apart Kpl Older Above Packet Body Bound base len loc Part High CellX).
- exact(YhaV input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v sel
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
Addr KeyArg RY Apart Kpl Older Above Packet Body Bound base len loc Part High CellX). }
intro Rt;refine(YeO h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(YeO x y z bs tx msg fence first(Ya4 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qc82.
Module Qc83.
Import QlU Qcz QdD.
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
Import QGo Qjp QIx Qhe QbXO QhH QB3 Qxl Qwc QbqR Qb8V Q9Q Qee Qb6 Qqz QbNb QDN QbNG Qc82 Qty Qar QY QT Qag QUe Qfa QRq QayV QayU Qan Qr8 QaJ QZ Qap Qwo Qm5 QaD QgB Qaww QdE QQ Qab Qai Qaf Qc2 QJ QaV Qb8 Qah Qaa Q8D QaR QN Qaq Qas SiteTracker QG Qaz Qbv QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem sstore_dispatch_word sel base len watch ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YdR s bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first s ev ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->Yf9 s tx ->w2n msg+176<=lo ->YJ9 s bs tx msg ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yba start ws ->w2n pl+64<=w2n ws ->Ycf s ws bs ->Yks pl bs msg cache ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->Y7 s bs tx msg fence first sel ->Yaw sel cache ->
(forall q,List.In q items ->Yaw sel q) ->lo<=w2n stop ->sel base len ->w2n msg+176<=w2n base ->YB base len watch ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Work PW Placed Location Prefix Sep Rows Own Away Apart Packet Part High CellX Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))as(cm&target&Ptr&Cell&Safe&Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
pose proof(YcE s ev rec(proj1 Live))as Lrec.
pose proof Own as(top&_&_&_&_&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds base len Part)as(_&_&Less).
pose proof(proj2 CellX)as EndWord.
change(w2n top<=scratchStart)in Hi.
refine(proj2(YgR1 85(or_introl eq_refl)main sys s t ev rec watch(proj1(proj1 Live))Path Fetch Ms Fr Gap _ _ Run)).
{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];subst watch;rewrite Yq in EndWord by lia;lia. }
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sstore)h)in Body.
change(evaluate(Yi guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Ykk input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Yf9 h tx)by(exact(proj2(Ygw s h tx msg Eq)Marks)).
assert(Mode:Ycb h bs tx msg fence first target \/Qm5.YcL bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(Yca s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Created). }
rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s).
exact(Yhac sel base len watch s input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yac _ _ _ _ A))Safe Ptr Cell(YhU s h bs target Eq Account)Ch Sep Mode PW(Yoi s h ws bs Eq Placed)Location Hm(Ya4 s h bs tx msg fence first Eq sel Own)Away Apart Packet Part High CellX
HereG(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows)
(pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl)))Older Above Eval Good End).
Qed.
End Qc83.
Module Qc84.
Import Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbh2 QB3 Qwc Qc7M Q8Y QbhG Qyq QbvS Qty Qar QT QUe Qes Qan Qxq Qcx QaJ QaF QbK QaD QoT Qqv QQ QbO Qab Qai QJ QeI QeN Qkk Qaa QaI QN Qaq QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Theorem Yhad input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yd9 s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yf9 s tx ->YbZ s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yad s ev ->Yao t bs pl rows n bo arr tx log builder msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yev s p b len ->forall x,YB b len x ->memory t x=memory s x) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables Heap.
destruct(YhGF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf)as(Obs&Place&Buffer&Hot).
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:YhG s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
pose proof(proj1 L)as(hp&_&_&_&Hp&_).
split;[|exact Buffer].
refine(YhZe s t root stack ev rec tail l bs tx msg fence first hp(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))Call N Hp X C _ Heap Place Obs Hot).
intros owns Init;exists owns;split;[|auto].
destruct(proj1 Target ev E)as(pm&addr&Ptr&Cell& [K|K] &Where).
- refine(proj1(YgpA input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL Fr Gap Align L(proj1 Ix)_ Before KeyGap After ltac:(lia)BA ltac:(lia)Older Marks Key Layout Fetch Call)Tables owns Init).
exists pm,addr;auto.
- refine(proj1(Ygok input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L(proj1 Ix)_ Before KeyGap After ltac:(lia)BA ltac:(lia)Older Marks Key Layout Fetch Call)Tables owns Init).
exists pm,addr;auto.
Qed.
End Qc84.
Module Qc85.
Import Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH BBCopy Qbv9 Qbjd Qbjx QbbE QB3 QbRc QbRD Qwc Q9Q Q8Y Qbjg QbNs Qbb5 QbZ0 QbNG Qyq Qty Qar QT QUe Qgq Qes Qan Qxq QbQG Qn9 Qcx QaJ QZ QbV QaF QaD QoT QQ QbO Qai QJ QeI QeN QN QG Qaz QoS QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Theorem Yhae input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yd9 s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yf9 s tx ->YbZ s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaM s ev rec tail ->Y0J s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Yd1 s t ev rec ->Y0J t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Chain Old Obs.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:YhG s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&Slot&Account).
destruct(proj1 Target ev E)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
intros p prev I.
destruct(YhFb p prev rec tail I)as(ch&J).
assert(Edge:Yxt s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target))ch p Edge))))as LogP.
assert(Single:Ycr s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns&Rt&All);exists owns;split;[exact Rt|].
intros q r[Eq|Bad];[injection Eq as<- <-;exact(All p prev(or_intror I))|contradiction]. }
pose proof(YgtH s bs tx msg fence first p prev[]Single LogP)as RX.
destruct(YlG _ _ _ _ _ N p prev I)as(AboveP&Fp).
assert(Hi:Ypo s t ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros x Xhi;apply Obs;split;[right;exact Xhi|].
intro Ex;subst x;rewrite Yq in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Y1X s t ev p prev Hi Fp AboveP(proj1(proj2(proj1(proj2 X)))p prev I))as Back.
destruct(Ykg s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YKB ev(ev+n2w 112)%w).
{ intros i Im Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in Im;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YK9 s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Old p prev I))as(L0&Live0&Safe).
destruct(Yg1J s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:YgC bs pl bo tx log msg fence items cache).
{ intros base len c width J0 Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J0 as[Y|[Y|[Y|[Y|[Y|[Y|[Y|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
destruct Position as[K0|K0].
- destruct(Ygtp input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target(YcJ s p)items ws cache(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q H=>Safe q(proj2(Both q H)))Off112 ltac:(lia)Lev)as(_&RT&advanced&RowsT&Apart).
apply(Y3O t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT).
intros q Hit base len c width Alloc;exact(Apart q Hit base len c width(Back base len Alloc)).
- destruct(YgtD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target(YcJ s p)items ws cache(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q H=>Safe q(proj2(Both q H)))Off112 ltac:(lia)Lev)as(_&RT&advanced&RowsT&Apart).
apply(Y3O t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT).
intros q Hit base len c width Alloc;exact(Apart q Hit base len c width(Back base len Alloc)).
Qed.
End Qc85.
Module Qc86.
Import Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbv9 Q6P QB3 QbRD Qwc QbQE Q8Y QbNs QbNG Qyq Qc83 Qc84 Qc85 QblT Qty Qar QT QUe Qes Qan Qxq QbQG Qcx QaJ QbV QaF QbK QaD QoT Qqv QQ QbO Qai QJ QeI QiI QeN Qkk QaI QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Theorem Yhaf input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yd9 s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yf9 s tx ->YbZ s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yad s ev ->Yao t bs pl rows n bo arr tx log builder msg fence first ->YaM s ev rec tail ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YxB s msg ->Y0J s tail bs pl rows n bo arr tx log buf address msg fence first lo ->
(rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev) /\
Y0J t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables Chain((Res&Pack) &Clear&_)Susp OldTail.
assert(Post:rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev).
2:{ split;[exact Post|].
exact(Yhae input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Chain OldTail(proj2(proj2(proj1 Post)))). }
refine(Yhad input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables _).
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:YhG s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
destruct Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
intros p prev I base len Seg watch CellX.
pose proof(YhFc s ev rec tail bs pl tx msg fence first ws cache Chain C(proj1 Prefix)Loc(Clear ev E)Susp p prev I)as Away.
destruct C as(owns&Rt&Protect).
pose proof(YdY s bs tx msg fence first owns(Yev s p)
(fun u v H=>proj1(Protect p prev I u v H))Rt)as RX.
assert(Old:packet_live s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
{ destruct I as[Eq|InTail];[injection Eq as<- <-;exact(Pack ev E)|exact(OldTail p prev InTail)]. }
destruct(YK9 s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Old)as(L0&Live0&Safe).
destruct(Yg1J s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:YgC bs pl bo tx log msg fence items cache).
{ intros b0 l0 c width J0 Seg0;apply(Sep0 b0 l0 c width);[|exact Seg0].
destruct J0 as[Y|[Y|[Y|[Y|[Y|[Y|[Y|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
refine(sstore_dispatch_word(Yev s p)base len watch ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L(proj1 Ix) (proj1 Target ev E)Before KeyGap After O BA Low Older Marks Above(YQ3 s bs pl rows n bo arr tx log builder msg fence first Joint)Key Work PW Placed Loc Prefix Sep Rows RX Away _ Packet Seg(proj2(Protect p prev I base len Seg))CellX Fetch Call).
intros q J u v c width H;exact(Safe q(proj2(Both q J))u v c width(or_introl H)).
Qed.
End Qc86.
Module Qc87.
Import QlU Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QoU Qc7B Qc7u QbVs Q6P QgR QfP Qoc QbRD Qwc Qlw Q8Y Qqz Qyq QbVo Qbuk Qc86 QblT Qdb Qar QT Qav QUe Qan QaJ QcW FrameIterationWork Qba QbZ Qak Qaj QcM QaD QoT Qbx Qa1 QQ QaK Qcg Qab QjN Qai QaE Qm9 QJ Qaa QN QG Qat Qaz QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import Ast.
Import ListNotations.
Lemma Yhag input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=YfE start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yra head edge ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->
(1<clock x ->YxB x msg) ->YkE x ->FLOOKUP(globals x)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(n2w 85)) ->Head y/\YbS start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Older Above Packet Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch.
pose proof(Ykk input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(Prior x Past On Strict)as(_&_&Joint).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(YhaP input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
assert(Nonzero:clock en<>0).
{ intro Zero;pose proof Call as E.
rewrite evaluate_eqn in E;cbn[YA evaluate_body extra.OPT_MMAP]in E;rewrite Fetch in E.
change(extra.OPT_MMAP(eval en) [])with(@Some(list(panSem.v 64)) [])in E.
cbn[option.OPTION_BIND]in E.
lazymatch type of E with context[lookup_code ?c ?f ?vs]=>destruct(lookup_code c f vs)as[[? [? ?]]|];[rewrite Zero in E|];discriminate E end. }
change(clock x-1<>0)in Nonzero;specialize(Clear ltac:(lia)).
destruct(YeL x On)as(w&G&Pos&Tick).
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YkU _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yae guestAst _ s0 D)as Base.
assert(FromHead:reached driver head YA en).
{ refine(YkU _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(Ynu bs tx msg fence first x en eq_refl Targets)as Ready.
assert(HeadU:YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u).
{ refine(YhEx input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path FromHead TimeSys _ Je SP Nib PL Before After O BA Low Older Above Packet KeyGap Kpl Fetch Call Ge Key ltac:(lia)Ready Len).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))). }
assert(Old:Y0J en tail bs pl rows n bo arr tx log buf address msg fence first lo)by exact(YgAw(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(proj2(proj2 Live)ev rec tail Cs)).
destruct(Yhaf input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Here TimeSys N(proj1 J) (proj1(proj2 J)) (proj1(YqM x en Meter eq_refl))Je
SP Nib OriginHead(ex_intro _ driver Path)PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key(proj1(proj2 Ready)) (proj2(proj2(proj1(proj1 Je))))Older Above Packet Ready Len Buf(proj1(proj1(proj1 HeadU)))
(conj(proj1 Cs)(conj(proj1(proj2 Cs))(Yie(dec_clock x)en ev rec((ev,rec)::tail)eq_refl(proj2(proj2 Cs)))))
(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)
(YhZJ x en msg eq_refl Clear)Old)as(Post&Rows).
exact(conj Post(conj HeadU(fun _=>Rows))).
Qed.
End Qc87.
Module Qc88.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QoU Q6P QgR Qwc Q8Y Qc7t Qyq Qc87 Qbun QblT QbuS Qbv7 QT QUe Qan Qba QaD Qbx Qa1 QaK Qcg Qbk Qai QJ QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Theorem Yhah start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->lower<=cut ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yra head cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\
YeA bs tx msg fence first x/\YfB x bs pl rows n bo arr tx log buf address msg fence first lo/\
(1<clock x ->YxB x msg) /\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yef=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhFW start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhF1 ->YhFW start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhEY.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After Older Above Packet Le Prior Credit Snap PL Other.
refine(YhaO start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop
D Eq Sys Path U P Time Floor Nib ltac:(lia)BA ltac:(lia)Gap Before After Le Prior Credit Snap PL _).
intros x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)85)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(YhF2 _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeL x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx&Targets&Pack&Clear&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(Yhag input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop
D U P Sys Path Time Floor Nib O BA Low Gap Before After Older Above Packet Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qc88.
Module Qc89.
Import Qan Qd6.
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
Import Qaq Qae QZ Qas QG QQ QJ QU.
Open Scope N_scope.
Import QaR QC7 Qa9 Qbq Qbd.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qan Qas Qa9 Qaq Qae Qa3 QU QQ QJ Qbh QaR Qbd Qbq QcK.
Import Base.
Import words alignment.
Import QU QZ QQ QJ Qaq Qae Qbh Qa9 Qbd Qbq QcK Qa3 QaR.
Import QC7 Qd6 Qboq QsS Qn0 Qc29 QaD0 QdA Qai Qys Qb81 QFP Qc2B Qbp9 QbP.
Theorem Yhai {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop):Y7 s bs tx msg fence first owns ->YFd s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->w2n msg+176<=w2n packet ->owns packet bytes ->memaddrs t=memaddrs s ->be t=be s ->
(forall h,Yo s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->YeZ s bs arr ->YeZ t bs arr.
Proof.
intros Runtime(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&_)After Own Dom Byte WriteAll R0.
pose proof Runtime as(h&os&fs&ws&Ptr&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,Yh8 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Write;unfold YB in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(Ycw s hp _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold YV in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(Yhx s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.
Theorem Yhaj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:mapped s ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
(forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(T&C&S)After Own Len D B Keep Keys St.
pose proof T as(h&os&fs&ws&H&_&_&Bs&Tx&Fence&_&_&_&_&_&_&_&_&_&Limit).
pose proof(Limit packet bytes Own)as(_&_&End).
pose proof(w2n_lt h).
assert(Hp:forall p,Yo s p ->Yo t p)by(intros p P;unfold Yo;rewrite Keys by(cbn;tauto);exact P).
split.
- apply(Yh4D s t bs tx msg fence first owns packet bytes T Own Len ltac:(lia)ltac:(lia)After ltac:(lia));try assumption;apply Keys;cbn;tauto.
- split.
+apply(YhRc s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)h h msg fence first owns packet bytes M C H(Hp h H)(N.le_refl _)T Own After ltac:(lia));try assumption;try(apply Keys;cbn;tauto).
intros a _ Apart;apply Keep;intros i I E;subst a;rewrite Yq in Apart by lia;lia.
+apply(Yf1l s t bs tx buf arr msg fence first owns T S D B Hp St).
intros p P a _ A;apply Keep;intros i I E;subst a.
destruct A as[Early|(b&len&Cell&Away)].
*rewrite Yq in Early by lia;lia.
*specialize(Away packet bytes Own);unfold YV in Away;unfold YB in Cell;rewrite Yq in Cell by lia;lia.
Qed.
End Qc89.
Module Qc8A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qjp QhH Qfo Qpp Qxf Qboj Qbp7 QbNb Qar QT Qag QbF Q8G QZ QQ Qbp9 QFP Qaf QJ Qe9 QaR Qaq Qne QbN Qae Qa3.
Open Scope N_scope.
Import lemmas.
Import list.
Import extra.
Import QbpN QbpA Qb9 Qfh QsT Qas Qac QcI.
Lemma Yhak {F}(s:state 64 F)ws bs pl msg X Y item q:Yg9 s ws bs pl msg X item ->Yg9 s ws bs pl msg Y q ->q=item.
Proof.
intros(_&_& (_&P) &_&_& (top&B' &W' &S' &T') &_)
(_&_& (_&Slot) &_&_& (stop&B&W&S&T) &_).
refine(Ya8 s stop top q item(conj B(conj W(conj S(YJz _ _ _ _ _ _ T))))
(conj B'(conj W'(conj S'(YJz _ _ _ _ _ _ T'))))_).
congruence.
Qed.
Definition Yhal {F}(b:state 64 F)bs pl msg sources:=forall ws item X,FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->Yg9 b ws bs pl msg X item ->forall p k,YdF msg item p k ->forall q l,Ydp sources q l ->YV q l p k.
Lemma Yham {F}(s t b:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet sources:Yh4E s bs pl rows n bo arr tx log buf msg fence first packet ->
(forall r,List.In r sources ->Yau r=32 ->cache_safe_row s r) ->88<=w2n pl ->w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yl b=Yl t ->Yhal b bs pl msg sources.
Proof.
intros(ws&item&kb&PW& (Live&_) &Placed&Loc&Gap)Rows Low Bound Fit D Byte Keep Name Frame.
pose proof Live as(h&Ptr&_&_&_&W&Slot&Width&Older&Ready).
assert(Data:Yg9 s ws bs pl msg(YdF msg item)item).
{ exact(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj(ex_intro _ h Ready)(conj Loc(fun _ _ J=>J)))))))). }
change(Yhal(Yl b)bs pl msg sources);rewrite Frame.
change(Yhal t bs pl msg sources).
intros w q X Key At p k High u l(r&I&Size&Seg).
rewrite Name,W in Key;injection Key as<-.
assert(Next:Yg9 t ws bs pl msg(YdF msg item)item).
{ refine(Yh3L s t ws bs pl msg _ item Low D Byte _ _ Data).
- intros c len a J C;apply Keep;intros i Lt E;subst a.
pose proof(Gap c len J)as Apart;unfold YB in C;unfold YV in Apart.
rewrite Yq in C by lia;lia.
- intros a _ E;apply Keep;intros i Lt Eq;subst a;rewrite Yq in E by lia;lia. }
pose proof(Yhak t ws bs pl msg _ _ item q Next At)as Eq;subst q.
exact(Rows r I Size ws item Live u l p k Seg(proj1 High)).
Qed.
End Qc8A.
Module Qc8B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qdh Qoh Qf7 Qaq Qep Qq7.
Open Scope N_scope.
 
Definition Yhan(z y:YAx):YAx:=fun ad k b len=>YwU(z ad k)b len/\YwU(y ad k)b len.
Lemma Yhao(z:word 64->N->Prop)b n m:YwU z b n ->m<=n ->YwU z b m.
Proof. intros(p&l&H&A&B)L;exists p,l;split;[exact H|lia]. Qed.
Lemma Yhap(z:word 64->N->Prop)b n:z b n ->YwU z b n.
Proof. intros H;exists b,n;split;[exact H|lia]. Qed.
Lemma Yhaq {F}(s:state 64 F)z y ad k off width:YKx s(z ad k)ad off width ->YKx s(y ad k)ad off width ->YKx s(Yhan z y ad k)ad off width.
Proof.
intros(l&d&n&c&A&W&B&C&D&E&G&H&L&R)
(l' &d' &n' &c' &A' &W' &B' &C' &D' &E' &G' &H' &L' &R').
rewrite A in A';injection A' as<-.
pose proof(proj1 W')as J;rewrite(proj1 W)in J;injection J as<-.
assert(Header:YwU(Yhan z y ad k)l 24)by(apply Yhap;exact(conj L L')).
destruct(N.le_ge_cases c c')as[U|U].
- exists l,d,n,c;do 9(split;[assumption|]).
apply Yhap;split;[exact R|exact(Yhao _ _ _ _ R' (N.mul_le_mono_r _ _ width U))].
- exists l,d,n',c';do 9(split;[assumption|]).
apply Yhap;split;[exact(Yhao _ _ _ _ R(N.mul_le_mono_r _ _ width U))|exact R'].
Qed.
Definition joined_parts(a b:word 64->N->Prop)p k:=a p k \/b p k.
Definition Yhar(r t:word 64->Prop)ad:=r ad/\t ad.
Lemma Yhas {F}(s:state 64 F)hp a b r t z y:account_list_catalog s hp a r z ->account_list_catalog s hp b t y ->account_list_catalog s hp(joined_parts a b)(Yhar r t)(Yhan z y).
Proof.
intros[L R C D E H] [L' R' C' D' E' H'];constructor.
- intros ad[A B]k;exact(Yhaq s z y ad k _ _(L ad A k)(L' ad B k)).
- intros ad[A B];destruct(R ad A)as(p&l&S&U).
exists p,l;split;[now left|exact U].
- intros ad k p n[A B] [(q&l&S&U&V)_].
destruct(C ad k q l A S)as(w&m&T&X&Y);exists w,m;split;[now left|lia].
- intros ad peer k p n[A _] [B _] [(q&l&S&U&V)_].
destruct(D ad peer k q l A B S);unfold YV;lia.
- intros ad peer k j[A _] [B _]N0 p n q m[(u&i&S&X&Y)_] [(v&l&T&U&V)_].
destruct(E ad peer k j A B N0 u i v l S T);unfold YV;lia.
- intros ad k p n[A _] [(q&l&S&U&V)_];pose proof(H ad k q l A S);lia.
Qed.
Lemma Yhat a b r t z y p n:Ycx a r z p n \/Ycx b t y p n ->Ycx(joined_parts a b)(Yhar r t)(Yhan z y)p n.
Proof.
intros[((q&m&Q&X) &D&E)|((q&m&Q&X) &D&E)].
- split;[exists q,m;split;[now left|exact X]|split].
+intros ad[A _];exact(D ad A).
+intros ad k u l[A _] [(v&i&S&U&V)_].
destruct(E ad k v i A S);unfold YV;lia.
- split;[exists q,m;split;[now right|exact X]|split].
+intros ad[_ A];exact(D ad A).
+intros ad k u l[_ A] [_(v&i&S&U&V)].
destruct(E ad k v i A S);unfold YV;lia.
Qed.
End Qc8B.
Module Qc8C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc8B Qdh QzZ Qb4S Qdi QdO Qfp QmF QnH QcC Qgh QfU QBM.
Open Scope N_scope.
Lemma Yhau {F}(s:state 64 F)(hp:word 64)tab k n o pos cap nx k' n' o' pos' cap' nx':YdI s tab k n o pos 20 24 cap ->Ydh s tab(n2w 0)nx cap 24 ->w2n o+(cap+1)*8<=w2n hp ->YdI s tab k' n' o' pos' 20 24 cap' ->Ydh s tab(n2w 0)nx' cap' 24 ->w2n o'+(cap'+1)*8<=w2n hp ->k=k' /\n=n' /\o=o' /\cap=cap'.
Proof.
intros(_&_&_&_&_&_&_&K&N0&_&O)H B(_&_&_&_&_&_&_&K' &N' &_&O')H' B'.
refine(conj(Yetq _ _ _ _ _ K K')(conj(Yetq _ _ _ _ _ N0 N')(conj(Yetq _ _ _ _ _ O O')_))).
pose proof(w2n_lt hp);apply Yetr;[lia|lia|].
exact(Yetq s tab 80 _ _(H 80 _(or_intror(or_intror(or_introl eq_refl))))
(H' 80 _(or_intror(or_intror(or_introl eq_refl))))).
Qed.
Lemma Yhav {F}(s:state 64 F)hp tab a b(r t:word 64->Prop):Ynv s hp tab 20 24 a(fun _ ad=>r ad) ->Ynv s hp tab 20 24 b(fun _ ad=>t ad) ->Ynv s hp tab 20 24(joined_parts a b)(fun _ ad=>Yhar r t ad).
Proof.
intros[(k&n&o&h&L&H&R&J&K&N0&O&B&S)|
((k&n&o&h&pos&nx&S& ((L&H) &U) &D&E&J&K&N0&O&B) &T)]
[(q&m&w&i&L' &H' &R' &J' &Q&M&W&B' &S')|
((q&m&w&i&pos' &nx' &S' & ((L' &H') &U') &D' &E' &J' &Q&M&W&B') &T')];destruct(Yhau s hp tab _ _ _ _ _ _ _ _ _ _ _ _ L H B L' H' B')as(Ek&En&Eo&Ec);subst q m w.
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
pose proof(Yetq _ _ _ _ _ A A')as Eq;subst ns'.
pose proof(Yetq _ _ _ _ _ C C')as Eq;subst next'.
exists ns,next;split;[exact A|split;[exact C|]].
intros j v Valid Link Value u Agree;split.
*apply(Values j v Valid Link Value u);intros b0 len x P;apply Agree;now left.
*apply(Values' j v Valid Link Value u);intros b0 len x P;apply Agree;now right.
Qed.
Lemma Yhaw {F}(s:state 64 F)hp tab a b r t z y:YcM s hp tab a r z ->YcM s hp tab b t y ->YcM s hp tab(joined_parts a b)(Yhar r t)(Yhan z y).
Proof.
intros(H&N0&L&B&I&C)(_&_&_&B' &I' &C').
refine(conj H(conj N0(conj L(conj _(conj(Yhav s hp tab a b r t I I')
(Yhas s hp a b r t z y C C')))))).
intros p n[A|A];[exact(B p n A)|exact(B' p n A)].
Qed.
End Qc8C.
Module Qc8D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc8B Qc8C Qdh QBn QjH Qae Qep Qaq QkS Qez QtL Qd8.
Open Scope N_scope.
 
Lemma Yhax {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X(extra:word 64->N->Prop):YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ ps rs zs=>forall p l,extra p l ->Ycx ps rs zs p l) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun h ps rs zs=>YlE X s dir packet h ps rs zs/\
forall p l,extra p l ->Ycx ps rs zs p l).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&D&B&Y&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Warm) & (origin&registry&regions&Inv&Ac&Private) &ix&Ix&Size&Rd&Prot) &IX)
(_&h&b&t&y&_&_&_&H&Dir&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&More) &_).
assert(h=hp)by(unfold Yo in A,H;rewrite A in H;now injection H);subst h.
pose proof(Yhaw s hp dir parts b records t zones y D Dir)as Joint.
pose proof(Yhat parts b records t zones y)as Both.
assert(Ret:forall p l,Ycx parts records zones p l ->Ycx(joined_parts parts b)(Yhar records t)(Yhan zones y)p l).
{ intros p l P;apply Both;now left. }
split;[exact T|exists hp,(joined_parts parts b),(Yhar records t),(Yhan zones y),old,fresh,index].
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
destruct(Cat u i(ex_intro _ ad(ex_intro _ k(conj R Z))));unfold YV;lia.
+exists ix;split;[exact Ix|split;[exact Size|split;[exact Rd|]]].
intros p l S;exact(Ret _ _(Prot p l S)).
+intros p l S;apply Both;right;exact(More p l S).
Qed.
End Qc8D.
Module Qc8E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpp Qxf Q7K QbP Qar Qep QbF QboG Qyz QBn QjH QaR Qaq Qas Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qc8D QOT Qfo QNc QsT Qbp3 QIk QAM.
 
Lemma Yhay {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item len0 segs:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ykc b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 segs ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->YMQ s dir buf ->w2n buf+64<=w2n tx ->
(forall p k,YdF msg item p k ->segs p k) ->
(forall p k,segs p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->
(forall p k,YdF msg item p k ->forall q l,Ydp sources q l ->YV q l p k) ->Yh5k s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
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
+exact(Yej s bs tx msg fence first _ _ Runtime(fun p k H=>or_intror(Incl p k H))).
+apply(Yhax s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
destruct Slab as(T&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat&Protect) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;destruct(Inside p k(Incl p k High))as(Low&Upper).
exact(Yeou _ _ _ _ _ _ _ Protect Low Upper).
Qed.
End Qc8E.
Module QOl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpp Qxf Q7K QbP Qar Qep QbF QboG Qyz QBn QjH QaR Qaq Qas Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qc8D QOT Qfo QNc QsT Qbp3 QIk QAM.
Import Qc8A Qc8E Qboj Qbp6 Qbok Qkm Qx2.
Definition YW2 {F}(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
Yg9 s ws bs pl msg X item/\
Yh5k s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Lemma Yhaz {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item len0 segs ws seed:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ykc b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 segs ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->YMQ s dir buf ->w2n buf+64<=w2n tx ->
(forall p k,YdF msg item p k ->segs p k) ->
(forall p k,segs p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->Yhal b bs pl msg sources ->88<=w2n pl ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yg9 b ws bs pl msg seed item ->(forall p l,seed p l ->X p l) ->memaddrs s=memaddrs b ->be s=be b ->YmQ b s tx(Yh42 pl bs) ->YW2 s s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Src Reg Span Hi Incl Inside Peer Low W W' Data Ext Dom Byte(_&Keep).
split;[exact Low|exists ws,item;split;[exact W'|split]].
- pose proof Data as(_&_&_&_&_&_&_&InX).
refine(YwI s ws bs pl msg(YdF msg item)X item _(fun p l J _=>Ext p l(InX p l J))).
refine(Yh41 b s ws bs pl msg _ item Low Dom Byte _(fun a A E=>Keep a(conj A E))(YwI b ws bs pl msg seed _ item Data(fun p l J _=>J))).
intros p k a J;exact(proj1(proj2(proj2 Src))p k a(Incl p k J)).
- exact(Yhay b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item len0 segs
Src Reg Span Hi Incl Inside(Peer ws item seed W Data)).
Qed.
End QOl.
Module QrD.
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
Import Qdh QbP QzZ Qjs Qep Qm0 QdW Qj7 QwL QQ Qaq Qas Qae Qa3.
Open Scope N_scope.
 
Definition Yte {F}(s:state 64 F)hp tab(v:word 64):=forall ps rs zs,YcM s hp tab ps rs zs ->rs v.
Lemma YK3 {F}(s:state 64 F)hp tab parts records zones:YcM s hp tab parts records zones ->YcM s hp tab parts(Yte s hp tab)zones.
Proof.
intros D;pose proof D as(H&N0&L&B&Index&Lists).
assert(Sub:forall v,Yte s hp tab v ->records v)by(intros v R;exact(R _ _ _ D)).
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
Lemma YG6 {F}(s:state 64 F)hp tab a b t z y p n:YcM s hp tab b t y ->Yen s hp tab a(Yte s hp tab)z p n ->Yen s hp tab b t y p n.
Proof.
intros D[Piece|[(R&E)|(ad&k&R&Slot&E)]].
- exact(YvX s s hp hp tab b a t y D
ltac:(intros;reflexivity)p n(or_introl Piece)).
- right;left;exact(conj(R _ _ _ D)E).
- right;right;exists ad,k;exact(conj(R _ _ _ D)(conj Slot E)).
Qed.
End QrD.
Module QwC.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qj7 QdW Qdh Qas Qaq Qa3 QbP Qb9 Qcj.
Import Qoh Qzn Qf7 QY QZ Qad.
Open Scope N_scope.
 
Definition Yhb0 {F}(s:state 64 F)(records:word 64->Prop)(region:word 64->N->Prop):=forall ad,records ad ->forall k,YKx s region ad(Yv8 k)(Yw9 k).
Lemma Yhb1 {F}(s t:state 64 F)hp tab parts records zones area:Yhb0 s records area ->
(forall b len,Yen s hp tab parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->Yhb0 t records area.
Proof.
intros Lists Same;intros ad A k;destruct(Lists ad A k)as(l&d&n&cap&Slot&Words&Used&Cap&Width&Order&Before&Span&Head&Buf).
assert(Field:Yj t ad(Yv8 k)=Word l).
{ unfold Yj;rewrite(Same ad 40(or_intror(or_introl(conj A eq_refl))));[exact Slot|unfold YB].
assert(O:Yv8 k<=32)by(destruct k;cbn;lia);rewrite Yq by(pose proof(w2n_lt l);lia);lia. }
assert(Header:forall off,off<=16 ->Yj t l off=Yj s l off).
{ intros off O;unfold Yj;apply(Same l 24);[right;right;exists ad,k;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt d);lia);lia]. }
exists l,d,n,cap;split;[exact Field|split;[unfold Yfg;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
Qed.
 
Definition Yhb2 {F}(s:state 64 F)hp directory segments records zones(region:word 64->N->Prop) :=
(forall b len,Yen s hp directory segments records zones b len ->region b len) /\
(forall item,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx item)) ->YaB s hp item ->forall b len,YZ item b len ->region b len) /\Yhb0 s records region.
Lemma Yhb3 {F}(s t:state 64 F)hp top directory segments more records zones region index:YcM s hp directory segments records zones ->Yhb2 s hp directory segments records zones region ->
(forall b len,Yen s hp directory segments records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaB s hp index ->YaB t top index ->Yhb2 t top directory more records zones region.
Proof.
intros Dir(Directory&Index&Lists)Keep Global Same Old New;split.
- intros b len Piece;apply Directory.
exact(YvX s t hp top directory segments more records zones Dir Keep b len Piece).
- split;[|exact(Yhb1 s t hp directory segments records zones region Lists Keep)].
intros item Name Ready b len Piece.
assert(At:Yx item=Yx index).
{ rewrite Same,Global in Name;now injection Name. }
pose proof(Ya8 t top top item index(YaQ t top item Ready)(YaQ t top index New)At)as ->.
exact(Index index Global Old b len Piece).
Qed.
Import Qm0 Qez Qfd Qd8 Qdh Qig Qar Qae Qac QkB QXQ.
Definition Yn6 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:=let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,YcM s hp directory segments records zones/\
YlB s hp bs pl rows n bo arr tx log builder segments records zones/\
YqP s bs pl rows n bo arr tx log builder buf segments records zones/\
Ywb directory records zones floor/\floor<=w2n hp/\
YRK segments records zones bs tx buf cell/\
Yhb2 s hp directory segments records zones region.
Lemma Yhb4 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:Yn6 s bs pl rows n bo arr tx log buf cell directory floor region ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&_).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma YXk {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:Yl t=Yl s ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor region ->Yn6 t bs pl rows n bo arr tx log buf cell directory floor region.
Proof.
intros Same(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segments,records,zones;split.
- exact(Yuc s t hp directory segments records zones Same Dir).
- split.
+change(YlB(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+split.
*exact(YeDo s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
*split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(Yhb2(Yl t)hp directory segments records zones region).
now rewrite Same.
Qed.
End QwC.
Module Q97.
Import QkB.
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
Import Qdh QbP QzZ Qjs Qep Qm0 QdW Qj7 QwL QQ Qaq Qas Qae Qa3 QrD QwC Qac.
Open Scope N_scope.
 
Definition Yhb5 {F}(s:state 64 F)tab area:=exists hp ps rs zs,YcM s hp tab ps rs zs/\Yhb0 s rs area.
Definition Y44 {F}(s t:state 64 F)tab:=forall area,Yhb5 s tab area ->Yhb5 t tab area.
Lemma Yhb6 {F}(s t:state 64 F)tab:Yl t=Yl s ->Y44 s t tab.
Proof.
intros E area(hp&ps&rs&zs&Dir&R).
exists hp,ps,rs,zs;split;[exact(Yuc s t hp tab ps rs zs E Dir)|].
change(Yhb0(Yl t)rs area);now rewrite E.
Qed.
Lemma Yhb7 {F}(s t:state 64 F)hp top tab ps rs zs:YcM s hp tab ps rs zs ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall p n,Yen s hp tab ps rs zs p n ->forall x,YB p n x ->memory t x=memory s x) ->Y44 s t tab.
Proof.
intros Dir M Dom Byte Ptr Grow Name Same area(h&a&r&z&D&Lists).
pose proof(proj1 D)as H;unfold Yo in H;rewrite(proj1 Dir)in H;injection H as<-.
set(required:=Yte s hp tab).
assert(Keep:forall p n,Yen s hp tab ps required zs p n ->forall x,YB p n x ->memory t x=memory s x).
{ intros p n P;exact(Same p n(YG6 s hp tab ps ps rs zs zs p n Dir P)). }
exists top,ps,required,zs;split.
- exact(Yps s t hp top tab ps ps required zs(YK3 s hp tab ps rs zs Dir)M Dom Byte Ptr Grow(or_introl eq_refl)Name Keep).
- refine(Yhb1 s t hp tab ps required zs area _ Keep).
intros ad A k;exact(Lists ad(A _ _ _ D)k).
Qed.
End Q97.
Module Qc8F.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE QG8 Qj7 Qn0 Qep Qez Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QawD QawF Qaw9 QWo QU3 QfJ.
Import Q97 Qac.
Theorem Yhb8 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial union_body s ->Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->Y44 s t directory.
Proof.
intros regular owns M At(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds)
(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&DirGap&IndexGap)Bin Tin Sizes D S Dst Src Run.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhx s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhx s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YZ index b len).
assert(WithIndex:Yc1 s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YV in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L&W&Wide&Live);exact(Yhi _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybn s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybn s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
destruct(YeIF initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy(YA2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Yhb7 s t hp top directory parts records zones Dir(path_mapped _ _ _ _ M At)Dom Byte P(proj1 Span) (eq_trans(proj1(proj2 FinalDir))(eq_sym(proj1(proj2 Dir))))
(fun p n J x C=>ReadCells p n x J C)).
Qed.
Theorem Yhb9 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(YNh off)s ->List.In off[24;8;40;16;48] ->Inv s ->evaluate(YNh off,s)=(None,t) ->Y44 s t dir.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeII off Off)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybn s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybn s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPd s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)Bs Ts DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
pose proof(Y5A s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yj en bs(record_offset br)=Word(Yx target))by(change(Yj(Yl en)bs(record_offset br)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
intros area R.
apply(Yhb6 end_ t dir Exit area).
exact(Yhb8 initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body area(Yhb6 s en dir Entry area R)).
Qed.
End Qc8F.
Module Qc8G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc8B Qc8C Qdh QdW Qj7 Qjs QwL Qaq QQ Qae.
Open Scope N_scope.
 
Lemma YhbA {F}(s:state 64 F)hp tab a b r t z y p n:YcM s hp tab b t y ->Yen s hp tab(joined_parts a b) (Yhar r t) (Yhan z y)p n ->Yen s hp tab b t y p n.
Proof.
intros D[Piece|[([_ R] &E)|(ad&k& [_ R] &Slot&E)]].
- exact(YvX s s hp hp tab b(joined_parts a b)t y D
ltac:(intros;reflexivity)p n(or_introl Piece)).
- right;left;exact(conj R E).
- right;right;exists ad,k;auto.
Qed.
Definition YhbB {F}(s:state 64 F)tab limit:=exists hp parts records zones,YcM s hp tab parts records zones/\
forall p n,Yen s hp tab parts records zones p n ->w2n p+n<=limit.
Lemma YhbC {F}(s:state 64 F)hp tab parts records zones:YcM s hp tab parts records zones ->YhbB s tab(w2n hp).
Proof.
intro Dir;exists hp,parts,records,zones;split;[exact Dir|].
intros p n P;exact(proj2(proj2(Ynk s hp tab parts records zones Dir p n P))).
Qed.
Lemma YhbD {F}(s t:state 64 F)hp top tab limit:mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YB p n x ->memory t x=memory s x) ->YhbB s tab limit ->YhbB t tab limit.
Proof.
intros M H Stop Grow Dom Byte Key Keep(h&a&r&z&D&Low).
assert(h=hp)by(destruct D as(P&_);unfold Yo in H,P;rewrite H in P;now injection P);subst h.
assert(Read:forall p n,Yen s hp tab a r z p n ->forall x,YB p n x ->memory t x=memory s x).
{ intros p n P x X;destruct(Ynk s hp tab a r z D p n P)as(L&N&_).
exact(Keep p n x L N(Low p n P)X). }
exists top,a,r,z;split.
- exact(Yps s t hp top tab a a r z D M Dom Byte Stop Grow(or_introl eq_refl)Key Read).
- intros p n P;exact(Low p n(YvX s t hp top tab a a r z D Read p n P)).
Qed.
End Qc8G.
Module Qc8H.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 Qc3G Qc8G Qc8B Qc8C Qep.
Theorem YhbE {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp packet bytes limit:YhbB s dir limit ->mapped s ->Yo s hp ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->exists parts records zones old fresh index,let members:=old++fresh in
let reg:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
YcM s hp dir parts records zones/\
(forall p n,Yen s hp dir parts records zones p n ->w2n p+n<=limit) /\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\List.Forall2(YaR s tx)tx_rows fresh/\
Yc1 s hp reg members/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) /\YaB s hp index/\
forall(t:state 64 F)top,Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,YhTk s hp bs tx dir parts records zones members index b len ->YB b len a ->memory t a=memory s a) ->Yyy t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(h2&b&t0&y&D2&Low2)M Ptr Before TxEnd(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&DirAway&IndexAway).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(h2=hp)by(destruct D2 as(A2&_);unfold Yo in A2;rewrite Ptr in A2;now injection A2);subst h2.
assert(Joined:exists parts records zones,YcM s hp dir parts records zones/\
(forall p n,Yen s hp dir parts records zones p n ->w2n p+n<=limit) /\
(forall r,List.In r(old++fresh) ->Yud parts records zones r) /\
Yud parts records zones index/\Ywb dir records zones floor/\
YRK parts records zones bs tx buf cell/\
(forall p n,Yen s hp dir parts records zones p n ->YV p n packet bytes)).
{ pose proof(Yhat parts b records t0 zones y)as Both.
assert(Ret:forall p l,Ycx parts records zones p l ->Ycx(joined_parts parts b)(Yhar records t0)(Yhan zones y)p l).
{ intros p l P;apply Both;now left. }
exists(joined_parts parts b),(Yhar records t0),(Yhan zones y).
split;[exact(Yhaw s hp dir parts b records t0 zones y Dir D2)|].
split;[intros p n0 P;exact(Low2 p n0(YhbA s hp dir parts b records t0 zones y p n0 D2 P))|].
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
*exact(YvX s s hp hp dir parts(joined_parts parts b)records zones Dir
ltac:(intros;reflexivity)p n0(or_introl Piece)).
*right;left;exact(conj R E).
*right;right;exists ad,k;auto. }
clear Dir D2 Low2 Sep Safe Floor Regions DirAway parts records zones b t0 y.
destruct Joined as(parts&records&zones&Dir&Ceiling&Sep&Safe&Floor&Regions&DirAway).
set(reg:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
exists parts,records,zones,old,fresh,index;cbn zeta;split;[exact Dir|split;[exact Ceiling|]]. refine((conj B(conj T(conj Group(conj Name(conj Ready _)))))).
intros t top Stop Grow Accounts K Dom Byte Write.
assert(BsRead:forall a,YB bs 80 a ->memory t a=memory s a)by(intros;apply(Write bs 80);[left;auto|assumption]).
assert(TxRead:forall a,YB tx 72 a ->memory t a=memory s a)by(intros;apply(Write tx 72);[right;left;auto|assumption]).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a)by(intros r I b len a Seg W;apply(Write b len);[right;right;left;exists r;auto|exact W]).
assert(Parts:forall b len,Yen s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a)by(intros b len Part a W;apply(Write b len);[right;right;right;left;exact Part|exact W]).
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Wd;apply(Write b len);[right;right;right;right;exact Seg|exact Wd]. }
pose proof(Yps s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact BsRead]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact TxRead]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YkI s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply TxRead;unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(YvX s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
End Qc8H.
Module Qc8I.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR QkS Qj7 QC7 Qc3G QRu Qc3J Qaw9 Qn0 Qbh Qd6 QbF QfJ Qc3K Qc8G Qc8H.
Theorem YhbF {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src limit:let bytes:=w2n stop-w2n packet in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
YhbB s dir limit ->mapped s ->Inv s ->YhTo s bs tx dst src ->exists hp old fresh warm parts records zones ix,let members:=(old++fresh)++warm in let reads:=YhTr s hp owns members dir parts records zones ix in
Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\YcM s hp dir parts records zones/\
(forall p n,Yen s hp dir parts records zones p n ->w2n p+n<=limit) /\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\List.Forall2(YaR s tx)tx_rows fresh/\
List.Forall2(YaR s msg)message_access_rows warm/\Yc1 s hp owns members/\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) /\YaB s hp ix/\
(forall b len,reads b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\
forall(t:state 64 F)top,Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b len a,reads b len ->YB b len a ->memory t a=memory s a) ->
(Inv t/\YhTo t bs tx dst src) /\forall a,YgR pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv LowDir Map[G C] (Ds&Ss).
pose proof G as(hp&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
destruct(Yzp s bs tx msg fence first hp owns G H)as(old&fresh&warm&B&T&Warm&RG&Runtime).
destruct(YhbE s bs pl rows n bo arr tx log buf cell dir floor hp packet bytes limit LowDir Map H ltac:(lia)ltac:(lia)C)as(parts&records&zones&os' &fs' &ix&Dir&Low&CB&CT&CG&Name&Ready&Catalog).
assert(O:os'=old).
{ apply(Yhx s hp hp bs _ _ _ CB B);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fs'=fresh).
{ apply(Yhx s hp hp tx _ _ _ CT T);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os' fs';exists hp,old,fresh,warm,parts,records,zones,ix;cbn zeta.
refine(conj H(conj A(conj Fit(conj Dir(conj Low(conj B(conj T(conj Warm(conj RG(conj Name(conj Ready(conj _ _)))))))))))).
- intros b len[[Owned|(r&I&Seg)]|[Piece|Ix]].
+exact(Bounds b len Owned).
+destruct(proj1(proj1 RG r I))as(Base&Width&Wide&Live);exact(Ycw s hp _ _ _ _ Live Base Wide b len Seg).
+exact(Ynk s hp dir parts records zones Dir b len Piece).
+destruct Ready as(Base&Width&Wide&Live);exact(Yhi _ _ _ _ _ _ Live Base Wide b len Ix).
- intros t top P Al Span Globals Dom Byte Keep.
assert(Out:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Wd;exact(Keep b len a(or_introl(or_introl O))Wd)).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
assert(Next:Inv t).
{ split.
- apply(Runtime t top P Al Span(Globals _ ltac:(cbn;tauto))(Globals(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[B0|[T0|[M0|(r&b&len&I&Seg&Wd)]]].
+exact(Out bs 80 a BO B0).
+exact(Out tx 72 a TO T0).
+apply(Out fence(w2n first-w2n fence)a);[left;right;auto|unfold YB in*;lia].
+exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj I Seg))))Wd).
- apply(Catalog t top P(proj1 Span)(Globals(strlit "bal_accounts")ltac:(cbn;tauto))(Globals(Yag false)ltac:(cbn;tauto))Dom Byte).
intros b len a[(-> & ->)|[(-> & ->)|[(r&I&Seg)|[Piece|Ix]]]]Wd.
+exact(Out bs 80 a BO Wd).
+exact(Out tx 72 a TO Wd).
+exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I))Seg))))Wd).
+exact(Keep b len a(or_intror(or_introl Piece))Wd).
+exact(Keep b len a(or_intror(or_intror Ix))Wd). }
split;[split;[exact Next|split;unfold Yj;[rewrite(Out bs 80 _ BO);[exact Ds|]|rewrite(Out tx 72 _ TO);[exact Ss|]];unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
assert(PO:Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(BB:Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl PO))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl BB)))).
intros a Field;apply(YeHJ s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R Wd;exact(Out b len x(or_introl(or_introl(or_introl R)))Wd).
Qed.
End Qc8I.
Module Qc8J.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarU Qas Qf6 QdB Qma QkH Qa3 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qad Qae QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QawB QawC QaI QBf QWL Qac8 Qaxn.
Section Older.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yx src).
Hypothesis Dst:Ya start(strlit "dst")(Yx dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:Yau src=Yau dst.
Hypothesis Unique:forall q,List.In q rows ->Yx dst<>Yx q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
 
Definition YhbG(s:state 64 F):=YeIA start hp owns dst rows s/\
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yx dst) ->YB b len x ->memory s x=memory start x.
Lemma YhbH s t rv:reached union_body start setter s ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->YhbG(Yl s) ->YhbG(Yl t).
Proof.
intros At Run(Inv&Same);split.
- exact(YeIB initial start hp owns dst rows src M Root Src Dst Peer Width Unique Bounds s t rv At Run Inv).
- destruct Inv as(h&a&H&A& (Low&Hi) &Origin&Strong&Group&Keep).
apply(YVF(Yl s)s h owns _ eq_refl)in Group.
pose proof(proj1(proj1 Group src(or_intror Peer)))as Ready.
pose proof(YeI9 s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Ybko initial start s(Yx src)(Yx dst)_(proj1 M)Root Src Dst At Rows)as(key&value&T&K&V&Fit&Query).
intros b len x B L End Cell.
set(r:=YdD dst a)in*.
change(YaB s h r)in Strong.
pose proof Strong as(Base&_&Str&Cont).
pose proof(Yhi _ _ _ _ _ _ Cont Base Str(Yx r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Limit).
change(w2n b+len<=w2n(Yx r))in End.
transitivity(memory s x);[|exact(Same b len x B L End Cell)].
refine(Yd8f s t h r key value rv b len Strong(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))H Hi T K V B L ltac:(lia)_ Run x Cell).
intros c n Seg;left;exact(N.le_trans _ _ _ End(YRp s h r Strong c n Seg)).
Qed.
Theorem YhbI t rv:Yo start hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaB start hp dst ->Yc1 start hp owns(dst::rows) ->evaluate(union_body,start)=(Some(panSem.Return rv),t) ->forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yx dst) ->YB b len x ->memory t x=memory start x.
Proof.
intros H A Hi Strong G Run.
assert(Seed:YhbG(Yl start)).
{ split;[|intros;reflexivity].
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(YVF start(Yl start)hp owns _ eq_refl G). }
exact(proj2(YbkP start YhbG(YP _ _(proj1 M)_ _ Root)YhbH t rv Run Seed)).
Qed.
End Older.
End Qc8J.
Module Qc8K.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarU Qas Qf6 QdB Qma QkH Qa3 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qad Qae QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawB QawC QaI QBf Qvv QKR.
Import Classical.
Import panProps.
Import Qc8J.
Theorem YhbJ {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:mapped initial ->reached QG.entry_call initial union_body en ->Yl en=Yl s ->Yl t=Yl fin ->Ya en(strlit "src")(Yx src) ->Ya en(strlit "dst")(Yx dst) ->List.In src(old++o1++o2) ->Yau src=Yau dst ->YaB s hp dst ->YhE s hp owns bs ts arr old(o1++dst::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yx dst) ->YB b len x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst)by(change(YaB(Yl en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:Yc1 en hp owns(dst::rows)).
{ apply(YVF s en hp owns _ Fen);exact(YeZ9 s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->Yx dst<>Yx q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
intros b len x B L End Cell.
change(memory(Yl t)x=memory(Yl s)x);rewrite Ft,<-Fen.
exact(YhbI initial en hp owns dst rows src M Root Src Dst Peer Width Unique Bounds
fin rv Hen Ah Hi ReadyDst GrpE Eu b len x B L End Cell).
Qed.
End Qc8K.
Module Qc8L.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR QkS Qj7 QC7 Qc3G QRu Qc3J Qaw9 Qn0 Qbh Qd6 QbF QfJ Qc8G Qc8H Qag Qc3K QWL QG8 Q2N QDK.
Local Abbreviation body:=(Yi guestFn_htab_union_into).
Import Qc8I Qc8K Qvv Qb8s.
Definition YhbK {F}(s:state 64 F)tx msg(owns:word 64->N->Prop)limit:=
(forall b len,owns b len ->w2n b+len<=limit) /\
(forall hp fresh warm,List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r(fresh++warm) ->Ybd s hp r) ->forall r,List.In r(fresh++warm) ->forall b len,YZ r b len ->w2n b+len<=limit) /\
(forall hp ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->w2n b+len<=limit).
Theorem YhbL {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit
hp regions old o1 dst o2 src rv:let bytes:=w2n stop-w2n packet in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped initial ->reached QG.entry_call initial body s ->Ya s(strlit "src")(Yx src) ->Ya s(strlit "dst")(Yx dst) ->List.In src(old++o1++o2) ->Yau src=Yau dst ->YaB s hp dst ->YhE s hp regions bs tx arr old(o1++dst::o2) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->limit<=w2n(Yx dst) ->YhbK s tx msg owns limit ->YhbB s dir limit ->Inv s ->YhTo s bs tx bw ow ->
(Inv t/\YhTo t bs tx bw ow) /\forall a,YgR pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv M At S D Peer Width Ready Top Run Age(Own&Side&Index)OldDir Live Cells.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YhbF s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit OldDir Ms Live Cells)as(h&os&fs&ws&parts&records&zones&ix&H&A&Fit&Dir&Low&B&T&W&Group&Name&Ix&Bounds&Restore).
pose proof Top as(Ptr&_&_&_&_&Bind&_&_&G&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(os=old).
{ apply(Yhx s hp hp bs _ _ _ B Bind);intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl I)))). }
subst os.
assert(R:forall r,List.In r(fs++ws) ->Ybd s hp r).
{ intros r I;refine(proj1(proj1 Group r _));rewrite<-List.app_assoc;apply in_or_app;right;exact I. }
pose proof(YhbJ initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as Older.
destruct(Yf4T initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as(top&a&Grow& (P&Al&Max&_) &_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Restore t top P Al(conj Grow Max)_ Dom Byte _).
- intros k InK;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct InK as[<-|[<-|[<-|[<-|[]]]]].
+exact(YeI4 s t rv C Run _(or_introl eq_refl)).
+exact(YeI4 s t rv C Run _(or_intror(or_introl eq_refl))).
+exact(Yar _ _(proj1 union_preserves_directory_name)(body,s)C(proj2 union_preserves_directory_name)_ _ Run).
+exact(Yar _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run).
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
End Qc8L.
Module Qc8M.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qbp3 Q1x Qc8L Qa3 Qaq Qas QbP Qae QbA.
Open Scope N_scope.
Lemma YhbM {F}(s t:state 64 F)hp top ix:Yo s hp ->Yo t top ->w2n hp<=w2n top ->YaB s hp ix ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall b len a,YZ ix b len ->YB b len a ->memory t a=memory s a) ->YLI s t.
Proof.
intros H P Grow Ready Name Dom Byte Key Keep.
refine(Yh3w s t hp top ix H Ready Name P _(eq_trans Key Name)).
destruct Ready as(Base&Width&Wide&Live).
exact(conj Base(conj Width(conj Wide(YfL s t hp top _ _ _(table_lanes ix)_ Live Grow Width eq_refl Dom Byte Keep)))).
Qed.
Lemma YhbN {F}(s t:state 64 F)tx msg owns limit hp top ix:Yo s hp ->Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->YhbK s tx msg owns limit ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YB p n x ->memory t x=memory s x) ->YLI s t.
Proof.
intros H P Grow Name Ready(_&_&Index)Dom Byte Key Keep.
refine(YhbM s t hp top ix H P Grow Ready Name Dom Byte Key _).
intros b n x B;pose proof Ready as(Base&_&Wide&Live).
destruct(Yhi _ _ _ _ _ _ Live Base Wide b n B)as(L&Size&_).
exact(Keep b n x L Size(Index hp ix Name Ready b n B)).
Qed.
End Qc8M.
Module Qc8N.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE QG8 Qj7 Qn0 Qep Qez Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QawD QawF Qaw9 QWo QU3 QfJ.
Import Q97 Qac Qc8M Q1x Qag.
Theorem YhbO {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial union_body s ->Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->YLI s t.
Proof.
intros regular owns M At(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds)
(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&DirGap&IndexGap)Bin Tin Sizes D S Dst Src Run.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhx s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhx s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YZ index b len).
assert(WithIndex:Yc1 s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YV in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L&W&Wide&Live);exact(Yhi _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybn s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybn s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
destruct(YeIF initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy(YA2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhbM s t hp top index H P(proj1 Span)IndexReady IndexName Dom Byte(Yar _ _(proj1 union_preserves_builder_index)(union_body,s)(YP _ _(proj1 M)_ _ At)
(proj2 union_preserves_builder_index)_ _ Run)_).
intros b n0 a Seg Cell;exact(Keep b n0 a(or_introl(or_intror Seg))Cell).
Qed.
Theorem YhbP {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(YNh off)s ->List.In off[24;8;40;16;48] ->Inv s ->evaluate(YNh off,s)=(None,t) ->YLI s t.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeII off Off)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybn s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybn s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPd s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)Bs Ts DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
pose proof(Y5A s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yj en bs(record_offset br)=Word(Yx target))by(change(Yj(Yl en)bs(record_offset br)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
refine(YCa s en t(YFq s en Entry)
(YCa en end_ t _(YFq end_ t Exit))).
exact(YhbO initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body).
Qed.
End Qc8N.
Module QfO.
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
Import Qdh QbP QzZ Qjs Qep Qm0 QdW Qj7 QiG QQ Qaq Qas Qae Qa3.
Open Scope N_scope.
 
Lemma YhbQ {F}(s:state 64 F)hp tab parts records more others:Ynv s hp tab 20 24 parts(fun _ v=>records v) ->Ynv s hp tab 20 24 more(fun _ v=>others v) ->Ynv s hp tab 20 24 parts(fun _ v=>records v/\ others v).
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
Lemma YhbR {F}(s:state 64 F)hp tab parts records zones more others zs:YcM s hp tab parts records zones ->YcM s hp tab more others zs ->YcM s hp tab parts(fun v=>records v/\others v)zones.
Proof.
intros(H&N&L&B&Index&Lists)(_&_&_&_&Alt&_).
refine(conj H(conj N(conj L(conj B(conj(YhbQ s hp tab parts records more others Index Alt)_))))).
destruct Lists as[A C D E G I];constructor.
- intros v[R _];exact(A v R).
- intros v[R _];exact(C v R).
- intros v k b len[R _];exact(D v k b len R).
- intros v q k b len[R _][Q _];exact(E v q k b len R Q).
- intros v q k j[R _][Q _];exact(G v q k j R Q).
- intros v k b len[R _];exact(I v k b len R).
Qed.
Lemma YhbS parts records(others:word 64->Prop)zones b len:Ycx parts records zones b len ->Ycx parts(fun v=>records v/\others v)zones b len.
Proof.
intros(C&A&B);split;[exact C|split].
- intros ad[P _];exact(A ad P).
- intros ad k q n[P _];exact(B ad k q n P).
Qed.
Definition YyO {F}(s:state 64 F)dir ceiling:=exists hp parts records zones,YcM s hp dir parts records zones/\
Y46 s hp dir parts records zones ceiling.
Theorem YhbT {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes lo ceiling:Ymf s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YyO s dir lo ->lo<=ceiling ->YT1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>Ycx parts records zones packet bytes/\
Y46 s hp dir parts records zones ceiling).
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX)
(top&more&others&zs&Alt&Pieces&Idx)Le.
assert(E:top=hp)by(pose proof(proj1 Alt)as A;unfold Yo in A,H;rewrite H in A;now injection A).
subst top.
pose proof(YhbS parts records others zones)as Shrink.
exists hp,parts,(fun v=>records v/\others v),zones,old,fresh,index.
split;[exact H|split;[exact(YhbR s hp dir parts records zones more others zs Dir Alt)|]].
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
apply(YvX s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]].
**now left.
**right;left;auto.
**right;right;exists ad,k;auto.
++intros r A R b len P;exact(N.le_trans _ _ _(Idx r A R b len P)Le).
Qed.
 
Definition YqI {F}(s:state 64 F)dir ceiling parts records zones index:=exists hp,YcM s hp dir parts records zones/\
Y46 s hp dir parts records zones ceiling/\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) /\
YaB s hp index.
Lemma YhbU {F}(s:state 64 F)dir ceiling parts records zones index:YqI s dir ceiling parts records zones index ->YyO s dir ceiling.
Proof.
intros(hp&D&B&_);exists hp,parts,records,zones;auto.
Qed.
Lemma YMH {F}(s t:state 64 F)dir ceiling parts records zones index hp top:YqI s dir ceiling parts records zones index ->mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall b len,Yen s hp dir parts records zones b len \/YZ index b len ->forall a,YB b len a ->memory t a=memory s a) ->YqI t dir ceiling parts records zones index.
Proof.
intros(h&Dir&Reads&Name&Ready)M H Pt Grow Dom Byte Ac Id Keep.
pose proof(proj1 Dir)as A;unfold Yo in A,H;rewrite H in A;injection A as<-.
assert(New:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len(or_intror Seg)a Inside). }
exists top;split.
- refine(Yps s t hp top dir parts parts records zones Dir M Dom Byte Pt Grow(or_introl eq_refl)Ac _).
intros b len P;exact(Keep b len(or_introl P)).
- split;[|rewrite Id;auto].
refine(YeFZ s t hp top dir parts parts records zones ceiling index Dir Reads _ Name Id Ready New).
intros b len P;exact(Keep b len(or_introl P)).
Qed.
End QfO.
Module Qls.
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
Import Qdh QbP QzZ Qjs Qep Qm0 QdW Qj7 QiG QQ Qaq Qas Qae Qa3 QfO QtD Qez Qca QjR QdQ Qc2 QJ Qaf QG Qab Qai Qaa Qag Qib Qb1 Qar QZ Qac QN QT Qad QwC Qoh Qzn.
Open Scope N_scope.
Definition YdK {F}(s:state 64 F)dir area:=exists hp ps rs zs,YcM s hp dir ps rs zs/\Yhb2 s hp dir ps rs zs area.
Definition Yih {F}(s:state 64 F)(plan:word 64->word 64->N->Prop):=forall hp dir,Yo s hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->YdK s dir(plan hp).
Definition YPL(hp b:word 64)len:=w2n b+len<=w2n hp.
Lemma YhbV {F}(s:state 64 F)bo arr pl rows n bs cell:YbR s bo arr pl rows n bs cell ->Yih s YPL.
Proof.
intros(_&_&_&h&tab&ps&rs&zs&buf&lo&D&_)hp dir H Name.
destruct D as(P&N&Rest);unfold Yo in H,P;rewrite H in P;injection P as<-.
rewrite Name in N;injection N as<-.
exists hp,ps,rs,zs;split;[exact(conj H(conj Name Rest))|].
destruct(YeFY s hp dir ps rs zs(w2n hp)(conj H(conj Name Rest))(N.le_refl _))as(B&I).
refine(conj B(conj I _)).
destruct Rest as(_&_&_& [Lists _ _ _ _ Limit]).
intros ad A k;exact(YD6 s(zs ad k) (YPL hp)ad _ _(fun p n Z=>Limit ad k p n A Z) (Lists ad A k)).
Qed.
Local Opaque evaluate Yh guestAst.
Lemma history_scan_region {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor area:withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->YdK s dir area ->Yn6 s bs pl rows n bo arr tx log buf cell dir floor area.
Proof.
intros(hp&parts&records&zones&Dir& (old&fresh&B&T&Group&Sep) &Ix&Floor&Bound&Regions)
(top&more&others&zs&Alt&Pieces&Idx&Lists).
assert(E:top=hp)by(pose proof(proj1 Alt)as A;unfold Yo in A;rewrite(proj1 Dir)in A;now injection A).
subst top.
pose proof(YhbS parts records others zones)as Shrink.
exists hp,parts,(fun v=>records v/\others v),zones.
split;[exact(YhbR s hp dir parts records zones more others zs Dir Alt)|].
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
apply(YvX s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]].
++now left.
++right;left;auto.
++right;right;exists ad,k;auto.
Qed.
Theorem YhbW {F}(start s t:state 64 F)lower bs pl rows n bo arr tx log buf cell dir floor plan:Yih s plan ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->evaluate(Qc2.fresh_tx_call,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->Ya1 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor ->Yn6 t bs pl rows n bo arr tx log buf cell dir floor(plan tx).
Proof.
intros SeedArea M B At U P Time Run(_&_&Ix&hp&tab&parts&records&zones&buf0&lo&Dir&_)
(top&old&fresh&Pt&_&_&_&Room&_&T&_)Scan.
destruct(YtW start s t lower M B At U P Time Run)as(base&H&Ts&_&Dom&Byte&Keep).
rewrite T in Ts;injection Ts as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Keys:forall key,List.In key YhC ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key In;pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C&K).
exact(Yar _ _ C(Qc2.fresh_tx_call,s)(proj1 Ms)K _ _ Run). }
pose proof(Keys(strlit "bal_accounts")ltac:(unfold YhC;cbn;tauto))as Ac.
pose proof(Keys(Yag false)ltac:(unfold YhC;cbn;tauto))as Id.
apply(history_scan_region t bs pl rows n bo arr tx log buf cell dir floor _ Scan).
destruct Scan as(_&_&_&_& (_&Name&_) &_).
rewrite Ac,(proj1(proj2 Dir))in Name;injection Name as<-.
destruct Ix as(h&_&_&_&r&Ptr&_&_&_&_&_&_&_&_&_&Index&_&_&Ready&_).
pose proof(proj1 Dir)as A;unfold Yo in A,Ptr;rewrite H in A,Ptr;injection A as<-;injection Ptr as<-.
destruct(SeedArea tx tab H(proj1(proj2 Dir)))as(h0&ps&rs&zs&Alt&Within).
pose proof(proj1 Alt)as A0;unfold Yo in A0;rewrite H in A0;injection A0 as<-.
assert(Seed:YqI s tab(w2n tx)ps rs zs r).
{ exists tx;exact(conj Alt(conj(YeFY _ _ _ _ _ _ _ Alt(N.le_refl _))(conj Index Ready))). }
assert(Frame:forall b len,Yen s tx tab ps rs zs b len \/YZ r b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len[Piece|Seg]a Cell;unfold YB in Cell.
- destruct(Ynk _ _ _ _ _ _ Alt b len Piece)as(L&_&End);apply Keep;lia.
- destruct Ready as(L&_&Wide&Content).
destruct(Yhi _ _ _ _ _ _ Content L Wide b len Seg)as(Lb&_&End);apply Keep;lia. }
destruct(YMH s t tab _ ps rs zs r tx top Seed Ms H Pt ltac:(lia)Dom Byte Ac Id Frame)as(final&Done&_&_&New).
exists final,ps,rs,zs;split;[exact Done|].
exact(Yhb3 s t tx final tab ps ps rs zs _ r Alt Within(fun b len J=>Frame b len(or_introl J))Index Id Ready New).
Qed.
End Qls.
Module Qc8O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc8B Qc8C Qdh QdW Qj7 Qjs QwL Qaq QQ Qae.
Open Scope N_scope.
 
Import Qc8G Q97 Qac.
Definition YhbX {F}(origin s:state 64 F)tab limit:=YhbB s tab limit/\Y44 origin s tab.
Lemma YhbY {F}(s t:state 64 F)hp tab parts records zones:Yl t=Yl s ->YcM t hp tab parts records zones ->YhbX s t tab(w2n hp).
Proof.
intros Same Dir;exact(conj(YhbC _ _ _ _ _ _ Dir)(Yhb6 s t tab Same)).
Qed.
Lemma YhbZ {F}(origin s t:state 64 F)hp top tab limit:mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YB p n x ->memory t x=memory s x) ->YhbX origin s tab limit ->YhbX origin t tab limit.
Proof.
intros M H Stop Grow Dom Byte Key Keep(Old&Carry).
split;[exact(YhbD s t hp top tab limit M H Stop Grow Dom Byte Key Keep Old)|].
destruct Old as(h&a&r&z&D&Low).
assert(h=hp)by(destruct D as(P&_);unfold Yo in H,P;rewrite H in P;now injection P);subst h.
assert(Read:forall p n,Yen s hp tab a r z p n ->forall x,YB p n x ->memory t x=memory s x).
{ intros p n P x X;destruct(Ynk s hp tab a r z D p n P)as(L&N&_).
exact(Keep p n x L N(Low p n P)X). }
intros area R;exact(Yhb7 s t hp top tab a r z D M Dom Byte Stop Grow Key Read area(Carry area R)).
Qed.
End Qc8O.
Module Qc8P.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR QkS Qj7 QC7 Qc3G QRu Qc3J Qaw9 Qn0 Qbh Qd6 QbF QfJ Qc8G Qc8H Qag Qc3K QWL QG8 Q2N QDK.
Local Abbreviation body:=(Yi guestFn_htab_union_into).
Import Qc8I Qc8K Qvv Qb8s Qc8L Ql7 Qcj Qb9.
Lemma Yhba {F}(s:state 64 F)tx msg(owns:word 64->N->Prop)limit hp fs ws ix:
(forall b len,owns b len ->w2n b+len<=limit) ->List.Forall2(YaR s tx)tx_rows fs ->List.Forall2(YaR s msg)message_access_rows ws ->
(forall r,List.In r(fs++ws) ->Ybd s hp r) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->Ybd s hp ix ->
(forall r,List.In r(ix::fs++ws) ->forall b len,YZ r b len ->w2n b+len<=limit) ->YhbK s tx msg owns limit.
Proof.
intros O T W R Name Ready Low;split;[exact O|split].
- intros top f w T' W' R'.
assert(f=fs).
{ apply(Yhx s top hp tx _ _ _ T' T);intros q I;
[apply R'|apply R];apply in_or_app;now left. }
assert(w=ws).
{ apply(Yhx s top hp msg _ _ _ W' W);intros q I;
[apply R'|apply R];apply in_or_app;now right. }
subst f w;intros r I;exact(Low r(or_intror I)).
- intros top q N Q;rewrite Name in N;injection N as Eq.
pose proof(Ya8 s hp top ix q Ready(YaQ s top q Q)Eq)as E.
subst q;exact(Low ix(or_introl eq_refl)).
Qed.
Lemma Yhbb {F}(s:state 64 F)bs tx msg fence first owns hp ix:Y7 s bs tx msg fence first owns ->Yo s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->YhbK s tx msg owns(w2n hp).
Proof.
intros(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&_&T&W&G&_&Bounds)Ptr Name Ready.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(R:forall r,List.In r(fs++ws) ->Ybd s hp r).
{ intros r I;refine(proj1(proj1 G r _));rewrite<-List.app_assoc;apply in_or_app;right;exact I. }
pose proof(YaQ s hp ix Ready)as Ix.
apply(Yhba s tx msg owns _ hp fs ws ix(fun b len O=>proj2(proj2(Bounds b len O)))T W R Name Ix).
intros r I b len Seg.
assert(Y:Ybd s hp r)by(destruct I as[<-|I];[exact Ix|exact(R r I)]).
destruct Y as(Base&_&Wide&Live);exact(proj2(proj2(Ycw s hp _ _ _ _ Live Base Wide b len Seg))).
Qed.
Lemma Yhbc {F}(s t:state 64 F)bs tx msg fence first owns limit hp ix:Y7 s bs tx msg fence first owns ->Yo s hp ->owns tx 72 ->owns fence(w2n first-w2n fence) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->YhbK s tx msg owns limit ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YB p n x ->memory t x=memory s x) ->YhbK t tx msg owns limit.
Proof.
intros(h&os&fs&ws&H&_&_&_&TF&FM&MF&End&_&_&_&T&W&G&_&Bounds)Ptr TX FN Name Ready(O&S&Idx)Dom Byte Key Keep.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(R:forall r,List.In r(fs++ws) ->Ybd s hp r).
{ intros r I;refine(proj1(proj1 G r _));rewrite<-List.app_assoc;apply in_or_app;right;exact I. }
assert(Low:forall r,List.In r(ix::fs++ws) ->forall b len,YZ r b len ->w2n b+len<=limit).
{ intros r[<-|I];[exact(Idx hp ix Name Ready)|exact(S hp fs ws T W R r I)]. }
assert(Post:forall r,List.In r(ix::fs++ws) ->Ybd t hp r).
{ intros r I;assert(Y:Ybd s hp r)by(destruct I as[<-|I];[exact(YaQ s hp ix Ready)|exact(R r I)]).
destruct Y as(Base&Width&Wide&Live);refine(conj Base(conj Width(conj Wide _))).
apply(YlA s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b len x Seg Cell;destruct(Ycw s hp _ _ _ _ Live Base Wide b len Seg)as(B&L&_).
exact(Keep b len x B L(Low r I b len Seg)Cell). }
pose proof(w2n_lt hp);destruct(Bounds tx 72 TX)as(B&_).
refine(Yhba t tx msg owns limit hp fs ws ix O _ _(fun r I=>Post r(or_intror I))
(eq_trans Key Name)(Post ix(or_introl eq_refl))Low).
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[exact YCz| |exact T].
split;[exact Dom|intros x Cell;exact(Keep tx 72 x B ltac:(lia)(O tx 72 TX)Cell)].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(lia));[| |exact W].
+intros r[<-|[<-|[]]];cbn;lia.
+split;[exact Dom|intros x Cell].
pose proof(O _ _ FN);exact(Keep msg 176 x ltac:(lia)ltac:(lia)ltac:(lia)Cell).
Qed.
End Qc8P.
Module Qc8Q.
Import Q1x Qc8M Qbp3 Qc8O Q97.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR QkS Qj7 QC7 Qc3G QRu Qc3J Qaw9 Qn0 Qbh Qd6 QbF QfJ Qc8G Qc8H Qag Qc3K QWL QG8 Q2N QDK.
Local Abbreviation body:=(Yi guestFn_htab_union_into).
Import Qc8I Qc8K Qvv Qb8s Qc8L Qc8P Qb8y Qb8x QmF.
Definition Yhbd {F}(origin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(s:state 64 F):=let bytes:=w2n stop-w2n packet in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes s/\
YhTo s bs tx bw ow/\(YhbK s tx msg owns limit/\YLI origin s) /\YhbX origin s dir limit/\
(forall hp,Yo s hp ->limit<=w2n hp) /\
Yhc s bw(n2w 20*n2w 8)%w(fun v=>limit<=w2n v) /\
(forall a,YgR pl bo a ->memory s a=memory origin a).
Theorem Yhbe {F}(initial origin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(x s t:state 64 F)hp regions old o1 dst o2 src rv:let More:=Yhbd origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit in
mapped initial ->reached QG.entry_call initial body s ->Yl s=Yl x ->Ya s(strlit "src")(Yx src) ->Ya s(strlit "dst")(Yx dst) ->List.In src(old++o1++o2) ->Yau src=Yau dst ->YaB x hp dst ->YhE x hp regions bs tx arr old(o1++dst::o2) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->limit<=w2n(Yx dst) ->More(Yl x) ->More(Yl t).
Proof.
intros More M At Frame S D Peer Width ReadyX TopX Run Age Before.
rewrite<-Frame in Before.
destruct Before as(Live0&Cells& (Side0&Orig0) &OldDir0&Floor&Values&Early).
pose proof(path_mapped _ _ _ _ M At)as MapS.
pose proof TopX as(Hx&_).
assert(Ptr0:Yo s hp)by(change(Yo(Yl s)hp);rewrite Frame;exact Hx).
pose proof(Y5A(Yl s)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live0)as Live.
pose proof(YhbZ origin(Yl s)s hp hp dir limit MapS Ptr0 Ptr0(N.le_refl _)eq_refl eq_refl eq_refl
ltac:(intros;reflexivity)OldDir0)as OldDir.
pose proof Live0 as(G0&h0&_&_&_&_&_&ix0&H0&_&_&_&_&_&_&Name0&_&_&Ix0&_).
pose proof(Yhbc(Yl s)s bs tx msg fence first _ limit h0 ix0 G0 H0
ltac:(left;left;right;auto)ltac:(left;right;auto)Name0 Ix0 Side0 eq_refl eq_refl eq_refl
ltac:(intros;reflexivity))as Side.
change(Yhc s bw(n2w 20*n2w 8)%w(fun v=>limit<=w2n v))in Values.
pose proof(Yf53 x s hp regions bs tx arr old(o1++dst::o2)(eq_sym Frame)TopX)as Top.
assert(Ready:YaB s hp dst).
{ change(YaB(Yl s)hp dst);rewrite Frame;exact ReadyX. }
destruct(YhbL initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit
hp regions old o1 dst o2 src rv M At S D Peer Width Ready Top Run Age Side(proj1 OldDir)Live Cells)as((LiveT&CellsT) &Same).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Top as(Ptr&_).
pose proof(YhbJ initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as Older.
assert(Low:forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YB p n x ->memory t x=memory s x).
{ intros p n0 a L N U;exact(Older p n0 a L N(N.le_trans _ _ _ U Age)). }
destruct(Yf4T initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as(top&a&Grow& (P&Al&Max&_) &_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 Ms)as C.
split;[exact(Y5A t(Yl t)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveT)|split;[exact CellsT|split]].
- destruct Live as(G&h&parts&records&zones&os&fs&ix&H&_&_&_&_&_&_&Name&_&_&Ix&_).
split.
2:{ refine(YCa origin(Yl s) (Yl t)Orig0(YCa(Yl s)s(Yl t) (YFq _ _ eq_refl)_)).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exact(YhbN s(Yl t)tx msg _ limit hp top ix Ptr P Grow Name Ix Side Dom Byte(Yar _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run)Low). }
exact(Yhbc s(Yl t)bs tx msg fence first _ limit h ix G H
ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix Side Dom Byte(Yar _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run)Low).
- split;[exact(YhbZ origin s(Yl t)hp top dir limit Ms Ptr P Grow Dom Byte(Yar _ _(proj1 union_preserves_directory_name)(body,s)C(proj2 union_preserves_directory_name)_ _ Run)Low OldDir)|].
split;[|split].
+intros q Q;change(Yo t q)in Q;unfold Yo in Q,P;rewrite P in Q;injection Q as<-;exact(N.le_trans _ _ _(Floor hp Ptr)Grow).
+destruct(Y00 s hp regions bs tx arr old(o1++dst::o2)bw Top(proj1 Cells))as(rb&I&Addr&Sz&Rb).
rewrite<-Addr in Values|-*.
apply(Y3L s t hp rb _ _ Rb Values Dom).
intros p len y Seg;exact(Keep p len y(or_intror(ex_intro _ rb(conj(in_or_app _ _ _(or_introl I))Seg)))).
+intros y Y;exact(eq_trans(Same y Y)(Early y Y)).
Qed.
End Qc8Q.
Module Qc8R.
Import Q1x Qc8M Qbp3.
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
Import Qdh QbP QzZ Qjs Qep Qm0 QdW Qj7 QiG QQ Qaq Qas Qae Qa3 QfO QtD Qez Qca QjR QdQ Qc2 QJ Qaf QG Qab Qai Qaa Qag Qib Qb1 Qar QZ Qac QN QT Qad QwC Qoh Qzn.
Open Scope N_scope.
Import Qls QrD Q97 Qc8Q Qc8L Qc8G Qc8O Qc3J QmF QY QaA QbF.
Definition Yhbf {F}(s:state 64 F)bs dir(bound:word 64):=YdK s dir(YPL bound) /\
exists bw,Yj s bs 32=panSem.Word bw/\
Yhc s bw(n2w 20*n2w 8)%w(fun v=>w2n bound<=w2n v).
 
Theorem Yhbg {F}(origin s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow bound ps rs zs:YcM origin bound dir ps rs zs ->Yhbd origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n bound)s ->w2n tx+72<=w2n bound/\Yhbf s bs dir bound.
Proof.
intros D(_& (Slot&_) & ((Below&_&Index) &_) & ((top&parts&records&zones&Alt&Read) &Carry) &_&Term&_).
split;[apply Below;left;left;right;auto|].
split;[|exists bw;auto].
assert(Seed:Yhb5 origin dir(YPL bound)).
{ exists bound,ps,rs,zs;split;[exact D|].
destruct D as(_&_&_&_&_& [Lists _ _ _ _ Limit]).
intros ad A k;exact(YD6 origin(zs ad k) (YPL bound)ad _ _(fun p n Z=>Limit ad k p n A Z) (Lists ad A k)). }
destruct(Carry _ Seed)as(h&more&others&extra&Later&Live).
assert(h=top)by(pose proof(proj1 Alt)as P;pose proof(proj1 Later)as H;unfold Yo in H,P;rewrite H in P;now injection P).
subst h.
exists top,more,(Yte s top dir),extra.
split;[exact(YK3 _ _ _ _ _ _ Later)|].
split;[intros c l J;exact(Read c l(YG6 _ _ _ _ _ _ _ _ _ _ Alt J))|].
split;[exact(Index top)|].
intros ad A;exact(Live ad(A _ _ _ Later)).
Qed.
End Qc8R.
Module Qc8S.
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
Import QY QT QU QXA QGA QvQ QuP QQ Q3x QawP Qvv QbB Qaf QJ Qac Qfw QN Qas QG Qb8x Qb8w.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Local Abbreviation Yqr:=(Yi guestFn_htab_get).
Definition Yhbh {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop):=forall u2 v2 r2 flag key src,reached QG.entry_call initial YYM u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->eval u2 YPa=Some(ValWord(n2w 1)) ->evaluate(YYM,u2)=(r2,v2) ->YYf r2 ->Yf4k owns bs ts arr o b key src(Yl u2) ->More(Yl u2) ->More(Yl v2).
Theorem Yhbi {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop) (lower:N):mapped initial ->Yhbh initial owns bs ts arr o b More ->
(forall x bw,More(Yl x) ->b=ValWord bw ->Yj x bs 32=panSem.Word bw ->Yrw x bw(fun v=>lower<=w2n v)) ->
(forall x en fin h old o1 q o2 qs rv,reached QG.entry_call initial union_body en ->Yl en=Yl x ->Ya en(strlit "src")(Yx qs) ->Ya en(strlit "dst")(Yx q) ->List.In qs(old++o1++o2) ->Yau qs=Yau q ->YaB x h q ->YhE x h owns bs ts arr old(o1++q::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->lower<=w2n(Yx q) ->More(Yl x) ->More(Yl fin)) ->forall u v r flag key src,reached QG.entry_call initial YKS u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YKS,u)=(r,v) ->YYf r ->Yf4k owns bs ts arr o b key src(Yl u) ->More(Yl u) ->More(Yl v).
Proof.
intros M Miss Floor Hit u v r flag key src R Lo Lb Ls Nf E N Arm Given.
pose proof(YP _ _(proj1 M)_ _ R)as C.
pose proof R as R0;unfold YKS in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(Yf4q u pc ls sh C Entry)as(-> &bw' &key' &Lbw&Ek&Lt&Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in*.
destruct(evaluate(Yqr,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ YeIf u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(YHR m S1)as(f&val& ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in*.
destruct(evaluate(YeIf,u1))as[r1 z]eqn:Cont;injection E as<- <-.
assert(Ru1:reached QG.entry_call initial YeIf u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:Yl g0=Yl eg)by exact(Yx2 eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached QG.entry_call initial YYM u2)by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))YYM u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold YeIf in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with YYM in Cont.
destruct(evaluate(YYM,u2))as[r2 z2]eqn:Body;injection Cont as<- <-.
change(More(Yl z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite Y5u by congruence;rewrite Y5u by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite Y5u by discriminate;apply Yf4u. }
assert(G:eval u2 YPa=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold YPa;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{  
assert(Back:Yl u=Yl u2)by(change(Yl u=Yl g0);rewrite Fg;reflexivity).
rewrite Back in Given;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N| |exact Given].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(Yl u=Yl g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold YYM in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YPa Ybm0 Ybm2,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold Ybm2 in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1<? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite Yf4u;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as<- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached QG.entry_call initial Ybm1 u3)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=Yh)by exact(YP _ _(proj1 M)_ _ Ru3).
unfold Ybm1 in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:QJ.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)by(exists vs2;auto).
destruct(Yf4r u3 pc2 ls2 sh2 C3 Entry2)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
rewrite ?fix_clock_evaluate in Body.
set(en2:=set_locals ls2(dec_clock u3))in*.
destruct(evaluate(union_body,en2))as[res2 fin]eqn:Run2.
destruct res2 as[[| | | |rv| |]|];try solve[injection Body as<- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as<- <-;exact(False_ind _ N)|injection Body as<- <-].
change(More(Yl fin)).
assert(Ren:reached QG.entry_call initial union_body en2)by(eapply reached_child;[exact Ru3|exact(called_run _ _ _ u3 _ _ _ Entry2)]).
assert(Fu3:Yl u3=Yl u)by(change(Yl g0=Yl u);rewrite Fg;reflexivity).
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx0:Yl en2=Yl x0)by(rewrite Fx;change(Yl u3=Yl u);exact Fu3).
assert(Ebw:bw'=bw)by(rewrite Lb,Eb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YHN x0 h others v/\~Src v/\v<>ow)in Own.
destruct(Y00 x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Ov:Yrw x0 bw P).
{ pose proof(Yf4h x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:Yrw eg bw P)by(apply(Yf4s x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(YK0 eg g0 _ Run)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YMX eg g0 bw key' val P C Lt Lk Oven Run)as((q&Iq&Aq&Bq&Rq) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(List.in_split q others Iq)as(o1&o2&Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite<-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite Yf4u in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite Y5u by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:Ya en2(strlit "src")(Yx qs))by(unfold Ya;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:Ya en2(strlit "dst")(Yx q))by(unfold Ya;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
assert(Start:More(Yl x0))by(now rewrite Fx).
pose proof(Yf4s x0 eg bw _ ltac:(rewrite Fx;reflexivity) (Floor x0 bw Start Eb Cb))as Age.
pose proof(YMX eg g0 bw key' val _ C Lt Lk Age Run)as Older.
exact(Hit x0 en2 fin h old o1 q o2 qs rv Ren Fx0 HS HD Peer ltac:(now rewrite Bqs,Bq)Rq T Run2 ltac:(now rewrite Aq)Start).
Qed.
End Qc8S.
Module Qc8T.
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
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi QY.
Import lemmas.
Import Qb8t Qb8u Qb8v.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QmF QnH QfU QBM QdO Qo0 Qabi QcQ QaE4 QDs QawS QawP Qfw Qew QcD Qac QuP Qvv Qb8w Qkm.
 
Theorem Yhbj {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b(P:state 64 F->Prop):code start=Yh ->
(forall u v r flag key src,reached root start YKS u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YKS,u)=(r,v) ->YYf r ->Yf4k owns bs ts arr o b key src(Yl u) ->P(Yl u) ->P(Yl v) /\YQk owns bs ts arr o b(Yl v) /\Yb9 owns(Yl u)(Yl v)) ->forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YYf r ->YQk owns bs ts arr o b(Yl s) ->P(Yl s) ->P(Yl t) /\YQk owns bs ts arr o b(Yl t) /\Yb9 owns(Yl s)(Yl t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv More.
rewrite storage_body_iteration in R,E.
pose proof(YP _ _ C0 _ _ R)as C.
unfold YWP in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(YeIm s pc ls sh C Entry)as(-> &aw&idx&Ho&Lt&Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(Yi guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(YeIl,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Same:Yl u0=Yl en)by exact(YCt(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb8v.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yl u=Yl s)by(change(Yl u0=Yl s);rewrite Same;reflexivity).
assert(Ru:reached root start YeIl u)by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',Yl z'=Yl u ->YQk owns bs ts arr o b(Yl z')).
{ intros z' Fz;apply(Yf4j _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
change(P(Yl z) /\YQk owns bs ts arr o b(Yl z) /\Yb9 owns(Yl s)(Yl z)).
destruct(Yf4e u z r' Tail N)as[Fz|(w&r1&z1&G&Nz&Arm1&N1&Fz)];
[refine(conj _(conj(Back z Fz)_));rewrite Fz,Fu;[exact More|unfold Yb9;intros;reflexivity]|].
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf4n x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf4m x0 h owns bs ts arr old others ow Tx Co)as(q&_&Aq&Rq).
destruct(Yf4l x0 h q Rq)as(keys&stride&K&S);rewrite Aq in K,S.
assert(Ien:Y7J en ow Src)by exact(Yf4V x0 en ow Src Dm Mm Iv).
destruct(Yf4g en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)as[->|(key&src& -> &Psrc&Krow)].
- exfalso;apply Nz;cbn[YeIk eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as<-;reflexivity.
- assert(Rg:reached root start YKS u).
{ assert(Hb:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))
(branch_run _ YKS panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(P(Yl z) /\YQk owns bs ts arr o b(Yl z) /\Yb9 owns(Yl s)(Yl z));rewrite Fz,<-Fu.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |exact Qb8v.one_nonzero|exact Arm1|exact N1| |rewrite Fu;exact More].
+cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Yf4n en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf4o en x0 _ _ Dx Mx Krow)].
Qed.
End Qc8T.
Module Qc8U.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaq Qas QY Qae QJ Qaf QQ Qab Qaa Qai Qam QJP QbW Qac Qad QTk QiB QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QN QT Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 QG Qbp QaM Qay Qbm QeC.
Import finite_map.
Import string.
Import mlstring.
Import QIL QaV Qbg Qav Qaj QSM Qlo Qa3 Qiv QyY QbN QoY Qck Qah QcD QNy QsS Qcj Qb9 Qb3 Qaq Qa9 Qbd Qaz QaH Qad QZ QaQ Qas Qb61 QgF QU QJ Qay Qew Qfw QdR.
Import alignment.
Import Qb64 QawB QWL QaI Qbe QNy QsS.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8 QkH QmM QmN QY QaH.
Import Qbm Qiw Qa0 Qol Qaq Qb3 QuP QvQ QXB QXj QaN5 Ql1 Qjm QfS QjY Qak Qde QV0 Qb65 QoX Qbq QBf QKR QaW Qag Qa7 Qc9 Qb64 QbA Qa3 Qas Qbd QaQ QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qvv Qb8s Qb8u Qb8v Qb8w Qb8t QawS QawP Q3x QXA QvQ QuP Qfw QbB QawN QawM QGA.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Local Abbreviation Yqr:=(Yi guestFn_htab_get).
Import Qb8x Qb8y QmF Qo0 Qbz.
Import Qb8z.
Import Qb90 Qc57 Qc58 Qkm Qc8T.
Theorem Yhbk {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret(P:state 64 F->Prop):mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)x ->reached(Yi guestFn_merge_tx_into_block)x YvR y ->YhE y h owns bs ts arr old others ->YSW y h old others Src bs ts bw ow ->P(Yl y) ->let o:=ValWord ow in let b:=ValWord bw in(forall u v r flag key src,reached QG.entry_call initial YKS u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YKS,u)=(r,v) ->YYf r ->Yf4k owns bs ts arr o b key src(Yl u) ->P(Yl u) ->P(Yl v)) ->evaluate(YvR,y)=(Some(panSem.Return ret),z) ->P(Yl z).
Proof.
intros M At Ry Ty(Cb&Co&SrcP&Own&Iv&Lnk)Init o0 b0 Arm Run.
pose proof(YP _ _(proj1 M)_ _ At)as Cx.
destruct storage_declarations as(_&Eo&Eb).
destruct(Yf4c _ x y z(fun o b st=>P st/\YQk owns bs ts arr o b st)ret Cx Ry)as(o&b&Final&_);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite<-Eo;exact Ro))as(ow2& ->).
destruct(load_word y _ b ltac:(rewrite<-Eb;exact Rb))as(bw2& ->).
pose proof Ty as(_&_&_&Gb&Gt&_).
pose proof(Yf4d y _ bs bw2 Gb ltac:(rewrite<-Eb;exact Rb))as Cb2.
pose proof(Yf4d y _ ts ow2 Gt ltac:(rewrite<-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as<-;rewrite Co in Co2;injection Co2 as<-.
split.
+split;[exact Init|]. exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+intros s t r Rs Lo Lb E N(Prior&Inv).
destruct(Yhbj _ x owns bs ts arr(ValWord ow) (ValWord bw)P Cx(fun u v r' flag key src Ru L1 L2 L3 Nf Eval Nr Rg Old=>let Site:=Yn _ _ _ _ _ _ At Ru in
conj(Arm u v r' flag key src Site L1 L2 L3 Nf Eval Nr Rg Old)
(Yf4x initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src Site L1 L2 L3 Nf Eval Nr Rg))s t r Rs Lo Lb E N Inv Prior)as(End&Next&_).
exact(conj End Next).
- exact Final.
Qed.
End Qc8U.
Module Qc8V.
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
Import QY QT Qag QU QvQ QDs QawK Qa7 Qo0 QQ Qc8S QawM Q3x QawN Qvv Qab Qaf QJ Qac Qbh QaI QN Qaq Qas QG Qb8x Qb8v Qb8w Qb8y QaQ Qae QmF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Local Abbreviation Yqr:=(Yi guestFn_htab_get).
Import Permutation.
Local Abbreviation set_body:=(Yi guestFn_htab_set).
Theorem Yhbl {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop) (lower:N):mapped initial ->
(forall u w en fin h bw ow key rv,mapped u ->More(Yl u) ->b=ValWord bw ->o=ValWord ow ->Yo u h ->Yj u bs 32=panSem.Word bw ->Yj u ts 32=panSem.Word ow ->evaluate(YV9,u)=(None,w) ->Yl en=Yl w ->Yh6 w ow key ->Ya en(strlit "t")bw ->Ya en(strlit "key")key ->Ya en(strlit "value")h ->evaluate(set_body,en)=(Some(panSem.Return rv),fin) ->
(forall Pred:word 64->Prop,Yhc u bw(n2w 20*n2w 8)%w Pred ->Pred h ->Yhc fin bw(n2w 20*n2w 8)%w Pred) ->lower<=w2n h/\More(Yl fin)) ->
(forall x en fin h old o1 q o2 qs rv,reached QG.entry_call initial union_body en ->Yl en=Yl x ->Ya en(strlit "src")(Yx qs) ->Ya en(strlit "dst")(Yx q) ->List.In qs(old++o1++o2) ->Yau qs=Yau q ->YaB x h q ->YhE x h owns bs ts arr old(o1++q::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->lower<=w2n(Yx q) ->More(Yl x) ->More(Yl fin)) ->Yhbh initial owns bs ts arr o b More.
Proof.
intros M Publish Hit u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm Given.
pose proof(YP _ _(proj1 M)_ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(Qb8v.one_nonzero X)|reflexivity]).
unfold YYM in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YPa Ybm0 Ybm2,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YV9,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(Yf54 u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(Yf54 w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached QG.entry_call initial(If YPa Ybm0 Ybm2)u2)by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached QG.entry_call initial Ybm0 u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ Ybm0 Ybm2 u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached QG.entry_call initial YV9 u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached QG.entry_call initial YeIX w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached QG.entry_call initial Ybm1 w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yl x0=Yl u2)by(rewrite Fx;reflexivity).
destruct(Yf4n x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf53 x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
 
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YZ q c n ->YB c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(Ycw x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YB in Cw;lia. }
destruct(Y00 x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yx qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybd x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YZ q c n ->YB c n a ->memory w1 a=memory x0 a)by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
 
pose proof(YQ _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yh)by exact(proj1 Mw1).
unfold YeIX in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)by(exists vs;auto).
destruct(Yf52 w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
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
set(P:=fun v=>YHN x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YHN w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:Yhc w1(Yx rb)(n2w 20*n2w 8)%w Q).
{ apply(YVq w1 _ _ P Q);[|apply(Y3L x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Yst x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:Yh6 w1(Yx qt)key)by(apply(YeIU x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YCU w1 rb)by exact(YX7 x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf51 w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
 
set(w2:=set_locals(locals w1)fs)in*.
assert(Cw2:code w2=Yh)by exact(YP _ _(proj1 M)_ _ Runion).
unfold Ybm1 in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:QJ.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)by(exists vs2;auto).
destruct(Yf4r w2 pc2 ls2 sh2 Cw2 Eu)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
rewrite ?fix_clock_evaluate in Body.
set(eu:=set_locals ls2(dec_clock w2))in*.
destruct(evaluate(union_body,eu))as[res2 fu]eqn:Ru.
destruct res2 as[[| | | |rv2| |]|];try solve[injection Body as<- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as<- <-;exact(False_ind _ N)|injection Body as<- <-].
change(More(Yl fu)).
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
assert(Esw':sw=src)by(change(eval w1(RField 2(Var Local(strlit "s")))=Some(ValWord sw))in Esw;cbn[eval]in Esw;rewrite Ls1 in Esw;injection Esw as ->;reflexivity).
subst dw sw.
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
assert(Ren:reached QG.entry_call initial union_body eu)by(eapply reached_child;[exact Runion|exact(called_run _ _ _ w2 _ _ _ Eu)]).
set(old':=pre++YdD rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:YaB fs stop dst).
{ apply(Yst w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
assert(Values:forall Pred:word 64->Prop,Yhc u2 bw(n2w 20*n2w 8)%w Pred ->Pred h ->Yhc fs bw(n2w 20*n2w 8)%w Pred).
{ intros Pred V0 Vh.
assert(Old:Yhc x0 bw(n2w 20*n2w 8)%w Pred).
{ change(Yhc(Yl x0)bw(n2w 20*n2w 8)%w Pred);rewrite Fx2;exact V0. }
assert(Before:Yhc w1(Yx rb)(n2w 20*n2w 8)%w Pred).
{ apply(Y3L x0 w1 h rb _ Pred Rrb);[rewrite Arb;exact Old|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]. }
destruct(Yf51 w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Pred Mw1 eq_refl T1 Lnk1 Before Vh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(_&_&_&_&_&After&_).
rewrite Arb in After;exact After. }
rewrite Aqt in Key1.
destruct(Publish u2 w1 es fs h bw ow key rv M2 Given Eb Eo
ltac:(change(Yo(Yl u2)h);rewrite<-Fx2;exact H0)ltac:(change(Yj(Yl u2)bs 32=panSem.Word bw);rewrite<-Fx2;exact Cb)ltac:(change(Yj(Yl u2)ts 32=panSem.Word ow);rewrite<-Fx2;exact Co)Ba eq_refl Key1 Lt Lk Lv Rs Values)as(Age&Next).
exact(Hit fs eu fu stop old' []dst others qs rv2 Ren eq_refl
ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru
ltac:(now rewrite Adst)Next).
Qed.
End Qc8V.
Module Qc8W.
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
Import QY QT QU QoX QDs QuP QQ Qc8S QawM Qc8U Qc8V Qvv QJ Qac QN Qas QG Qb90 Qae QmF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Local Abbreviation Yqr:=(Yi guestFn_htab_get).
Local Abbreviation set_body:=(Yi guestFn_htab_set).
Theorem Yhbm {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret(More:state 64 F->Prop) (lower:N):mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)x ->reached(Yi guestFn_merge_tx_into_block)x YvR y ->YhE y h owns bs ts arr old others ->YSW y h old others Src bs ts bw ow ->More(Yl y) ->let o:=ValWord ow in let b:=ValWord bw in(forall x bw,More(Yl x) ->b=ValWord bw ->Yj x bs 32=panSem.Word bw ->Yrw x bw(fun v=>lower<=w2n v)) ->
(forall u w en fin h bw ow key rv,mapped u ->More(Yl u) ->b=ValWord bw ->o=ValWord ow ->Yo u h ->Yj u bs 32=panSem.Word bw ->Yj u ts 32=panSem.Word ow ->evaluate(YV9,u)=(None,w) ->Yl en=Yl w ->Yh6 w ow key ->Ya en(strlit "t")bw ->Ya en(strlit "key")key ->Ya en(strlit "value")h ->evaluate(set_body,en)=(Some(panSem.Return rv),fin) ->
(forall Pred:word 64->Prop,Yhc u bw(n2w 20*n2w 8)%w Pred ->Pred h ->Yhc fin bw(n2w 20*n2w 8)%w Pred) ->lower<=w2n h/\More(Yl fin)) ->
(forall x en fin h old o1 q o2 qs rv,reached QG.entry_call initial union_body en ->Yl en=Yl x ->Ya en(strlit "src")(Yx qs) ->Ya en(strlit "dst")(Yx q) ->List.In qs(old++o1++o2) ->Yau qs=Yau q ->YaB x h q ->YhE x h owns bs ts arr old(o1++q::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->lower<=w2n(Yx q) ->More(Yl x) ->More(Yl fin)) ->evaluate(YvR,y)=(Some(panSem.Return ret),z) ->More(Yl z).
Proof.
intros M At Ry Top Seed Init o b Floor Publish Hit Run.
exact(Yhbk initial x y z h owns bs ts arr old others Src bw ow ret More M At Ry Top Seed Init(Yhbi initial owns bs ts arr o b More lower M(Yhbl initial owns bs ts arr o b More lower M Publish Hit)Floor Hit)Run).
Qed.
End Qc8W.
Module Q8p.
Import Q1x Qc8M Qbp3 Qc8O Q97.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR QkS Qj7 QC7 Qc3G QRu Qc3J Qaw9 Qn0 Qbh Qd6 QbF QfJ Qc8G Qc8H Qag Qc3K QWL QG8 Q2N QDK.
Local Abbreviation body:=(Yi guestFn_htab_union_into).
Import Qc8I Qc8K Qvv Qb8s Qc8L Qc8P Qb8y Qb8x QmF.
Import Qc8Q Qc8W Qb90 Qc54 Qb8w Q21 QuP QDs QawM QoX QcQ.
Local Abbreviation set_body:=(Yi guestFn_htab_set).
Lemma Yhbn {F}(origin s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:Yhbd origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit s ->Yrw s bw(fun v=>limit<=w2n v).
Proof.
intros((_&h&parts&records&zones&os&fs&ix&H&_&B&_&_&Strong&_) & (Slot&_) &_&_&_&Values&_).
destruct(YeHv s bs _ _(Build_record_table 32 20 24 32)B
ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto))as(rb&I& (_&Addr) &Width&_).
change(Yj s bs 32=panSem.Word(Yx rb))in Addr;rewrite Slot in Addr;injection Addr as ->.
change(Yau rb=20)in Width.
apply(Yf4h s h rb);[exact(Strong rb(in_or_app _ _ _(or_introl I))(or_introl I))|].
rewrite Width;exact Values.
Qed.
 
Import Qc8R QkB.
Definition Yhbo {F}(s:state 64 F)bs(arr:word 64):=
(exists bw,Yj s bs 32=panSem.Word bw/\
Yhc s bw(n2w 20*n2w 8)%w(fun v=>w2n arr+128<=w2n v)) /\
exists bound dir,Yhbf s bs dir bound/\
forall hp,Yo s hp ->w2n bound<=w2n hp.
Theorem Yhbp {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret:let bytes:=w2n stop-w2n packet in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
let More:=Yhbd y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in
mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)x ->reached(Yi guestFn_merge_tx_into_block)x YvR y ->YhE y h regions bs tx arr old others ->YSW y h old others Src bs tx bw ow ->Inv y ->Yd7 y bw ->
(forall u w en fin new bw0 ow0 key rv,mapped u ->More(Yl u) ->bw=bw0 ->ow=ow0 ->Yo u new ->Yj u bs 32=panSem.Word bw0 ->Yj u tx 32=panSem.Word ow0 ->evaluate(YV9,u)=(None,w) ->Yl en=Yl w ->Yh6 w ow0 key ->Ya en(strlit "t")bw0 ->Ya en(strlit "key")key ->Ya en(strlit "value")new ->evaluate(set_body,en)=(Some(panSem.Return rv),fin) ->
(forall Pred:word 64->Prop,Yhc u bw0(n2w 20*n2w 8)%w Pred ->Pred new ->Yhc fin bw0(n2w 20*n2w 8)%w Pred) ->w2n h<=w2n new/\More(Yl fin)) ->evaluate(YvR,y)=(Some(panSem.Return ret),z) ->Yhbf z bs dir h/\(forall top,Yo z top ->w2n h<=w2n top) /\Yhbo z bs arr/\Inv z/\Y44 y z dir/\YLI y z/\forall a,YgR pl bo a ->memory z a=memory y a.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Publish Run.
pose proof Top as(Ptr&_).
pose proof Seed as(Cb&Co&_).
assert(Init:More(Yl y)).
{ pose proof(Y5A y(Yl y)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as Ly.
destruct(Y00 y h regions bs tx arr old others bw Top Cb)as(rb&I&Addr&Sz&Rb).
split;[exact Ly|split;[exact(conj Cb Co)|]].
destruct Ly as(G&hp&parts&records&zones&os&fs&ix&H&Dir&_&_&_&_&_&Name&_&_&Ix&_).
assert(hp=h)by(change(Yo y hp)in H;unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
split;[exact(conj(Yhbb _ _ _ _ _ _ _ h ix G H Name Ix)(YFq y(Yl y)eq_refl))|].
split;[exact(YhbY y(Yl y)_ _ _ _ _ eq_refl Dir)|split].
- intros q Q;unfold Yo in Q,H;rewrite H in Q;injection Q as<-;lia.
- split;[|intros;reflexivity].
rewrite<-Addr in Empty|-*;exact(proj1(YhWE y h rb _ _ Rb Empty)). }
assert(End:More(Yl z)).
{ refine(Yhbm initial x y z h regions bs tx arr old others Src bw ow ret More(w2n h)M At Ry Top Seed Init _ _ _ Run).
- intros w v V E _;injection E as<-.
exact(Yhbn y(Yl w)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ V).
- intros u w en fin new b o key rv Mu U B O;injection B as<-;injection O as<-.
exact(Publish u w en fin new bw ow key rv Mu U eq_refl eq_refl).
- intros st en fin hp os o1 dst o2 src rv.
exact(Yhbe initial y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ st en fin hp regions os o1 dst o2 src rv M). }
assert(Front:Yhbf z bs dir h).
{ pose proof Live as(_&hp&parts&records&zones&_&_&_&H&Dir&_).
assert(hp=h)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H).
subst hp;destruct(Yhbg y(Yl z)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow h parts records zones Dir End)as(_& (m&ps&rs&zs&D&Read) &Target).
split;[exists m,ps,rs,zs;exact(conj(Yuc(Yl z)z m dir ps rs zs eq_refl D)Read)|exact Target]. }
destruct End as(Final& (Tab&_) & (_&Trace) & (_&Carry) &Limit&Term&Keep).
split;[exact Front|split;[exact Limit|split]].
{ split;[|exists h,dir;exact(conj Front Limit)].
exists bw;split;[exact Tab|].
pose proof Top as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
destruct Term as(nodes&next&N1&N2&Terms).
exists nodes,next;split;[exact N1|split;[exact N2|]].
intros i v It Leaf Link;exact(N.le_trans _ _ _ Bound(Terms i v It Leaf Link)). }
exact(conj(Y5A(Yl z)z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)(conj(fun area R=>Yhb6(Yl z)z dir eq_refl area(Carry area R)) (conj(YCa y(Yl z)z Trace(YFq _ _ eq_refl))Keep))).
Qed.
End Q8p.
Module Qc8X.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaq Qas QY Qae QJ Qaf QQ Qab Qaa Qai Qam QJP QbW Qac Qad QTk QiB QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QN QT Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 QG Qbp QaM Qay Qbm QeC.
Import finite_map.
Import string.
Import mlstring.
Import QIL QaV Qbg Qav Qaj QSM Qlo Qa3 Qiv QyY QbN QoY Qck Qah QcD QNy QsS Qcj Qb9 Qb3 Qaq Qa9 Qbd Qaz QaH Qad QZ QaQ Qas Qb61 QgF QU QJ Qay Qew Qfw QdR.
Import alignment.
Import Qb64 QawB QWL QaI Qbe QNy QsS.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8 QkH QmM QmN QY QaH.
Import Qbm Qiw Qa0 Qol Qaq Qb3 QuP QvQ QXB QXj QaN5 Ql1 Qjm QfS QjY Qak Qde QV0 Qb65 QoX Qbq QBf QKR QaW Qag Qa7 Qc9 Qb64 QbA Qa3 Qas Qbd QaQ QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qvv Qb8s Qb8u Qb8v Qb8w Qb8t QawS QawP Q3x QXA QvQ QuP Qfw QbB QawN QawM QGA.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Local Abbreviation Yqr:=(Yi guestFn_htab_get).
Import Qb8x Qb8y QmF Qo0 Qbz.
Import Qb8z.
Import Qb90 QcQ.
Theorem Yhbq {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec Src bw ow:mapped initial ->reached QG.entry_call initial(YAs off)s ->List.In bspec(block_rows++[YaF]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->YhE s hp owns bs ts arr old others ->YSW s hp old others Src bs ts bw ow ->Yd7 s bw ->evaluate(YAs off,s)=(None,t) ->exists h old',w2n hp<=w2n h/\YhE t h owns bs ts arr old' others/\YSW t h old' others Src bs ts bw ow/\Yd7 t bw.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb&Co&SrcP&Own&Iv&Lnk)Empty Run.
destruct(Yf56 initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)as(h&pre&dst&post&a&Eold&Sdst&G&T2&Keep&Dom&Byte).
pose proof T as(H&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
assert(NDold:List.NoDup(map Yx old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(Yf58 s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32&_& (S32&_)).
assert(A32:Yx r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:Yx dst<>bw).
{ apply(Yf59 s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto));
[rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(Y00 s hp owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,YZ q c n ->YB c n x ->memory t x=memory s x)by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &_&_)).
assert(Aqt:Yx qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++YdD dst a::post);split;[exact G|split;[exact T2|split]].
2:{ unfold Yd7,Yj in*.
rewrite(KeepOf rb Irbr(Yx rb)88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Rrb as(Base&_&Wide&Live).
pose proof(Yhi _ _ _ _ _ _ Live Base Wide(Yx rb)88(or_introl(conj eq_refl eq_refl)))as(_&_&End).
unfold YB;rewrite Arb in*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite(Yf4v s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(Yf4v s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(YVq t _ _(fun v=>YHN s hp others v/\~Src v/\v<>ow)).
- intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(Yst s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite<-Arb;apply(Y3L s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_&_&_&_&_&_&_&_&Grp2&_).
rewrite<-Aqt;apply(Yf4f s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(YX7 s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite<-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(YX7 s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.
End Qc8X.
Module Qc8Y.
Import Q1x Qc8M Qbp3 Qc8O Q97 Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QDs Q5t Qb3 QdB.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QSn Qc8L Qc8P Qc8G Qac8 Qc8C Qc8B QdW Qj7 Qjs Qk4.
Theorem Yhbr {F}(origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret limit(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaF]) ->Yj s bs(record_offset br)=Word dst ->Yeoc s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(YhbK s tx msg owns limit/\YLI origin s) ->YhbX origin s dir limit ->Yyy t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
(YhbK t tx msg owns limit/\YLI origin t) /\YhbX origin t dir limit/\
forall h h',Yo s h ->Yo t h' ->w2n h<=w2n h'.
Proof.
intros BsO TxO FenceO M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(h&parts&records&zones&os&fs&index&H&Dir&CatalogB&_&_&Strong&Sep&Name&_&_&IR&IA&_)Bin D Operand ArgD Key Val Run((OldBound&Sides&Idx) &PrevIx) ((h0&b0&t0&z0&Dir0&Low0) &Carry)
(_&_&_&_&_&_&_&_& (_&Acc&_) &_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybn s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(YeHv s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya8 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybd s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(Yeod s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(YeIa s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Arg:Ya s(strlit "t")(Yx target))by congruence.
assert(SR:forall r,List.In r(fresh++warm) ->Ybd s hp r).
{ intros r J;refine(proj1(proj1 Gr r _));apply in_or_app;right;right;unfold tail;apply in_or_app;now right. }
split.
- assert(IX:YaB t top index).
{ destruct IR as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros c k x Seg Cell.
destruct(Yhi _ _ _ _ _ _ Live L Wide c k Seg)as(CL&CK&CE).
refine(Yd8f s t hp target key value ret c k Rq M Ptr Max Arg Key Val CL CK CE _ Run x Cell).
intros d l J;destruct(IA d l c k(or_intror(or_intror(ex_intro _ target(conj(in_or_app _ _ _(or_introl I))J))))Seg);[now right|now left]. }
split.
2:{ refine(YCa origin s t PrevIx(Yh3w s t hp top index Ptr IR Name P IX _)).
rewrite(YB9 s t ret M Run)by(cbn;tauto);exact Name. }
refine(Yhba t tx msg owns limit top fresh warm index OldBound _ _ _ _(YaQ t top index IX)_).
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row J;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;reflexivity|| (vm_compute;discriminate).
+apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
+intros r J;refine(proj1(proj1 Group r _));apply in_or_app;right;right;unfold tail;apply in_or_app;now right.
+rewrite(YB9 s t ret M Run)by(cbn;tauto);exact Name.
+intros r[<-|J];[exact(Idx hp index Name IR)|exact(Sides hp fresh warm Tx Warm SR r J)].
- split.
2:{ intros u v U V;unfold Yo in U,V,P;rewrite Ptr in U;rewrite P in V;injection U as<-;injection V as<-;exact(proj1 Span). }
assert(h0=hp)by(destruct Dir0 as(A0&_);unfold Yo in A0;rewrite Ptr in A0;now injection A0);subst h0.
pose proof(Yhaw s hp dir parts b0 records t0 zones z0 Dir Dir0)as Both.
set(ps:=joined_parts parts b0)in*;set(rs:=Yhar records t0)in*;set(zs:=Yhan zones z0)in*.
assert(Read:forall c k,Yen s hp dir ps rs zs c k ->forall x,YB c k x ->memory t x=memory s x).
{ intros c k J x Cell;destruct(Ynk s hp dir ps rs zs Both c k J)as(CL&CK&CE).
refine(Yd8f s t hp target key value ret c k Rq M Ptr Max Arg Key Val CL CK CE _ Run x Cell).
intros d l Seg.
destruct(Yhat parts b0 records t0 zones z0 d l(or_introl(Sep target(in_or_app _ _ _(or_introl I))d l Seg)))as(Cover&Rows&Lists).
destruct Both as(_&_&_&_&_&Cat).
exact(YCc s hp dir ps rs zs d l Cat Cover Rows Lists c k J). }
split.
2:{ intros area StartArea;exact(Yhb7 s t hp top dir ps rs zs Both M Dom Byte P(proj1 Span)
(eq_trans Acc(eq_sym(proj1(proj2 Dir))))Read area(Carry area StartArea)). }
exists top,ps,rs,zs;split.
+exact(Yps s t hp top dir ps ps rs zs Both M Dom Byte P(proj1 Span)
(or_introl eq_refl)(eq_trans Acc(eq_sym(proj1(proj2 Dir))))Read).
+intros c k J;apply Low0;apply(YhbA s hp dir parts b0 records t0 zones z0 c k Dir0).
exact(YvX s t hp top dir ps ps rs zs Both Read c k J).
Qed.
End Qc8Y.
Module Qc8Z.
Import Q1x Qc8M Qbp3 Qc8O Q97 Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QawD QawF Qaw9 QWo QU3 QfJ Qbh QaEo QbQ Qaw8 Qn0 Qag QfS Qfh Qac QawI Qc8L Qc8P Qc8G Qc8Q Qc3J Qbm QawM QawL.
Theorem Yhbs {F}(origin u w en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:let bytes:=w2n stop-w2n packet in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped u ->w2n msg+176<=w2n packet ->Yhbd origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(Yl u) ->evaluate(YV9,u)=(None,w) ->Yl en=Yl w ->mapped en/\Inv en/\YhTo en bs tx bw ow/\(YhbK en tx msg owns limit/\YLI origin en) /\YhbX origin en dir limit/\
(forall top,Yo en top ->limit<=w2n top) /\
(forall a,YgR pl bo a ->memory en a=memory origin a).
Proof.
intros bytes owns Inv Mu Gap(Live&Cells& (Side&Orig) &Old&Floor&_&Early)Alloc Fr.
destruct(Yc5 u w(Some(strlit "binner"))_ _ Alloc)as(body&ls&rt&rv&t& (vs&Args&Lookup&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 Mu)in Lookup.
assert(D:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeIV _ _ _ _ _ _ D Lookup)as(-> &K&C).
set(s:=set_locals ls(dec_clock u))in*.
assert(M:mapped s)by exact Mu.
assert(I:Inv s)by exact(Y5A(Yl u)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live).
destruct(YeIP s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M Gap I K C Run)as(Final&Same).
pose proof(YhTq s t bs tx msg fence first owns bw ow rv M(proj1 I)Cells Run)as Rec.
pose proof(proj1 I)as Groups.
pose proof Groups as(hp&old&fresh&warm&H&A&Hi&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeHy s bs tx msg fence first owns Groups)as(h&r&d&ac&sc&H' &_&_&_& (Base&Width&Wide&Rep) &_).
unfold Yo in H,H';rewrite H in H';injection H' as<-.
destruct(Ycw s hp _ _ _ _ Rep Base Wide(Yx r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
destruct(Y2j s t hp 32 32 4 rv M H ltac:(lia)Hi A ltac:(vm_compute;reflexivity)K C Run)as(_&top&End&Al&Size&New).
pose proof(YbnA s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key InK;pose proof((proj1(forallb_forall _ _))YeIO key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(Yar key _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(E:Yl en=Yl t)by(now rewrite Fr).
assert(Grow:w2n hp<=w2n top)by lia.
assert(Stop:Yo en top)by(change(Yo(Yl en)top);rewrite E;exact End).
assert(De:memaddrs en=memaddrs u)by exact(eq_trans(f_equal(@memaddrs 64 F)E)Dom).
assert(Be:be en=be u)by exact(eq_trans(f_equal(@be 64 F)E)Byte).
assert(Keys:globals en=globals t)by exact(f_equal(@globals 64 F)E).
assert(Low:forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YB p n x ->memory en x=memory u x).
{ intros p l x _ _ L Wd;rewrite(f_equal(fun st=>memory st x)E:memory en x=memory t x).
apply Keep;unfold YB in Wd;pose proof(Floor hp H);lia. }
split;[change(mapped(Yl en));rewrite E;exact(YQ _ _ _ _ Run M)|].
split;[exact(Y5A t en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Final)|].
split;[change(YhTo(Yl en)bs tx bw ow);rewrite E;exact Rec|].
split.
- destruct Live as(G&h0&_&_&_&_&_&ix&P&_&_&_&_&_&_&Name&_&_&Ix&_).
split.
2:{ refine(YCa origin(Yl u)en Orig _).
assert(h0=hp)by(change(Yo s h0)in P;unfold Yo in P,H;rewrite H in P;now injection P);subst h0.
exact(YhbN(Yl u)en tx msg owns limit hp top ix H Stop Grow Name Ix Side De Be
ltac:(rewrite Keys;exact(Names(Yag false)ltac:(cbn;tauto)))Low). }
exact(Yhbc(Yl u)en bs tx msg fence first owns limit h0 ix G P
ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix Side De Be
ltac:(rewrite Keys;exact(Names(Yag false)ltac:(cbn;tauto)))Low).
- split;[exact(YhbZ origin(Yl u)en hp top dir limit Mu H Stop Grow De Be
ltac:(rewrite Keys;exact(Names(strlit "bal_accounts")ltac:(cbn;tauto)))Low Old)|split].
+intros q Q;unfold Yo in Stop,Q;rewrite Stop in Q;injection Q as<-;exact(N.le_trans _ _ _(Floor hp H)Grow).
+intros x X;exact(eq_trans(f_equal(fun st=>memory st x)E)(eq_trans(Same x X)(Early x X))).
Qed.
End Qc8Z.
Module Qc8a.
Import Q1x Qc8M Qbp3 Qc8R Qc8O Q97.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR QkS Qj7 QC7 Qc3G QRu Qc3J Qaw9 Qn0 Qbh Qd6 QbF QfJ Qc8G Qc8H Qag Qc3K QWL QG8 Q2N QDK.
Local Abbreviation body:=(Yi guestFn_htab_union_into).
Import Qc8I Qc8K Qvv Qb8s Qc8L Qc8P Qb8y Qb8x QmF.
Import Qc8Q Qc8W Qb90 Qc54 Qb8w Q21 QuP QDs QawM QoX QcQ.
Local Abbreviation set_body:=(Yi guestFn_htab_set).
Import Q8p Qc8Y Qc8Z Qc3I QSn.
Theorem Yhbt {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret:let bytes:=w2n stop-w2n packet in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
let More:=Yhbd y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in
mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)x ->reached(Yi guestFn_merge_tx_into_block)x YvR y ->YhE y h regions bs tx arr old others ->YSW y h old others Src bs tx bw ow ->Inv y ->Yd7 y bw ->w2n msg+176<=w2n packet ->evaluate(YvR,y)=(Some(panSem.Return ret),z) ->Yhbf z bs dir h/\(forall top,Yo z top ->w2n h<=w2n top) /\Yhbo z bs arr/\Inv z/\Y44 y z dir/\YLI y z/\forall a,YgR pl bo a ->memory z a=memory y a.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Gap Run.
refine(Yhbp initial x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret M At Ry Top Seed Live Empty _ Run).
intros u w en fin new bw0 ow0 key rv Mu Start<- <- Hp B T Alloc Frame Row Tab K V StoreRun Values.
destruct(Yhbs y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)Mu Gap Start Alloc Frame)as(Me&Before&Cells&Side&Old&Limit&Early).
assert(Key:Yh6 en ow key).
{ change(Yh6(Yl en)ow key);rewrite Frame;exact Row. }
destruct(YhTn en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before(proj1 Cells)(proj2 Cells)Key Tab K V StoreRun)as(After&Same).
pose proof(YhTp en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before Cells Key Tab K V StoreRun)as Rec.
destruct(Yhbr y en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Build_record_table 32 20 24 32)bw key new rv(w2n h)owns
ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])Tab K V StoreRun Side Old(proj2 After))as((SideT&TraceT) &OldT&Grow).
destruct Start as(_&_&_&_&Floor&Term&_).
pose proof(Floor new Hp)as Age.
pose proof After as(G&hp&_&_&_&_&_&ix&H&_&_&_&_&_&_&Name&_&_&Ix&_).
split;[exact Age|].
split;[exact(Y5A fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl After)|split;[exact Rec|split]].
- split;[|exact(YCa y fin(Yl fin)TraceT(YFq _ _ eq_refl))].
exact(Yhbc fin(Yl fin)bs tx msg fence first owns(w2n h)hp ix G H
ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix SideT eq_refl eq_refl eq_refl ltac:(intros;reflexivity)).
- split;[exact(YhbZ y fin(Yl fin)hp hp dir(w2n h)
(YQ _ _ _ _ StoreRun Me)H H(N.le_refl _)eq_refl eq_refl eq_refl ltac:(intros;reflexivity)OldT)|].
split;[|split].
+destruct(proj1 Before)as(h0&_&_&_&Ptr&_).
intros q Q;exact(N.le_trans _ _ _(Limit h0 Ptr)(Grow h0 q Ptr Q)).
+exact(Values _ Term Age).
+intros a A;exact(eq_trans(Same a A)(Early a A)).
Qed.
End Qc8a.
Module Qc8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDK Qbd QbP QY QT Qag QU QZ QgT QDs QQ Q5t Qa9 QdB Qb9 Q21 QaI QaR Qaq QC7 Qas Qf6 Qb90 QaQ Qae Qbq QaW QeQ Qcp Qcj.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QSn.
Theorem Yhbu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaF]) ->Yj s bs(record_offset br)=Word dst ->Yeoc s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->record_offset br<>72 ->YcG s bs ->YcG t bs.
Proof.
intros BsO TxO FenceO M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin D Operand ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybn s bs _ _ br Block Bin)as(pre&target&post&Old& ((Ddom&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
assert(NDold:List.NoDup(map Yx old)).
{ rewrite List.map_app in ND;apply List.NoDup_app_remove_r in ND.
rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND). }
rewrite Eq in Gr,ND.
destruct(YeHv s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya8 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybd s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(Yeod s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(YeIa s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
intros Off(h0&item&Entry&Slot&R&Size).
unfold Yo in Entry;rewrite Ptr in Entry;injection Entry as<-.
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ _ Block In)as(xs&r&ys&E&Sq&_).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Ir:List.In r(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;auto).
assert(Id:item=r).
{ apply(Ya8 s hp hp item r(proj1 R)(proj1(proj1 Gr r Ir))).
pose proof(proj2 Sq)as Qs;pose proof(proj2 Slot)as V;cbn[YaF record_offset]in Qs;congruence. }
subst item.
assert(Ne:Yx target<>Yx r).
{ refine(Yf59 s bs _ old Block NDold br YaF _ _ Bin In Off _ Sq).
split;[exact Ddom|congruence]. }
assert(Peers:List.In r(pre++tail)).
{ apply in_app_or in Ir as[I0|[I0|I0]];[apply in_or_app;auto|congruence|apply in_or_app;auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:YaP t hp r).
{ apply(Yeq s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;auto|exact C]. }
assert(J:List.In r(pre++YdD target arrays::tail)).
{ apply in_app_or in Peers;apply in_or_app;cbn[List.In];tauto. }
exists top,r;split;[exact P|split;[|exact(conj(conj(proj1(proj1 Group r J))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yj;rewrite(W bs 80 _ BsO);[exact(proj2 Slot)|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc8b.
Module Qc8c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbd QY QT QU QZ QgT Qb8s QQ Qvv QJ Qac Qb9 QN Qaq Qas QG QaQ Qae Qbq QeQ Qcp Qcj.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import extra.
Import asm.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
 
Theorem Yhbv {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:mapped initial ->reached QG.entry_call initial union_body en ->Yl en=Yl s ->Yl t=Yl fin ->Ya en(strlit "src")(Yx src) ->Ya en(strlit "dst")(Yx dst) ->List.In src(old++o1++o2) ->Yau src=Yau dst ->YaB s hp dst ->YhE s hp owns bs ts arr old(o1++dst::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->YcG s bs ->YcG t bs.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD Top Run(h&item&Entry&Slot&R&Size).
destruct(Yf4T initial s en fin t hp owns bs ts arr old o1 dst o2 src rv
M Root Fen Ft Src Dst Peer Width ReadyD Top Run)as(top&a&Grow& (P&_&_&_&_&_&_&Post&_) &_&Keep).
destruct Top as(Ptr&_&_&_&_&Block&_&_&Gr&_&_&Bounds&_&_&_&O&_).
unfold Yo in Entry,Ptr;rewrite Ptr in Entry;injection Entry as<-.
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ _ Block In)as(xs&r&ys&E&Sq&_).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Id:item=r).
{ apply(Ya8 s hp hp item r(proj1 R)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl Member))))).
pose proof(proj2 Sq)as Q;pose proof(proj2 Slot)as V;cbn[YaF record_offset]in Q;congruence. }
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(D0&_&B0&_).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Ft,<-Fen;exact D0).
assert(Byte:be t=be s)by(change(be(Yl t)=be(Yl s));rewrite Ft,<-Fen;exact B0).
assert(L:YaP t hp r).
{ apply(Yeq s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;split;[apply in_or_app;auto|exact Seg]|exact C]. }
exists top,r;split;[exact P|split;[|exact(conj(conj(YaQ t top r(Post r Member))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yj;rewrite(Keep bs 80 _(or_introl O));[exact(proj2 Slot)|].
pose proof(Bounds bs 80 O);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc8c.
Module Qc8d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qar QY QjS QT QaEo QbF QZ QawI Qaw9 QgT QQ QawL QawM Qc8Q Qc3J Qac QbQ Qbm Qaw8 Qbh QN Qaq Qas Qae QeQ.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Theorem Yhbw {F}(origin u w en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:let bytes:=w2n stop-w2n packet in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=@YMG F bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped u ->w2n msg+176<=w2n packet ->Yhbd origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(Yl u) ->evaluate(YV9,u)=(None,w) ->Yl en=Yl w ->YcG u bs ->YcG en bs.
Proof.
intros bytes owns Inv Mu Gap(Live&Cells&Side&Old&Floor&_&Early)Alloc Fr.
destruct(Yc5 u w(Some(strlit "binner"))_ _ Alloc)as(body&ls&rt&rv&t& (vs&Args&Lookup&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 Mu)in Lookup.
assert(D:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeIV _ _ _ _ _ _ D Lookup)as(-> &K&C).
set(s:=set_locals ls(dec_clock u))in*.
assert(M:mapped s)by exact Mu.
assert(I:Inv s)by exact(Y5A(Yl u)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live).
destruct(YeIP s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M Gap I K C Run)as(Final&Same).
pose proof(YhTq s t bs tx msg fence first owns bw ow rv M(proj1 I)Cells Run)as Rec.
pose proof(proj1 I)as Groups.
pose proof Groups as(hp&old&fresh&warm&H&A&Hi&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeHy s bs tx msg fence first owns Groups)as(h&r&d&ac&sc&H' &_&_&_& (Base&Width&Wide&Rep) &_).
unfold Yo in H,H';rewrite H in H';injection H' as<-.
destruct(Ycw s hp _ _ _ _ Rep Base Wide(Yx r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
destruct(Y2j s t hp 32 32 4 rv M H ltac:(lia)Hi A ltac:(vm_compute;reflexivity)K C Run)as(_&top&End&Al&Size&New).
pose proof(YbnA s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
intro Link.
apply(Ynp t en bs ltac:(now rewrite Fr)).
destruct(Ynp u s bs eq_refl Link)as(h0&item&P0&Slot&R&W).
unfold Yo in P0;rewrite H in P0;injection P0 as<-.
exists top,item;split;[exact End|split].
- split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yj;rewrite Keep;[exact(proj2 Slot)|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact W].
apply(YqF t hp top item ltac:(lia)).
apply(Yeq s t hp item R Dom Byte).
intros b len x Seg Cx.
destruct(proj1 R)as(Bi&_&Si&Ri).
pose proof(Ycw s hp _ _ _ _ Ri Bi Si b len Seg).
apply Keep;unfold YB in Cx;lia.
Qed.
End Qc8d.
Module Qc8e.
Import Q1x Qc8M Qbp3 Qc8O Q97.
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
Import QaA Qbd Qc8b Qar QT QoX QcQ QbF Qaw9 QgT QDs Qc8c QQ Qc8d Qc8W Qc8Z Qc8Q Qc8G Q8p Qc8Y Qc8P Qc3J Qvv QJ Qac QG Qc54 Qb8x Qc3I Qb90 QaQ Qae QaW.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_htab_union_into).
Local Abbreviation set_body:=(Yi guestFn_htab_set).
Theorem Yhbx {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret:let bytes:=w2n stop-w2n packet in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
let More:=Yhbd y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in
mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)x ->reached(Yi guestFn_merge_tx_into_block)x YvR y ->YhE y h regions bs tx arr old others ->YSW y h old others Src bs tx bw ow ->Inv y ->Yd7 y bw ->w2n msg+176<=w2n packet ->evaluate(YvR,y)=(Some(panSem.Return ret),z) ->YcG y bs ->YcG z bs.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Gap Run Link.
pose proof Top as(Ptr&_).
pose proof Seed as(Cb&Co&_).
assert(Init:More(Yl y)).
{ pose proof(Y5A y(Yl y)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as Ly.
destruct(Y00 y h regions bs tx arr old others bw Top Cb)as(rb&I&Addr&Sz&Rb).
split;[exact Ly|split;[exact(conj Cb Co)|]].
destruct Ly as(G&hp&parts&records&zones&os&fs&ix&H&Dir&_&_&_&_&_&Name&_&_&Ix&_).
assert(hp=h)by(change(Yo y hp)in H;unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
split;[exact(conj(Yhbb _ _ _ _ _ _ _ h ix G H Name Ix)(YFq y(Yl y)eq_refl))|].
split;[exact(YhbY y(Yl y)_ _ _ _ _ eq_refl Dir)|split].
- intros q Q;unfold Yo in Q,H;rewrite H in Q;injection Q as<-;lia.
- split;[|intros;reflexivity].
rewrite<-Addr in Empty|-*;exact(proj1(YhWE y h rb _ _ Rb Empty)). }
clear Ptr. set(J:=fun st=>More st/\YcG st bs).
assert(End:J(Yl z)).
{ refine(Yhbm initial x y z h regions bs tx arr old others Src bw ow ret J(w2n h)M At Ry Top Seed(conj Init(Ynp y(Yl y)bs eq_refl Link))_ _ _ Run).
- intros w v(V&_)E _;injection E as<-.
exact(Yhbn y(Yl w)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ V).
- intros u w en fin new b o key rv Mu(Start&Li)B0 O0;injection B0 as<-;injection O0 as<-.
intros Hp B T Alloc Frame Row Tab K V StoreRun Values.
destruct(Yhbs y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)Mu Gap Start Alloc Frame)as(Me&Before&Cells&Side&Old&Limit&Early).
assert(Key:Yh6 en ow key).
{ change(Yh6(Yl en)ow key);rewrite Frame;exact Row. }
assert(ReadIx:YcG(Yl fin)bs).
{ apply(Ynp fin(Yl fin)bs eq_refl).
refine(Yhbu en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Build_record_table 32 20 24 32)bw key new rv owns
ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])Tab K V StoreRun ltac:(discriminate)_).
exact(Yhbw y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)Mu Gap Start Alloc Frame(Ynp(Yl u)u bs eq_refl Li)). }
assert(Step:w2n h<=w2n new/\More(Yl fin)).
{
destruct(YhTn en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before(proj1 Cells)(proj2 Cells)Key Tab K V StoreRun)as(After&Same).
pose proof(YhTp en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before Cells Key Tab K V StoreRun)as Rec.
destruct(Yhbr y en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Build_record_table 32 20 24 32)bw key new rv(w2n h)owns
ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])Tab K V StoreRun Side Old(proj2 After))as((SideT&TraceT) &OldT&Grow).
destruct Start as(_&_&_&_&Floor&Term&_).
pose proof(Floor new Hp)as Age.
pose proof After as(G&hp&_&_&_&_&_&ix&H&_&_&_&_&_&_&Name&_&_&Ix&_).
split;[exact Age|].
split;[exact(Y5A fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl After)|split;[exact Rec|split]].
- split;[|exact(YCa y fin(Yl fin)TraceT(YFq _ _ eq_refl))].
exact(Yhbc fin(Yl fin)bs tx msg fence first owns(w2n h)hp ix G H
ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix SideT eq_refl eq_refl eq_refl ltac:(intros;reflexivity)).
- split;[exact(YhbZ y fin(Yl fin)hp hp dir(w2n h)
(YQ _ _ _ _ StoreRun Me)H H(N.le_refl _)eq_refl eq_refl eq_refl ltac:(intros;reflexivity)OldT)|].
split;[|split].
+destruct(proj1 Before)as(h0&_&_&_&Ptr&_).
intros q Q;exact(N.le_trans _ _ _(Limit h0 Ptr)(Grow h0 q Ptr Q)).
+exact(Values _ Term Age).
+intros a A;exact(eq_trans(Same a A)(Early a A)).
}
exact(conj(proj1 Step)(conj(proj2 Step)ReadIx)).
- intros st en fin hp os o1 dst o2 src rv Site Frame S D Peer Width Ready Tx Body Age(A&I).
split;[exact(Yhbe initial y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ st en fin hp regions os o1 dst o2 src rv M Site Frame S D Peer Width Ready Tx Body Age A)|].
exact(Yhbv initial st en fin(Yl fin)hp regions bs tx arr os o1 dst o2 src rv
M Site Frame eq_refl S D Peer Width Ready Tx Body(Ynp(Yl st)st bs eq_refl I)). }
exact(Ynp(Yl z)z bs eq_refl(proj2 End)).
Qed.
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
Import lemmas.
Import QaA Qbd Qar QY QT QU QbF QZ QgT QQ Qw5 QJ Qb9 Q21 QaR Qaq QC7 Qas QG Qb90 QaQ Qae Qbq QaW QeQ Qcp Qcj.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Theorem Yhby {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial union_body s ->Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->record_offset br<>72 ->YcG s bs ->YcG t bs.
Proof.
intros owns M At(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin Tin Width D S ArgD ArgS Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybn s bs _ _ br Block Bin)as(pre&target&post&Old& ((Ddom&Dptr) &Dw&_)).
destruct(Ybn s tx _ _ tr Tx Tin)as(before&source&after&Fresh& ((_&Sptr) &Sw&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
assert(NDold:List.NoDup(map Yx old)).
{ rewrite List.map_app in ND;apply List.NoDup_app_remove_r in ND.
rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND). }
rewrite Eq in Gr,ND.
destruct(YeHv s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya8 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
destruct(YeID initial s t hp owns pre target tail source ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)ND Bounds Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
intros Off(h0&item&Entry&Slot&R&Size).
unfold Yo in Entry;rewrite Ptr in Entry;injection Entry as<-.
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ _ Block In)as(xs&r&ys&E&Sq&_).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Ir:List.In r(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;auto).
assert(Id:item=r).
{ apply(Ya8 s hp hp item r(proj1 R)(proj1(proj1 Gr r Ir))).
pose proof(proj2 Sq)as Q;pose proof(proj2 Slot)as V;cbn[YaF record_offset]in Q;congruence. }
subst item.
assert(Ne:Yx target<>Yx r).
{ refine(Yf59 s bs _ old Block NDold br YaF _ _ Bin In Off _ Sq).
split;[exact Ddom|congruence]. }
assert(Peers:List.In r(pre++tail)).
{ apply in_app_or in Ir as[I0|[I0|I0]];[apply in_or_app;auto|congruence|apply in_or_app;auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:YaP t hp r).
{ apply(Yeq s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;auto|exact C]. }
assert(J:List.In r(pre++YdD target arrays::tail)).
{ apply in_app_or in Peers;apply in_or_app;cbn[List.In];tauto. }
exists top,r;split;[exact P|split;[|exact(conj(conj(proj1(proj1 Group r J))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yj;rewrite(W bs 80 _ ltac:(left;left;left;left;auto));[exact(proj2 Slot)|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc8f.
Module Qc8g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QWo Qbd Qc8f Qar QY QT QoX QbF Qaw9 QgT QQ Qaf QJ Qac Qas QG QaQ Qbq QU3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Theorem Yhbz {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(YNh off)s ->List.In off[24;8;40;16;48] ->Inv s ->evaluate(YNh off,s)=(None,t) ->YcG s bs ->YcG t bs.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeII off Off)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybn s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybn s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPd s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)Bs Ts DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
pose proof(Y5A s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yj en bs(record_offset br)=Word(Yx target))by(change(Yj(Yl en)bs(record_offset br)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
intro Link.
assert(Ne:record_offset br<>72).
{ rewrite Bo;cbn[List.In]in Off;repeat destruct Off as[<-|Off];[discriminate|discriminate|discriminate|discriminate|discriminate|contradiction]. }
apply(Ynp end_ t bs Exit).
exact(Yhby initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val
M Site Ge Ce Brow Tr Width De Se Dst Src Body Ne(Ynp s en bs Entry Link)).
Qed.
End Qc8g.
Module Qc8h.
Import Q1x Qc8N Qae Qc8R Q8p Q97 Qc8F Qab Qbz QbF QjH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QC7 QBf Qaw8 QyY Qck QbN QaI QaR Qae Qj7 QkB QaH QfJ Qaa Qac QQ QG QT QN Qaf QJ QU Qas.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import panLang.
Import Qaw9 QXK QU3 QMm QarW Qbm Qay Qbj QaB.
Import QoX QaX QawG Qc3T Qc3S QaA Qar.
 
Import QaQ Qc8X Qc8a Qb90 Qvv QcQ Qc8e Qc8g QgT.
Theorem Yhc0 {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)x ->follows_route YeyR(Yi guestFn_merge_tx_into_block)x YvR y ->evaluate(YvR,y)=(Some(panSem.Return ret),z) ->w2n msg+176<=w2n packet ->Inv x ->YhE x hp regions bs tx arr old others ->YSW x hp old others Src bs tx bw ow ->Yd7 x bw ->
(YcG x bs ->YcG z bs) /\
(exists bound,w2n hp<=w2n bound/\Yhbf z bs dir bound/\forall top,Yo z top ->w2n bound<=w2n top) /\
Yhbo z bs arr/\Inv z/\Y44 x z dir/\YLI x z/\forall a,YgR pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G0 T0 F0 Empty0.
pose proof At as At0;pose proof(YdJ _ _ _ _ _ Route)as Ry.
pose proof(Yn _ _ _ _ _ _ At(YdJ _ _ _ _ _ Route))as Site.
rewrite installed_union_order in At,Route;cbn[fold_right YZi]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YLv initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(YeIK initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto)G0 R1)as(G1&K1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YLv initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(YeIK initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto)G1 R2)as(G2&K2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YLv initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(YeIK initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto)G2 R3)as(G3&K3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YLv initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(YeIK initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto)G3 R4)as(G4&K4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YLv initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(YeIK initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto)G4 R5)as(G5&K5).
destruct(Yhbq initial x u1 hp regions bs tx arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)Src bw ow
M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 Empty0 R1)as(h1&o1&L1&T1&F1&Empty1).
destruct(Yhbq initial u1 u2 h1 regions bs tx arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)Src bw ow
M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 Empty1 R2)as(h2&o2&L2&T2&F2&Empty2).
destruct(Yhbq initial u2 u3 h2 regions bs tx arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)Src bw ow
M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 Empty2 R3)as(h3&o3&L3&T3&F3&Empty3).
destruct(Yhbq initial u3 u4 h3 regions bs tx arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)Src bw ow
M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 Empty3 R4)as(h4&o4&L4&T4&F4&Empty4).
destruct(Yhbq initial u4 u5 h4 regions bs tx arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)Src bw ow
M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 Empty4 R5)as(h5&o5&L5&T5&F5&Empty5).
split.
{ intro Index0.
pose proof(Yhbz initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto)G0 R1 Index0)as Index1.
pose proof(Yhbz initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto)G1 R2 Index1)as Index2.
pose proof(Yhbz initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto)G2 R3 Index2)as Index3.
pose proof(Yhbz initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto)G3 R4 Index3)as Index4.
pose proof(Yhbz initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto)G4 R5 Index4)as Index5.
exact(Yhbx initial x u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h5 regions o5 others Src bw ow ret
M At0 Ry T5 F5 G5 Empty5 Room Run Index5). }
destruct(Yhbt initial x u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h5 regions o5 others Src bw ow ret
M At0 Ry T5 F5 G5 Empty5 Room Run)as(Frontier&FinalBound&Band&Final&Carry&Trace&K).
split;[exists h5;split;[lia|exact(conj Frontier FinalBound)]|].
split;[exact Band|].
split;[exact Final|split].
{ intros area Areas0.
pose proof(Yhb9 initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto)G0 R1 area Areas0)as Areas1.
pose proof(Yhb9 initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto)G1 R2 area Areas1)as Areas2.
pose proof(Yhb9 initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto)G2 R3 area Areas2)as Areas3.
pose proof(Yhb9 initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto)G3 R4 area Areas3)as Areas4.
pose proof(Yhb9 initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto)G4 R5 area Areas4)as Areas5.
exact(Carry area Areas5). }
split.
{
pose proof(YhbP initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto)G0 R1)as O1.
pose proof(YhbP initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto)G1 R2)as O2.
pose proof(YhbP initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto)G2 R3)as O3.
pose proof(YhbP initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto)G3 R4)as O4.
pose proof(YhbP initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto)G4 R5)as O5.
exact(YCa x u1 z O1(YCa u1 u2 z O2(YCa u2 u3 z O3(YCa u3 u4 z O4(YCa u4 u5 z O5 Trace))))). }
intros a W;now rewrite(K a W),(K5 a W),(K4 a W),(K3 a W),(K2 a W),(K1 a W).
Qed.
Theorem Yhc1 {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)x ->follows_route YeyR(Yi guestFn_merge_tx_into_block)x YvR y ->evaluate(YvR,y)=(Some(panSem.Return ret),z) ->w2n msg+176<=w2n packet ->Inv x ->YhE x hp regions bs tx arr old others ->YSW x hp old others Src bs tx bw ow ->Yd7 x bw ->
(YcG x bs ->YcG z bs) /\
Inv z/\Y44 x z dir/\YLI x z/\forall a,YgR pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G T Seed Empty.
destruct(Yhc0 initial x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow
M At Route Run Room G T Seed Empty)as(Index&_&_&Rest).
exact(conj Index Rest).
Qed.
End Qc8h.
Module Qc8i.
Import Q1x Q97 Qc8F QMm.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaq Qas QY Qae QJ Qaf QQ Qab Qaa Qai Qam QJP QbW Qac Qad QTk QiB QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QN QT Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 QG Qbp QaM Qay Qbm QeC.
Import finite_map.
Import string.
Import mlstring.
Import QIL QaV Qbg Qav Qaj QSM Qlo Qa3 Qiv QyY QbN QoY Qck Qah QcD QNy QsS Qcj Qb9 Qb3 Qaq Qa9 Qbd Qaz QaH Qad QZ QaQ Qas Qb61 QgF QU QJ Qay Qew Qfw QdR.
Import alignment.
Import Qb64 QawB QWL QaI Qbe QNy QsS.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8 QkH QmM QmN QY QaH.
Import Qbm Qiw Qa0 Qol Qaq Qb3 QuP QvQ QXB QXj QaN5 Ql1 Qjm QfS QjY Qak Qde QV0 Qb65 QoX Qbq QBf QKR QaW Qag Qa7 Qc9 Qb64 QbA Qa3 Qas Qbd QaQ QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Import Qvv Qea QNT QSh QgF Qaz.
Import Qc52 Qb8w Qt6 QsT Qc53 QsS.
Import QMV Qb90 Qc54 Qu4 Qb8E QcQ.
Import Qc55 Qc56 QaR QGl QyD QjH Ql7 Qae.
Definition merge_records(bs tx b:word 64)(n:N):=(b=bs/\n=80) \/ (b=tx/\n=72).
Import Qc4p QA8 Qvx QBn QboE Qb9 Qa3 Qc57 Qc59 Qkm QeJ Qc8h Qaw9 QaA QbF Qar QfJ QjH QgT Qfo.
Definition merge_protected(bs tx:word 64)(extra:word 64->N->Prop) (b:word 64)k:=merge_records bs tx b k \/ (b=n2w 88/\k=w2n bs+80-88) \/extra b k.
Import QC7.
Theorem Yhc2 {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet) ->Ydn s bs tx buf arr msg owns X ->YVU s bs tx sources ->YlX s bs bo buf(Ydp sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb1 s tx ->Yia s tx hp0 outer sources ->YhN s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd7 s bw) ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Y7 s bs tx msg fence first extra ->
(forall r,List.In r sources ->Yau r=32 ->Yaw extra r) ->
(forall p k,extra p k ->w2n msg+176<=w2n p ->Yyy s bs pl rows n bo arr tx log buf cell dir floor p k ->Yyy z bs pl rows n bo arr tx log buf cell dir floor p k) /\
(exists region:word 64->N->Prop,(forall b k,merge_protected bs tx extra b k ->region b k) /\
Yb9 region s z/\YhWN z region bs tx arr) /\
YeZ z bs arr/\Yb9(YCl bs arr)s z/\
(YcG s bs ->YcG z bs) /\
YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)z/\
Y44 s z dir/\YLI s z/\forall a,YgR pl bo a ->memory z a=memory s a.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep.
destruct(YVg s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&_).
pose proof(Y0j s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
pose proof(YM6 s bs tx msg fence first owns(fun _ _=>False)extra(Yej s bs tx msg fence first(fun b k=>owns b k \/False)owns(proj1 Reg)ltac:(intros b k[J|J];[exact J|contradiction]))Extra)as Combined.
destruct Reg as(_&top&parts&records&zones&os&fs&ix&Pt&_&Os&_&Gr&Strong&_).
pose proof Combined as(hp&old&fresh&warm&H&A&Max&BL&_&_&_&_&Bs&Ts&Old&Fresh&_&Group&ND&Bounds).
assert(Eh:hpt=hp)by(unfold Yo in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yo in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(YsJ s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->YaB s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
set(Rgn:=merge_protected bs tx extra).
assert(Inc:forall b k,Rgn b k ->owns b k \/False \/extra b k).
{ intros b k[[(-> & ->)|(-> & ->)]|[(-> & ->)|J]];[now left|now left| |now right;right].
left;left;left;left;right;right;right;right;right;split;reflexivity. }
assert(Avoid:forall r,List.In r(old++fresh) ->Yaw(Ydp sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1&o2&B1&B2& ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(Ya8 s hp hp r' row(proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(YaQ s hp row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yj s bs 72=panSem.Word(Yx r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->Ybd s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(YhVn s bs tx sources hp o1 fresh St B1 Fresh R1)as Gap.
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:Yc1 s hp(fun b k=>Rgn b k \/Ydp sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G&Apart).
split;[exact G|intros b k c l[O|S];[exact(Apart b k c l(Inc b k O))|exact(Avoid r I b k c l S)]].
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map Yx(old++fresh))).
{ rewrite map_app in ND;exact(proj1(YMR _ _ ND)). }
assert(Src:forall r,List.In r sources ->Yau r=32 ->Ybd s hp r/\w2n tx+72<=w2n(Yx r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B&Key&Str&Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min&Ak&An&Ao&_&Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Away:forall r,List.In r sources ->Yau r=32 ->Yaw Rgn r).
{ intros r I W b k c l J Seg.
destruct(Src r I W)as(Ready&Lo).
pose proof(Yt4 s hp r c l Ready Seg).
destruct J as[[(-> & ->)|(-> & ->)]|[(-> & ->)|E]].
- left;lia.
- left;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Sep r I W b k c l E Seg). }
destruct(YhWC s hp Rgn bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U(fun b k O=>Bounds b k(Inc b k O))K L T(or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl)))Rows Fields Src Pair Away)as(others&Top&Cover).
destruct(YhWH s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw&Seed).
destruct(YhWI s z ret Run)as(y&Route&Tail).
destruct(YhWP initial s y hp _ bs tx arr old others _ bw _ M At Route(YhWJ s hp _ bs tx arr old others Top)Seed z ret Tail)as(EndRows&Words&Final&Zero).
 
split.
{ intros p k J LowP GapP.
pose proof(Bounds p k(or_intror(or_intror J)))as(_&_&Below).
set(last:=n2w(w2n p+k):word 64).
assert(Len:w2n last-w2n p=k)by(unfold last;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt hp);lia);lia).
assert(Tables:Y7 s bs tx msg fence first(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)p last)).
{ refine(Yej s bs tx msg fence first _ _ Combined _).
intros a l[Q|[-> ->]];[left;now left|rewrite Len;right;now right]. }
rewrite<-Len in GapP|-*.
exact(proj2(proj1(proj2(Yhc1 initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first p last ret
hp Rgn old others(Yf8 sources)bw(Yx outer)M At Route Tail LowP(conj Tables GapP)Top Seed(Empty bw(proj1 Seed)))))). }
split;[exists(fun b k=>Rgn b k \/YCl bs arr b k);exact(conj(fun b k J=>or_introl J)(conj Words Final))|].
split;[exact EndRows|split;[intros b k a G C;exact(Words b k a(or_intror G)C)|]].
exact(Yhc1 initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret
hp Rgn old others(Yf8 sources)bw(Yx outer)M At Route Tail Room Begin Top Seed(Empty bw(proj1 Seed))).
Qed.
End Qc8i.
Module Qnp.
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
Import Qdh QcI QbP QdW Qj7 Qb9 Qac QkB QN Qaq Qas Qae Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qpp QOT QOl Qd8 QbA QcF.
Definition YKb(s:S)dir:=exists hp parts records zones index,YcM s hp dir parts records zones/\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) /\
YaB s hp index/\
forall ws item,YaC s ws item ->forall b len,Yen s hp dir parts records zones b len \/YZ index b len ->forall c k,YZ item c k ->YV b len c k.
 
Lemma Yhc3(s:S)ws bs pl msg X item:FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yg9 s ws bs pl msg X item ->forall w q,YaC s w q ->q=item.
Proof.
intros Name(_&_& (_&Slot) &_&_& (h&Ready) &_)w q(hp&_&_&_&_&W& (_&Ptr) &_&_&R).
rewrite Name in W;injection W as<-.
refine(Ya8 s hp h q item(YaQ _ _ _ R)
(YaQ _ _ _ Ready)_).
rewrite Slot in Ptr;now injection Ptr.
Qed.
Theorem Yhc4(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YW2 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YKb s dir.
Proof.
intros(_&ws&item&W&Data&Peer&_&_&hp&parts&records&zones&old&fresh&index&H&Dir&_&_&_&_&_&Name&_&Start&Ready&_&_&_&Floor&_&_&
(_&_&Protect) &_)Keys Low Above.
pose proof Dir as(_&_&_&_&_&Lists).
exists hp,parts,records,zones,index;refine(conj Dir(conj Name(conj Ready _))).
intros w q Live b len Read c k Seg.
pose proof(Yhc3 s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High].
- right;destruct Read as[P|I].
+pose proof(Yu2 s hp dir _ _ _ floor Lists Floor b len P);lia.
+pose proof(Yde s hp index b len Ready I);lia.
- destruct Read as[P|I].
+destruct(Protect c k(conj Seg High))as(Cover&Rows&Zones).
exact(YCc s hp dir parts records zones c k Lists Cover Rows Zones b len P).
+exact(proj2(Peer c k(conj Seg High))hp index H Name Ready b len I).
Qed.
Lemma layout_same(s t:S)dir:Yl t=Yl s ->YKb s dir ->YKb t dir.
Proof.
intros E(h&ps&rs&zs&ix&Dir&N&R&Gap).
exists h,ps,rs,zs,ix;split;[exact(Yuc s t h dir ps rs zs E Dir)|].
change(FLOOKUP(globals(Yl t))(Yag false)=Some(ValWord(Yx ix)) /\
YaB(Yl t)h ix/\
forall ws item,YaC(Yl t)ws item ->forall b len,Yen(Yl t)h dir ps rs zs b len \/YZ ix b len ->forall c k,YZ item c k ->YV b len c k).
rewrite E;exact(conj N(conj R Gap)).
Qed.
End Qnp.
Module Q4n.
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
Import QcI QOl QbP Qac Qnp QN Qaq Qas Qae Qb9 Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition Yhc5(s:S) (bs:word 64) :=exists hp ix,Yo s hp/\
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\
YaB s hp ix/\
forall w q,YaC s w q ->forall b len c k,YZ ix b len ->YZ q c k ->w2n bs<w2n c+k ->YV b len c k.
Theorem Yhc6(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YW2 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->Yhc5 s bs.
Proof.
intros(_&ws&item&W&Data&Peer&_&_&hp&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&
(_& (_&ix&Key&_&Ready&_) &_) &_)Keys.
exists hp,ix;split;[exact H|split;[exact Key|split;[exact Ready|]]].
intros w q Live b len c k I Seg Above.
pose proof(Yhc3 s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High];[lia|].
apply(proj1(Peer c k(conj Seg High))b len);right.
exists hp,ix;auto.
Qed.
Lemma Yhc7(s t:S)bs:Yl t=Yl s ->Yhc5 s bs ->Yhc5 t bs.
Proof.
intro Frame;change(Yhc5(Yl s)bs ->Yhc5(Yl t)bs).
now rewrite Frame.
Qed.
End Q4n.
Module Q29.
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
Import QcI QfM QHn QbP QY Qac Qb9 Q4n QaR QN Qaq Qas QyD Qae Qa3 Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition YFj(s:S) (bs:word 64) :=exists ix,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\
YBW s(Yx ix)=ix/\
forall w q,YaC s w q ->forall b len c k,YZ ix b len ->YZ q c k ->w2n bs<w2n c+k ->YV b len c k.
Lemma Yhc8(s t:S)bs:Yl t=Yl s ->YFj s bs ->YFj t bs.
Proof.
intro Frame;change(YFj(Yl s)bs ->YFj(Yl t)bs).
now rewrite Frame.
Qed.
Lemma Yhc9(s:S)bs:Yhc5 s bs ->YFj s bs.
Proof.
intros(h&ix&H&Name&Ready&Apart).
exists ix;exact(conj Name(conj(YqV s h ix(YaQ s h ix Ready))Apart)).
Qed.
Lemma YhcA(s t:S)bs ws item:YFj s bs ->YaC s ws item ->YaC t ws item ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
(forall tab,FLOOKUP(globals s)(Yag true)=Some(ValWord tab) ->forall i,i<=80 ->Yj t tab i=Yj s tab i) ->YFj t bs.
Proof.
intros(ix&Name&Read&Apart)Before After Key Keep.
exists ix;split;[now rewrite Key|split].
- rewrite<-Read at 2;unfold YBW,YN9.
now rewrite !Keep by(first[exact Name|lia]).
- intros w q Q;destruct(live_cache_unique t ws item w q After Q)as(-> & ->).
exact(Apart ws item Before).
Qed.
Lemma YhcB(s:S)bs tx msg fence first owns buf arr hp ix:Y7 s bs tx msg fence first owns ->Yj2 s bs tx buf arr ->YmA s msg ->Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->Y7 s bs tx msg fence first(YZ ix).
Proof.
intros(h&old&fresh&warm&H&Al&Cap&B&T&F&M&End&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)Protected Headers Ptr Key Ready.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Protected hp old fresh ix Ptr Bl Tr(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))Key Ready)as(_&Lower&_).
destruct(Headers hp ix Ptr Key Ready)as(_&_&Upper).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;pose proof(proj1(proj1 Group r I))as R;split;[exact R|].
apply YBD;apply in_app_or in I as[L|U].
+intros b len c k Seg;apply(Lower b len c k);right;right;exists r;auto.
+exact(Upper warm r W U R).
- destruct Ready as(Base&Width&Stride&Contents).
exact(Yhi _ _ _ _ _ _ Contents Base Stride).
Qed.
End Q29.
Module QUt.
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
Import Qxf QY QT Qt6 Qo0 QQ Qc8i Qc56 QMV Qvv Qc59 QJ Qac QiN Qb8E QN QmF Qas QG Qc54 Qkm Qu4 Qb8w Qb90 QaQ Qa3 Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
 
Definition YtO {F}(s:state 64 F)hp bs(tx:word 64)old others:=forall bw,Yj s bs 32=panSem.Word bw ->Yhc s bw(n2w 20*n2w 8)%w(fun v=>YHN s hp others v/\w2n v<w2n tx) /\
(forall r,List.In r old ->Yx r=bw ->YCU s r).
Theorem YhcC {F}(s:state 64 F)hp owns bs tx arr old others hp0 outer sources:YhE s hp owns bs tx arr old others ->Yia s tx hp0 outer sources ->
(forall v,Yf8 sources v ->Y1y others v) ->YtO s hp bs tx old others ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->w2n tx<=w2n(Yx outer) ->exists bw,YSW s hp old others(Yf8 sources)bs tx bw(Yx outer).
Proof.
intros(_&_&_&_&_&Old&Fresh&Ready&_&ND&_)
(_& (_&Slot) &R&Terminals)Members Prior Floor Bound.
destruct(Yzr _ _ _ Old(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&InB& (_&B) &_).
change(Yj s bs 32=panSem.Word(Yx br))in B.
destruct(Fresh(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(tr&InT& (_&T) &Width&_).
change(Yj s tx 32=panSem.Word(Yx tr))in T.
change(Yau tr=20)in Width.
rewrite Slot in T;injection T as E.
exists(Yx br);split;[exact B|split;[exact Slot|split]].
- intros v V;pose proof(Members v V)as M;split;[exact M|].
destruct M as(q&I&Addr&W);intro Eq.
assert(Same:q=tr)by(exact(Yf2U _ q tr ND(in_or_app _ _ _(or_intror I))
(in_or_app _ _ _(or_intror InT))(eq_trans Addr(eq_trans Eq E)))).
subst q;lia.
- destruct(Prior _ B)as(Entries&Links).
split.
+refine(YeJj s _ _ _ _ _ Entries).
intros v(Here&Early);split;[exact Here|split;[|intro Eq;rewrite Eq in Early;lia]].
intros(q&I&Addr&_);specialize(Floor q I);rewrite Addr in Floor;lia.
+split;[|exact Links].
exact(Yf5B s hp0 outer sources(proj1 R)
(YeJL s hp0 outer sources R Terminals)).
Qed.
Theorem YhcD {F}(initial s z:state 64 F)ret hp owns bs tx arr old others hp0 outer sources:mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YhE s hp owns bs tx arr old others ->Yia s tx hp0 outer sources ->
(forall v,Yf8 sources v ->Y1y others v) ->YtO s hp bs tx old others ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->w2n tx<=w2n(Yx outer) ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Yb9 owns s z/\YhWN z owns bs tx arr.
Proof.
intros M At Top Directory Members Prior Floor Bound Run.
destruct(YhcC s hp owns bs tx arr old others hp0 outer sources
Top Directory Members Prior Floor Bound)as(bw&Seed).
destruct(YhWI s z ret Run)as(y&Route&Tail).
destruct(YhWP initial s y hp owns bs tx arr old others _ bw _ M At Route
Top Seed z ret Tail)as(_&Words&Final&_).
exact(conj Words Final).
Qed.
 
Theorem YhcE {F}(initial s z:state 64 F)ret hp owns bs tx arr old others Src bw ow:mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YhE s hp owns bs tx arr old others ->YSW s hp old others Src bs tx bw ow ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists h rows peers,YhE z h owns bs tx arr rows peers/\
forall later:word 64,w2n h<=w2n later ->YtO z h bs later rows peers.
Proof.
intros M At Top Seed Run.
destruct(YhWI s z ret Run)as(y&Route&Tail).
destruct(YhWG initial s y hp owns bs tx arr old others Src bw ow
M At Route Top Seed z ret Tail)as(h&rows&peers&src&b&o&Final&Slot&Entries&Links).
exists h,rows,peers;split;[exact Final|].
intros later Limit tab Name;rewrite Slot in Name;injection Name as<-.
split;[|exact Links].
refine(YeJj z _ _ _ _ _ Entries).
intros v(Here&_);split;[exact Here|].
destruct Here as(r&I&Addr&Width&Base&Key&Stride&Contents).
destruct(Yhi z h(Yx r) (Yau r) (table_stride r)
(table_arrays_at r)Contents Base Stride(Yx r)88(or_introl(conj eq_refl eq_refl)))as(_&_&End).
rewrite Addr in End;lia.
Qed.
End QUt.
Module Q6v.
Import QmF Qa9.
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
Import QUt QY Qa3 Qb8x Qabi Qas Qo0 QiN Qb8w Qkm QZ Qaq QcQ QN QT.
Open Scope N_scope.
Import Qc8R Qvv QaQ QMV QbA Qbd.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhcF(sys:S)bs(low:word 64):=exists bw,Yj sys bs 32=panSem.Word bw/\
Yhc sys bw(n2w 20*n2w 8)%w(fun v=>w2n low<=w2n v).
 
Lemma YhcG(z sys:S)h oldOwn bs oldTx arr previous prior dir bound low:YhE z h oldOwn bs oldTx arr previous prior ->Yhbf z bs dir bound ->w2n low<=w2n bound ->Yj sys bs 32=Yj z bs 32 ->memaddrs sys=memaddrs z ->
(forall r,List.In r previous ->Yj z bs 32=panSem.Word(Yx r) ->Yb9(YZ r)z sys) ->YhcF sys bs low.
Proof.
intros(_&_&_&_&_&Rows&_&Good&_) (_&bw&Slot&Terms)Age Eq Dom Keep.
destruct(Yzr _ _ _ Rows(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&Ib& (_&Field) &_).
change(Yj z bs 32=panSem.Word(Yx br))in Field.
rewrite Field in Slot;injection Slot as<-.
exists(Yx br);split;[exact(eq_trans Eq Field)|].
refine(YeJj sys _ _ _ _ _(Y3L z sys h br _ _(Good br Ib)Terms Dom(Keep br Ib Field))).
intros v Above;exact(N.le_trans _ _ _ Age Above).
Qed.
End Q6v.
Module Q2t.
Import QCs.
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
Import QaA QbA QcI QHn QbP QeE Qar QA8 QY QT Qag QcQ QbF QZ QboE QQ Qc8i Qaf QJ Q29 Q4n QBn QjH QN Qaq Qas QG Qc4p Qaz Qvx QyD Qu4 QsT QsS QaD0 Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q6v Qc8R Qpp Qpr QrI QzK Qyz Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition YhcH(sys:S)bs pl(arr:word 64)buf item registry regions:=exists(last:S)origin hp packet X ws msg,Ye7 X origin last hp registry regions packet/\
Yg9 last ws bs pl msg X item/\
X(n2w 88)(w2n arr+128-88) /\X buf 64/\
named_storage_index_covered last X/\YrA last sys/\
YhcF sys bs hp/\
(forall top,Yo sys top ->w2n hp<=w2n top).
Theorem YhcI(last sys:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item:YkB last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Ydn last bs tx buf arr msg owns X ->Yg9 last ws bs pl msg X item ->YrA last sys ->
(forall h,Yo last h ->YhcF sys bs h) ->
(forall h top,Yo last h ->Yo sys top ->w2n h<=w2n top) ->exists registry regions hp,Yo last hp/\Yjp last hp dir registry regions X/\
YhcH sys bs pl arr buf item registry regions.
Proof.
intros((Runtime&hp&parts&records&zones&old&fresh&index&A&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&
(_& (origin&registry&regions&Group&Accounts&Private) &Named) &IX) &Covered&_)
(_&Buffer&Prefix&_)Data Back Floor Grow.
exists registry,regions,hp;split;[exact A|split;[exact Accounts|]].
exists last,origin,hp,packet,X,ws,msg.
exact(conj Group(conj Data(conj Prefix(conj Buffer(conj Covered(conj Back(conj(Floor hp A)
(fun top=>Grow hp top A)))))))).
Qed.
End Q2t.
Module Qc8j.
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
Import QaA QbA QcI QHn QbP QeE Qar QA8 QY QT Qag QcQ QbF QZ QboE QQ Qc8i Qaf QJ Q29 Q4n QBn QjH QN Qaq Qas QG Qc4p Qaz Qvx QyD Qu4 QsT QsS QaD0 Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example storage_header_checks:forallb(Qag.entry_ok(Yag true)Yhr)(functions guestAst)=true/\
keeps_key(Yag true)Yhr(Yi guestFn_merge_tx_into_block)=true/\
keeps_key(Yag true)Yhr YoN=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QzK Qb9 Qcj.
 
Definition YhcJ(s t:state 64 HostMemory.HostMemory):=FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\
forall tab,FLOOKUP(globals s)(Yag true)=Some(ValWord tab) ->forall i,i<=80 ->Yj t tab i=Yj s tab i.
Lemma YhcK(s t:state 64 HostMemory.HostMemory)bs:Yhc5 s bs ->YhcJ s t ->YrA s t.
Proof.
intros(h&ix&Ptr&Name&Live&_) (Key&Keep)top q _ Named Ready.
rewrite Key,Name in Named;injection Named as Eq.
assert(Read:YBW t(Yx ix)=ix).
{ rewrite<-(YqV s h ix(YaQ s h ix Live))at 2.
unfold YBW,YN9.
now rewrite !Keep by(first[exact Name|lia]). }
rewrite Eq,(YqV t top q(YaQ t top q Ready))in Read.
subst q;exists h;auto.
Qed.
Lemma YhcL(s t u:state 64 HostMemory.HostMemory):YhcJ s t ->YhcJ t u ->YhcJ s u.
Proof.
intros(A&B)(C&D);split;[exact(eq_trans C A)|].
intros tab Name i L;exact(eq_trans(D tab(eq_trans A Name)i L)(B tab Name i L)).
Qed.
Theorem YhcM(initial s z:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet) ->Ydn s bs tx buf arr msg owns X ->YVU s bs tx sources ->YlX s bs bo buf(Ydp sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb1 s tx ->Yia s tx hp0 outer sources ->YhN s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd7 s bw) ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Yj2 s bs tx buf arr ->YmA s msg ->YhcJ s z.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers.
destruct(YVg s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&Apart).
pose proof(YhcB s bs tx msg fence first owns buf arr hpt st(proj1 Reg)Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->Yau r=32 ->Yaw(YZ st)r).
{ intros r I Width;apply YBD;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(Yhc2 initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YZ st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)as(_& (region&Inc&Keep&_) &_).
destruct storage_header_checks as(Closed&Check&_).
split;[exact(Yar _ _ Closed(Yi guestFn_merge_tx_into_block,s)(YP _ _(proj1 M)_ _ At)Check _ z Run)|].
intros tab Named i I;rewrite Name in Named;injection Named as<-.
unfold Yj;apply(Keep(Yx st)88 _(Inc _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))).
pose proof(Yde s hpt st _ _ Live(or_introl(conj eq_refl eq_refl)))as(_&Bound).
unfold YB;rewrite Yq by(pose proof(w2n_lt hpt);lia);lia.
Qed.
Import QU Qae Qc29 QdA Qai QaB Qb9 Qcj.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YhcN(initial s z:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet) ->Ydn s bs tx buf arr msg owns X ->YVU s bs tx sources ->YlX s bs bo buf(Ydp sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb1 s tx ->Yia s tx hp0 outer sources ->YhN s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd7 s bw) ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Yj2 s bs tx buf arr ->YmA s msg ->Yhc5 s bs ->forall ws item,YaC s ws item ->YaC z ws item ->YFj z bs.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Seed ws item LiveS LiveZ.
destruct(YhcM initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers)as(Key&Keep).
exact(YhcA s z bs ws item(Yhc9 s bs Seed)LiveS LiveZ Key Keep).
Qed.
Theorem YhcO(start s t:S)lower packet hp rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YoN s ->Ya s(strlit "out")packet ->Yo s hp ->YtC hp ->evaluate(YoN,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n packet+96<=w2n hp ->
(forall tab,FLOOKUP(globals t)(Yag true)=Some(ValWord tab) ->w2n tab+88<=w2n packet) ->YhcJ s t.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Fit Early.
destruct(YhRa start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut)as(_&_&_&_&_&_&_&Write).
destruct storage_header_checks as(Closed&_&Check).
pose proof(Yar _ _ Closed(YoN,s)(YP _ _(proj1 M)_ _ Site)Check _ t Run)as Eq.
split;[exact Eq|].
intros tab Named i I;specialize(Early tab(eq_trans Eq Named)).
unfold Yj;apply Write.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YhcP(start s t:S)lower packet hp rv bs ws item:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YoN s ->Ya s(strlit "out")packet ->Yo s hp ->YtC hp ->evaluate(YoN,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n packet+96<=w2n hp ->YFj s bs ->YaC s ws item ->YaC t ws item ->
(forall tab,FLOOKUP(globals t)(Yag true)=Some(ValWord tab) ->w2n tab+88<=w2n packet) ->YFj t bs.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Fit Seed Old New Early.
destruct(YhcO start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut Fit Early)as(Key&Keep).
exact(YhcA s t bs ws item Seed Old New Key Keep).
Qed.
Lemma YhcQ(s:S)bs(buf:word 64):YFj s bs ->w2n bs<=w2n buf ->forall v prev,YaC s v prev ->forall h ix,Yo s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s h ix ->forall b len c k,YZ ix b len ->YZ prev c k ->w2n buf+64<=w2n c ->YV b len c k.
Proof.
intros(q&Name&Read&Apart)Low v prev Live h ix Ptr Key I b len c k Seg Cache High.
rewrite Name in Key;injection Key as Same.
rewrite Same,(YqV s h ix(YaQ s h ix I))in Read.
subst ix;exact(Apart v prev Live b len c k Seg Cache ltac:(lia)).
Qed.
End Qc8j.
Module Q2G.
Import QHn Q1x Qac QCs.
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
Import QaA QbA QcI QHn QbP QeE Qar QA8 QY QT Qag QcQ QbF QZ QboE QQ Qc8i Qaf QJ Q29 Q4n QBn QjH QN Qaq Qas QG Qc4p Qaz Qvx QyD Qu4 QsT QsS QaD0 Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q6v Qc8R Qpp Qpr QrI QzK Qyz Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q2t Qc8j Qvv Qa3 Q4n.
Lemma YhcR(s t:S):Yl t=Yl s ->YhcJ s t.
Proof.
intros Frame;split.
- now change(FLOOKUP(globals(Yl t))(Yag true)=FLOOKUP(globals(Yl s))(Yag true));rewrite Frame.
- intros tab Name i L;exact(f_equal(fun x=>Yj x tab i)Frame).
Qed.
 
Theorem YhcS(last en z mark sys:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item h oldOwn previous prior:YkB last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Ydn last bs tx buf arr msg owns X ->Yg9 last ws bs pl msg X item ->Yhc5 last bs ->Yl en=Yl last ->YhcJ en z ->Yl mark=Yl z ->YhcJ mark sys ->YhE z h oldOwn bs tx arr previous prior ->oldOwn packet 96 ->w2n bs+80<=w2n packet ->
(exists bound,Yhbf z bs dir bound/\w2n bound<=w2n h/\
forall start,Yo en start ->w2n start<=w2n bound) ->
(forall top,Yo sys top ->w2n h<=w2n top) ->memaddrs sys=memaddrs z ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
(forall p,Yo last p ->YhcF sys bs p) /\
exists registry regions hp,Yo last hp/\Yjp last hp dir registry regions X/\
YhcH sys bs pl arr buf item registry regions.
Proof.
intros Loop Work Data Layout E Merge Exit Mark Top Packet Low(bound&Front&LimitH&Age)End Dom Write.
pose proof(YhcL last en sys(YhcR last en E)
(YhcL en z sys Merge(YhcL z mark sys(YhcR z mark Exit)Mark)))as Identity.
assert(Entry:forall p,Yo last p ->Yo en p).
{ intros p P;change(Yo(Yl en)p);now rewrite E. }
enough(forall p,Yo last p ->YhcF sys bs p)as Floors.
{ split;[exact Floors|].
refine(YhcI last sys bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item
Loop Work Data(YhcK last sys bs Layout Identity)Floors(fun p t P T=>N.le_trans _ _ _(N.le_trans _ _ _(Age p(Entry p P))LimitH)(End t T))). }
intros p P.
pose proof Top as(_&_&_&_&_&_&_&Ready& (Group&_) &_&_&Bounds&_).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h)as Cap.
refine(YhcG z sys h oldOwn bs tx arr previous prior dir bound p Top Front(Age p(Entry p P))_ Dom _).
- unfold Yj;apply Write.
+rewrite Yq by lia;lia.
+intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- intros r I Slot b len a Seg Cell.
pose proof(proj2(Yde z h r b len(Ready r I)Seg))as Fit.
pose proof(proj2(Group r(in_or_app _ _ _(or_introl I)))packet 96 b len Packet Seg)as Away.
unfold YB in Cell;unfold YV in Away.
apply Write;[lia|]. intros ->;rewrite Yq in Cell by lia;lia.
Qed.
Import QbF QaR QgT.
 
Definition YhcT(sys:S)bs arr buf item:=exists(initial last en z finish:S)ret pl rows n bo tx log cell dir floor packet stop msg fence first hp0 outer sources X ws h,let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial/\reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)en/\
Yl en=Yl last/\evaluate(Yi guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) /\
YkB last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
Ydn last bs tx buf arr msg owns X/\Yg9 last ws bs pl msg X item/\
YhN last hp0 sources X/\Yia last tx hp0 outer sources/\
YVU last bs tx sources/\YlX last bs bo buf(Ydp sources) /\
Yj2 last bs tx buf arr/\YeZ last bs arr/\Yb1 en tx/\
w2n msg+176<=w2n packet/\96<=w2n stop-w2n packet/\w2n bs<=w2n arr+128/\w2n arr+128<=floor/\
88<=w2n bs/\w2n bs+80<=w2n bo/\w2n bo+72<=dimword 64/\
88<=w2n(YE bs) /\w2n(YE bs)+24<=w2n arr+128/\w2n arr+128<=w2n tx/\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) /\
(forall r,List.In r sources ->Yau r=32 ->w2n packet+96<=w2n(Yx r)) /\
(forall bw,Yj last bs 32=panSem.Word bw ->Yd7 last bw) /\
Yl sys=Yl finish/\Yo z h/\YLI last finish/\
Yhc5 last bs/\YmA last msg/\YhcJ last finish/\
FLOOKUP(globals finish)(strlit "bal_accounts")=Some(ValWord dir) /\
(forall p,Yo last p ->YhcF finish bs p/\ w2n p<=w2n h) /\
(forall top,Yo finish top ->w2n h<=w2n top) /\
memaddrs finish=memaddrs z/\be finish=be z/\
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a).
 
Definition YhcU(mark:S)bs arr(packet:word 64)buf:=forall sys h,Yo mark h ->YhcJ mark sys ->YLI mark sys ->FLOOKUP(globals sys)(strlit "bal_accounts")=FLOOKUP(globals mark)(strlit "bal_accounts") ->
(forall top,Yo sys top ->w2n h<=w2n top) ->memaddrs sys=memaddrs mark ->be sys=be mark ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory mark a) ->forall ws item,YaC mark ws item ->
(exists pl registry regions,YhcH sys bs pl arr buf item registry regions) /\
YhcT sys bs arr buf item.
Definition YhcV(sys:S)bs arr buf:=forall ws item,YaC sys ws item ->
(exists pl registry regions,YhcH sys bs pl arr buf item registry regions) /\
YhcT sys bs arr buf item.
Definition YhcW(keys sys:S)bs arr:=YFj sys bs/\
forall buf,FLOOKUP(globals keys)YbC=Some(ValWord buf) ->YhcV sys bs arr buf.
Lemma YhcX(s t:S)bs arr buf:Yl t=Yl s ->YhcV s bs arr buf ->YhcV t bs arr buf.
Proof.
intros Frame Old ws item Live.
assert(L:YaC s ws item)by(change(YaC(Yl t)ws item)in Live;now rewrite Frame in Live).
destruct(Old ws item L)as(Weak&Trace).
split.
2:{ destruct Trace as(initial&last&en&z&finish&ret&pl0&rows&n&bo&tx&log&cell&dir&floor&packet&stop&msg&fence&first&hp0&outer&sources&X&world&h&Facts).
exists initial,last,en,z,finish,ret,pl0,rows,n,bo,tx,log,cell,dir,floor,packet,stop,msg,fence,first,hp0,outer,sources,X,world,h.
cbv zeta in Facts|- *.
now rewrite Frame. }
destruct Weak as(pl&registry&regions&last&origin&hp&packet&X&w&msg&Group&Data&Prefix&Buffer&Covered&Back&Floor&Grow).
exists pl,registry,regions,last,origin,hp,packet,X,w,msg.
refine(conj Group(conj Data(conj Prefix(conj Buffer(conj Covered(conj(YEJ last s t Back(YDg s t Frame))(conj _ _))))))).
- change(YhcF(Yl t)bs hp);now rewrite Frame.
- intros h H;apply Grow;change(Yo(Yl t)h)in H;now rewrite Frame in H.
Qed.
Lemma YhcY(s t u v:S)bs arr:Yl t=Yl s ->FLOOKUP(globals v)YbC=FLOOKUP(globals u)YbC ->YhcW u s bs arr ->YhcW v t bs arr.
Proof.
intros F K(Header&A);split;[exact(Yhc8 s t bs F Header)|].
intros buf Name;rewrite K in Name;exact(YhcX s t bs arr buf F(A buf Name)).
Qed.
End Q2G.
Module Qc8k.
Import Q8p.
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
Import QbA QbP QeE QY QT Qag QU QZ QdA QQ Qvv Qai QJ Qac QUt QN Qaq Qas QG Qkm Qc29 QaD0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhcZ(s:S) (bs arr packet:word 64) (extra:word 64->N->Prop) :=exists z h rows peers oldOwn oldTx,Yl s=Yl z/\
YhE z h oldOwn bs oldTx arr rows peers/\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96/\
(forall b k,extra b k ->oldOwn b k) /\
Yhbo z bs arr/\(forall later:word 64,w2n h<=w2n later ->YtO z h bs later rows peers).
End Qc8k.
Module Qvm.
Import Q8p.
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
Import QcI QfM Qxf QbNb QY QU QdA QQ Qvv Qai QJ Qac QUt Qc8k QN Qas QG QaD0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YxS(bs:word 64)item b len:=YZ item b len/\w2n bs<w2n b+len.
Definition Yhca(s:S)bs arr packet:=exists ws item,YaC s ws item/\YhcZ s bs arr packet(YxS bs item).
Lemma Yhcb(s z:S)h rows peers oldOwn oldTx ws item bs pl arr msg packet:Yl s=Yl z ->YaC s ws item ->Yks pl bs msg item ->YhE z h oldOwn bs oldTx arr rows peers ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->oldOwn packet 96 ->
(forall b k,YdF msg item b k ->oldOwn b k) ->
(Yhbo z bs arr/\(forall later:word 64,w2n h<=w2n later ->YtO z h bs later rows peers)) ->Yhca s bs arr packet.
Proof.
intros Frame Live Loc Top Prefix Packet More Prior.
exists ws,item;split;[exact Live|].
exists z,h,rows,peers,oldOwn,oldTx.
refine(conj Frame(conj Top(conj Prefix(conj Packet(conj _ Prior))))).
intros b k(Seg&High);apply More;split;[exact Seg|].
destruct(Loc b k Seg)as[(_&Small)|L];[lia|exact L].
Qed.
End Qvm.
Module QN5.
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
Import Qaz Qca Qcq QeR QY Qan.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QRu Qd6 Ql7 QVJ QatG QwL QatB QBD Qm0 QWi Qfp Qdi QzZ QgM Q6Y Qdn QdB Qiv Qoh Qf7 QrD QdW Qnp QcI.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma Yhcc {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)b len:
(forall p n,YTz s hp tab size stride parts p n ->YV p n b len) ->Ynv s hp tab size stride parts(fun _ p=>records p) ->Ynv s hp tab size stride(Yeao parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdI s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yj s tab 80=Word(n2w cap) ->YvO parts tab stride ks ns ord cap ->YvO(Yeao parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
assert(Sep:forall c k,YtA tab ks ns ord cap stride c k ->YV b len c k).
{ intros c k S;destruct(Ceiling c k(ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap(conj Layout(conj End(conj Min(conj Installed(conj Apart S)))))))))))as[L|R];[now right|now left]. }
unfold YnJ;repeat split;apply Sep;unfold YtA;auto 6. }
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
 
Definition Yhcd(zones:YAx)p len:YAx:=fun ad k b n=>YwU(zones ad k)b n/\YV b n p len.
Definition Yhce {F}(s:state 64 F)hp dir p len:=forall ad k l data count cap,Yte s hp dir ad ->Yj s ad(Yv8 k)=Word l ->Yfg s l data count cap ->w2n data+cap*Yw9 k<=w2n Yz ->YV data(cap*Yw9 k)p len.
Lemma Yhcf(s:state 64 HostMemory.HostMemory)hp dir parts records zones p len ws item:YcM s hp dir parts records zones ->YKb s dir ->YaC s ws item ->YZ item p len ->Yhce s hp dir p len ->88<=w2n p ->24<=len ->w2n p+len<=w2n hp ->let more:=Yeao parts p len in
let rs:=Yte s hp dir in
let zs:=Yhcd zones p len in
YcM s hp dir more rs zs/\Ycx more rs zs p len/\
forall c k,Ycx parts records zones c k ->Ycx more rs zs c k.
Proof.
intros D(top&ps&vs&us&ix&Dir&_&_&Gap)Live Seg Buff Low Size End more rs zs.
assert(top=hp)by(pose proof(proj1 D)as H;pose proof(proj1 Dir)as T;unfold Yo in H,T;rewrite H in T;now injection T).
subst top.
assert(Away:forall c k,Yen s hp dir parts rs zones c k ->YV c k p len).
{ intros c k J;exact(Gap ws item Live c k(or_introl(YG6 _ _ _ _ _ _ _ _ _ _ Dir J))p len Seg). }
destruct(YK3 _ _ _ _ _ _ D)as(H&Name&Base&Bounds&Index&Lists).
split.
- refine(conj H(conj Name(conj Base(conj _(conj _ _))))).
+intros c k[J|(-> & ->)];[exact(Bounds c k J)|lia].
+exact(Yhcc s hp dir 20 24 parts rs p len(fun c k J=>Away c k(or_introl J))Index).
+destruct Lists as[At Rc Cov Sep Pair Fit];constructor.
*intros ad A k;destruct(At ad A k)as(l&data&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&Hd&Buf).
exists l,data,n,cap;do 8(split;[assumption|]);split.
-- exists l,24;split;[split;[exact Hd|apply Away;right;right;exists ad,k;auto]|lia].
-- exists data,(cap*Yw9 k);split;[split;[exact Buf|exact(Buff ad k l data n cap A Slot W Span)]|lia].
*intros ad A;destruct(Rc ad A)as(c&n&J&B);exists c,n;split;[now left|exact B].
*intros ad k c n A((b&m&J&L&U) &_).
destruct(Cov ad k b m A J)as(q&r&Old&Q&R);exists q,r;split;[now left|lia].
*intros ad peer k c n A B((b&m&J&L&U) &_).
specialize(Sep ad peer k b m A B J);unfold YV in*;lia.
*intros ad peer k j A B Diff c n q r((b&m&J&L&U) &_) ((v&t&V&X&Y) &_).
specialize(Pair ad peer k j A B Diff b m v t J V);unfold YV in*;lia.
*intros ad k c n A((b&m&J&L&U) &_);specialize(Fit ad k b m A J);lia.
- split.
+split;[exists p,len;split;[right;auto|lia]|split].
*intros ad A;apply Away;right;left;auto.
*intros ad k c n A(_&Clear);exact Clear.
+intros c n((b&m&J&L&U) &Ad&Zone);split;[exists b,m;split;[now left|lia]|split].
*intros ad A;exact(Ad ad(A _ _ _ D)).
*intros ad k q r A((v&t&V&X&Y) &_).
specialize(Zone ad k v t(A _ _ _ D)V);unfold YV in*;lia.
Qed.
End QN5.
Module QHB.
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
Import Qdh QdW Qaq Qae QN5 QrD Qjs QQ Qf7 Qad Qzn QN Qoh.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition YQY {F}(s:state 64 F)dir p len:=exists hp ps rs zs,YcM s hp dir ps rs zs/\
forall ad k b n,rs ad ->zs ad k b n ->YV b n p len.
Lemma Yhcg {F}(s t:state 64 F)dir p len hp top parts records zones:YQY s dir p len ->YcM s hp dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n,Yen s hp dir parts records zones b n ->forall a,YB b n a ->memory t a=memory s a) ->YQY t dir p len.
Proof.
intros(h&ps&rs&zs&D&Gap)Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold Yo in P,Q;rewrite Q in P;injection P as<-.
exists top,ps,(Yte s hp dir),zs;split.
- refine(Yps s t hp top dir ps ps _ zs(YK3 s hp dir ps rs zs D)M Dom Byte H G(or_introl eq_refl)Tab _).
intros b n R;exact(Keep b n(YG6 s hp dir ps parts records zs zones b n Dir R)).
- intros ad k b n A;exact(Gap ad k b n(A _ _ _ D)).
Qed.
Lemma Yhch {F}(s:state 64 F)dir p len:YQY s dir p len ->forall h,Yo s h ->Yhce s h dir p len.
Proof.
intros(hp&ps&rs&zs&D&Gap)h H ad k l data count cap A Slot(Base&_&Size)End.
pose proof(proj1 D)as P;unfold Yo in P,H;rewrite H in P;injection P as<-.
pose proof(A _ _ _ D)as R.
destruct D as(_&_&_&_&_& [Lists _ _ _ _ _]).
destruct(Lists ad R k)as(q&d&m&c&S& (B&_&C) &_&_&Width&_&_&Bound&_&b&n&Z&Low&High).
rewrite Slot in S;injection S as<-.
rewrite Base in B;injection B as<-.
rewrite Size in C;injection C as E.
assert(c=cap).
{ pose proof(w2n_lt Yz);rewrite !N.mod_small in E by nia;lia. }
subst c;specialize(Gap ad k b n R Z);unfold YV in*;lia.
Qed.
End QHB.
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
Import alignment.
Import Qdh QcI QbP QdW Qj7 Qb9 Qac QkB QN Qaq Qas Qae Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qpp QOT QOl Qd8 QbA QcF.
Import Qnp QHB QN5 QrD Qjs QQ QfM.
 
Definition Yhci(s:S)dir:=exists hp ps rs zs,YcM s hp dir ps rs zs/\
forall w q,YaC s w q ->forall c k,YZ q c k ->forall ad j b n,rs ad ->zs ad j b n ->YV b n c k.
Lemma Yhcj(s:S)dir ws item:Yhci s dir ->YaC s ws item ->forall p k,YZ item p k ->forall h,Yo s h ->Yhce s h dir p k.
Proof.
intros(hp&ps&rs&zs&D&Gap)Live p k Seg.
apply Yhch;exists hp,ps,rs,zs;exact(conj D(Gap ws item Live p k Seg)).
Qed.
Theorem Yhck(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YW2 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->Yhci s dir.
Proof.
intros(_&ws&item&W&Data&Peer&_&_&hp&parts&records&zones&old&fresh&index&H&Dir&_&_&_&_&_&Name&_&Start&Ready&_&_&_&Floor&_&_&
(_&_&Protect) &_)Keys Low Above.
exists hp,parts,records,zones;split;[exact Dir|].
intros w q Live c k Seg ad j b bytes R Z.
pose proof(Yhc3 s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High].
- right;pose proof(proj2(proj2 Floor)ad j b bytes R Z);lia.
- exact(proj2(proj2(Protect c k(conj Seg High)))ad j b bytes R Z).
Qed.
Lemma Yhcl(s t:S)dir:Yl t=Yl s ->Yhci s dir ->Yhci t dir.
Proof.
intros E(h&ps&rs&zs&Dir&Gap).
exists h,ps,rs,zs;split;[exact(Yuc s t h dir ps rs zs E Dir)|].
intros w q Live;apply(Gap w q);change(YaC(Yl s)w q);now rewrite<-E.
Qed.
Lemma Yhcm(s t:S)dir hp top parts records zones ws item:Yhci s dir ->YaC s ws item ->YaC t ws item ->YcM s hp dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n,Yen s hp dir parts records zones b n ->forall a,YB b n a ->memory t a=memory s a) ->Yhci t dir.
Proof.
intros(h&ps&rs&zs&D&Gap)Before After Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold Yo in P,Q;rewrite Q in P;injection P as<-.
exists top,ps,(Yte s hp dir),zs;split.
- refine(Yps s t hp top dir ps ps _ zs(YK3 s hp dir ps rs zs D)M Dom Byte H G(or_introl eq_refl)Tab _).
intros b n R;exact(Keep b n(YG6 s hp dir ps parts records zs zones b n Dir R)).
- intros w q Live c k Seg ad j b n A.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(Gap ws item Before c k Seg ad j b n(A _ _ _ D)).
Qed.
End QLD.
Module Qqw.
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
Import Qdh QcI QbP QdW Qj7 Qb9 Qac QkB QN Qaq Qas Qae Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qpp QOT QOl Qd8 QbA QcF.
Import Qnp QHB QN5 QrD Qjs QQ QfM.
Import QLD Qac.
Definition YlM(s:S)dir:=YKb s dir/\Yhci s dir.
Lemma Yhcn(s t:S)dir:Yl t=Yl s ->YlM s dir ->YlM t dir.
Proof.
intros E(L&Z);exact(conj(layout_same s t dir E L)(Yhcl s t dir E Z)).
Qed.
Definition YiK(bs buf:word 64)item:=forall p k,YZ item p k ->w2n p+k<=w2n bs \/w2n buf+64<=w2n p.
Lemma Yhco(s:S)ws bs pl msg X item buf:w2n buf+64<=w2n msg+176 ->Yg9 s ws bs pl msg X item ->YiK bs buf item.
Proof.
intros Low(_&_&_&_&_&_&Loc&_)p k Seg.
destruct(Loc p k Seg)as[(_&Small)|High];[now left|right;lia].
Qed.
End Qqw.
Module Qc8l.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaus Qfn QaX QaK Qbr QiV Qar Qbo Qc0 QbF QaA QtD QbP QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.
Import Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI Qev QBn QE4 QOl QOT Qxf Qpp QK9 QboG Qep.
Lemma Yhcp {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X(extra:word 64->N->Prop):Yl t=Yl s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun h a b c=>YlE X s dir packet h a b c/\forall p k,extra p k ->Ycx a b c p k) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun h a b c=>YlE X t dir packet h a b c/\forall p k,extra p k ->Ycx a b c p k).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) & ((origin&registry&regions&Before&Accounts&Private) &ix&Named&Width60&Live&Guard) &Protected) &IX)].
assert(Move:forall h reg rs,Yc1 s h reg rs ->Yc1 t h reg rs).
{ intros h reg rs G;eapply YkI;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
assert(After:YlE X t dir packet hp parts records zones).
{ split.
- exists origin,registry,regions;split;[exact(YpB X origin s t hp registry regions packet Frame Before)|split;[change(Yjp(Yl t)hp dir registry regions X);rewrite Frame;exact Accounts|exact Private]].
- exists ix;split;[change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx ix)));rewrite Frame;exact Named|split;[exact Width60|split;[change(YaB(Yl t)hp ix);rewrite Frame;exact Live|exact Guard]]]. }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YAN _ _ _ _ _ _) /\ _=>split;[|exact(conj After Protected)]end.
all:try match goal with|- _/\ YAN _ _ _ _ _ _=>split;[exact Packet|eapply Yeb8;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yuc s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
Lemma protected_frame {F}(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:Yl t=Yl s ->YW2 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->YW2 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros E(L&w&item&W&Data&Peer&Rt&Reg).
split;[exact L|exists w,item;split;[exact W|split;[exact(YO9 s t w bs pl msg X item L E Data)|]]].
split.
- intros p k High;destruct(Peer p k High)as(A&B);split.
+intros q l J;apply(A q l);change(Yvq(Yl t)sources q l)in J;rewrite E in J;exact J.
+intros h ix Pt Name R.
change(Yo(Yl t)h)in Pt.
change(FLOOKUP(globals(Yl t))(Yag false)=Some(ValWord(Yx ix)))in Name.
change(YaB(Yl t)h ix)in R;rewrite E in Pt,Name,R.
exact(B h ix Pt Name R).
- split;[exact(YuU s t bs tx msg fence first _ E Rt)|].
exact(Yhcp s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X(YdF msg item)E Reg).
Qed.
End Qc8l.
Module Qc8m.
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
Import QaA QpA Qb3 QbP Qar QgV Qep Qhz QY QT Qag QU QbF QfG Qx2 QCs QDs Qc47 Qc48 QQ Qab QdB QJ Qb6A QBn QjH Qb6X Qay3 Qaa QHb Qaq Qas QG Qb6k Qc42 Qc46 QaQ Qae Qbq Qaxk Qad.
Import alignment.
Import panLang.
Open Scope N_scope.
 
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation YVz:= (Yi guestFn_remove_storage_write).
Theorem Yhcq {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X(extra:word 64->N->Prop) (wanted:word 64->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>YlE X u dir packet h a b c/\
forall p l,extra p l ->Ycx a b c p l)in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yxa s ->
(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Tables s ->named_storage_index_covered s X ->YbA s msg ->Yjy s bs tx msg owns X ->
(forall h ix,Yo s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->forall b n,YZ ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n/\YB b n a) ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->Yb6 20 X key ->Yb6 32 X slot ->
(exists outer,Yj s tx 32=Word outer/\Yh6 s outer key) ->evaluate(Yxa,s)=(Some(panSem.Return ret),t) ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\
(Tables t/\YbA t msg) /\YmQ s t tx wanted.
Proof.
intros owns Tables M Base At Bound EntryTables Coverage Stable Cover Ic Wc Ad Sl Id V Shape(Fit&Q) (_&Qs)KeyOwned Run.
pose proof(Yeg s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_&hp&parts0&records0&zones0&old0&fresh0&index0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_) &_) &_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeO5 X origin s t hp src R packet dir key slot idx nv ret Before AI Ms Ad Sl Id V Shape Q Fit Qs Run)as(top&rows' &R' &Grow&_&_&After&_).
assert(Words:forall b n a,X b n ->YB b n a ->memory t a=memory s a)by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_&_&_&_&_&H&_);pose proof(proj2 After)as(_&_&_&_&_&P&Al&Lim).
assert(Span:w2n hp<=w2n top<=w2n Yz)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof ProofBatch0112.Qc47.add_keys as All;apply List.forallb_forall with(x:=k)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yar _ _ Closed(Yxa,s)(proj1 Ms)AtKey _ _ Run). }
destruct ProofBatch0112.Qc47.storage_add_keeps_true_index as(Checked&AtTrue).
assert(TrueName:=Yar _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split.
{ intros a b A B;unfold Yo in A,B,H,P;rewrite H in A;rewrite P in B.
injection A as<-;injection B as<-;lia. }
split;[intros[];[exact TrueName|apply Names;cbn;tauto]|].
split;[split|split].
- refine(Yez1 s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh(((other&registry&regions&Before2&AI2&Sites) &st&Named&Width60&CI) &Protect)Dir B T Group Sep.
destruct KeyOwned as(outer&SlotField&Indexed).
set(spec:=Build_record_table 32 20 24 8).
destruct(Ybn s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs&peer&ys&Eq& (_&Field) &Width&Stride).
change(Yj s tx 32=Word(Yx peer))in Field;rewrite SlotField in Field;injection Field as ->.
assert(Member:List.In peer fresh)by(rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group peer(in_or_app _ _ _(or_intror Member))))as Ready.
destruct(YeIS s hp peer key Ready Indexed)as(_&Read).
change(Yau peer=20)in Width;rewrite Width in Read.
assert(Qc:forall a,Ycz key 20 a ->exists b n,parts b n/\YB b n a).
{ intros a A;destruct(Read a A)as(b&k&Seg&Cell);destruct(Sep peer(in_or_app _ _ _(or_intror Member))b k Seg)as((p&len&Known&Low&High) &_).
exists p,len;split;[exact Known|unfold YB in*;lia]. }
destruct(YezL X initial other s t hp registry regions packet dir key slot idx nv ret parts records zones M Base At Before2 AI2 Dir Ad Sl Id V Shape Fit Q Qc Qs
Sites Run)as(h&more&rs&zs&reg' &owners' &Le&Step&End&Sep' &Live&Owner).
pose proof(proj1 End)as Ph;unfold Yo in Ph,P;rewrite P in Ph;injection Ph as<-.
exists more,rs,zs;split;[exact Step|split;[exact End|split;[split;[exists other,owners',reg';auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(YhUl s t hp top parts records zones more rs zs st X CI(Coverage hp st H Named(proj1 CI))Step(proj1 Span)D Byte Words)]]]|]]].
intros p l J;exact(YXC _ _ _ _ _ _ _ _ _(Protect p l J)(Bound hp H p l J)Step).
- exact(Yeyh s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(Yeyg s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
Theorem Yhcr {F}(initial scan s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X(extra:word 64->N->Prop) (wanted:word 64->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>YlE X u dir packet h a b c/\
forall p l,extra p l ->Ycx a b c p l)in
mapped initial ->reached QG.entry_call initial YbJ scan ->reached YbJ scan YVz s ->
(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Tables s ->named_storage_index_covered s X ->YbA s msg ->Yjy s bs tx msg owns X ->
(forall h ix,Yo s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->forall b n,YZ ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n/\YB b n a) ->evaluate(YVz,s)=(Some(panSem.Return ret),t) ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\
(Tables t/\YbA t msg) /\YmQ s t tx wanted.
Proof.
intros owns Tables M Root At Bound EntryTables Coverage Stable Cover Ic Wc Run.
destruct(YePH initial scan s(proj1 M)Root At)as(caller&key&slot&idx&_&_&_&Ad&Sl&Id&_).
pose proof(Yeg s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_&hp&parts0&records0&zones0&old0&fresh0&index0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_) &_) &_).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Ms.
destruct(YeNw X origin s t hp src R packet dir key slot idx ret Before AI Ms Ad Sl Id Run)as(After&_).
assert(Words:forall b n a,X b n ->YB b n a ->memory t a=memory s a)by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_&_&_&_&_&H&_);pose proof(proj2 After)as(_&_&_&_&_&P&Al&Lim).
assert(Span:w2n hp<=w2n hp<=w2n Yz)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof ProofBatch0112.Qc48.removal_keys as All;apply List.forallb_forall with(x:=k)in All;[|cbn[List.In]in In|- *;clear -In;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yar _ _ Closed(YVz,s)(proj1 Ms)AtKey _ _ Run). }
destruct ProofBatch0112.Qc48.storage_remove_keeps_true_index as(Checked&AtTrue).
assert(TrueName:=Yar _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split.
{ intros a b A B;unfold Yo in A,B,H,P;rewrite H in A;rewrite P in B.
injection A as<-;injection B as<-;lia. }
split;[intros[];[exact TrueName|apply Names;cbn;tauto]|].
split;[split|split].
- refine(Yez1 s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh(((other&registry&regions&Before2&AI2&Sites) &st&Named&Width60&CI) &Protect)Dir B T Group Sep.
destruct(YhUj X other s t hp registry regions packet dir parts records zones key slot idx ret Before2 AI2 Sites Dir Ms Ad Sl Id(Names(strlit "bal_accounts")ltac:(cbn;tauto))Run)as(End&Live&Owner).
exists parts,records,zones;split;[apply Y26|split;[exact End|split;[split;[exists other,registry,regions;auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(YhUl s t hp hp parts records zones parts records zones st X CI(Coverage hp st H Named(proj1 CI)) (Y26 _ _ _ _) (N.le_refl _)D Byte Words)]]]|exact Protect]]].
- exact(Yeyh s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(Yeyg s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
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
Import Ast.
Import lemmas.
Import QaA Qpp Qxf Q7K QbP Qar Qep QbF QboG Qyz QBn QjH QaR Qaq Qas Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QOl Qfo QRu QWM Qcj Qvx Qkm QCs QaI QsT.
Lemma Yhcs {F}(s t:state 64 F)bs tx msg fence first buf arr owns X extra:Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns ->Y7 s bs tx msg fence first extra ->Ydn s bs tx buf arr msg owns X ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) ->memaddrs t=memaddrs s ->be t=be s ->Yb9 X s t ->Y7 t bs tx msg fence first extra.
Proof.
intros R T Ex(_&_&_&_&Cover)Grow D B Keep.
pose proof R as(h&_&_&_&H&_&_&_&_&_&_&_&Bs&Ts&_).
destruct T as(p&_&_&_&P&A&Cap&_&_&_&_&_&Bt&Tt&_).
pose proof(YM6 s bs tx msg fence first owns(fun _ _=>False)extra(Yej s bs tx msg fence first(fun p k=>owns p k \/False)_ R ltac:(intros u k[J|[]];exact J))Ex)as Joint.
destruct(Yzp s bs tx msg fence first h _ Joint H)as(os&fs&ws&Bl&Tr&Warm&Gr&Recover).
refine(Yej t bs tx msg fence first extra _(Recover t p P A(conj(Grow _ _ H P)Cap)
(eq_trans Bt(eq_sym Bs))(eq_trans Tt(eq_sym Ts))D B _) (fun _ _ J=>or_intror(or_intror J))).
intros a C.
assert(G:Yc1 s h owns(List.app(List.app os fs)ws)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Rd&Sep).
split;[exact Rd|intros u k b n J;exact(Sep u k b n(or_introl J))]. }
destruct(Cover h os fs ws H Bl Tr Warm G a C)as(b&l&J&Within);exact(Keep b l a J Within).
Qed.
Lemma Yhct {F}(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u extra=>YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in
YW2 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->YkB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydn s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) ->memaddrs t=memaddrs s ->be t=be s ->Yb9 X s t ->
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->
(forall extra:word 64->N->Prop,(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s(fun h a b c=>YlE X s dir packet h a b c/\
forall p k,extra p k ->Ycx a b c p k) ->Reg t(fun h a b c=>YlE X t dir packet h a b c/\
forall p k,extra p k ->Ycx a b c p k)) ->YW2 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Reg(L&w&item&W&Data&Peer&Rt&C) (Initial&Cov&_)Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,Yo s h ->forall p l,YdF msg item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
split;[exact L|exists w,item;split;[exact W|split]].
- exact(Yh3M s t w bs pl msg tx buf arr owns X item Order L D B Keep Work Data).
- split;[|exact(conj(Yhcs s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)Rt Work Grow D B Keep)Next)].
destruct Initial as(_&hp&parts&records&zones&old&fresh&ix&H&_&_&_&_&_&_&Nm&_&_&Ready&_&_&_&_&_&_& (_&_&st&Nx&_&Rst&_) &_).
intros p k High;destruct(Peer p k High)as(Away&Accounts);split.
+intros q l[I|(top&r&P&N0&R&S)];[exact(Away q l(or_introl I))|].
rewrite Name,Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YFX s t hp top st r(YaQ s hp st Rst)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;apply Away;right;exists hp,st;auto.
+intros top r P N0 R;rewrite Name,Nm in N0;injection N0 as Eq.
destruct Work as(_&_&_&Index&_).
assert(r=ix)by(apply(YFX s t hp top ix r(YaQ s hp ix Ready)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(Accounts hp ix H Nm Ready).
Qed.
End Qc8n.
Module Qc8o.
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
Import QaA Qxf QOl Qc8n QbP Qar Qep QbF Qyz QBn QjH Qvx Qkm Qae.
Open Scope N_scope.
Definition Yhcu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=forall mid sources,YW2 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->YW2 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Lemma Yhcv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u(extra:word 64->N->Prop)=>YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>YlE X u dir packet h a b c/\
forall p k,extra p k ->Ycx a b c p k)in
YkB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydn s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->memaddrs t=memaddrs s ->be t=be s ->Yb9 X s t ->
(forall extra:word 64->N->Prop,(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s extra ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\
Reg t extra) ->Yhcu s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources Payload.
pose proof Payload as(_&ws&item&_&_&_&Rt&C).
assert(Bounds:forall h,Yo s h ->forall p l,YdF msg item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow&Name&_).
exact(Yhct mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources
Payload Loop Work Order Grow D B Kept Name(fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End Qc8o.
Module Qc8p.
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
Import QaA Qc8m Qc8o QbP Qar Qjw Qaxh QgV QY QT Qag QU QbF QfG Qx2 Qb69 QDs Qc47 Qc48 Qc49 Qyz Qbnq QQ QdB Qaf QJ Qac Qew Qay3 Qaa QN QG Qvx Qaxi Qaxw Qkm Qc4A QbpJ Qc4C Qc4B QwU Qc4D QlZ.
Import alignment.
Import panLang.
Open Scope N_scope.
Theorem Yhcw {F}(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->Yb9 X u v ->Tables X u ->Tables X v ->Ydn u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->Yhcu u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbJ scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->YfA owns lo bs arr buf a) ->
(forall inner x s X key slot,reached YbJ scan Ygm inner ->Inv inner ->reached Ygm inner Yit x ->Inv x ->reached Yit x(Yi guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Ydn s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Yb6 32 X slot) ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yh(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbJ scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynq s tx a) ->Inv t) ->evaluate(YbJ,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(Y3m u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yzv u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YnT u v msg E Sep).
- exact(conj(Yvr baseline u v tx wanted Obs(YHf u v tx wanted E))(YDG scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yl(Yl u)=Yl u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached YbJ scan Ygm inner ->Inv(Yl inner) ->YFD Ygm inner Inv Ygm).
{ intros inner Inner StartInner.
destruct(Frames(Yl inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh4Y initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(Yn _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(YhUv inner Inv(YP _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(Yn _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(Yn _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yl s)s(eq_sym(Id s))Pin)as Live.
unfold Ywh,YeNx in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh4X scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct Qaxw.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhUs initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qaxi.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YePB initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhUt initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhUq s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yj s tx 32=Word outer/\Yh6 s outer key)by(exists outer;auto).
destruct(YhUo initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(Yn _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc47.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yar _ _ Checked(_,s)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yhcu s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yhcv s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhcq initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(Yn _ _ _ _ _ _ Root R)Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvr baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIs scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhUp initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc48.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yar _ _ Checked(_,s)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yhcu s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yhcv s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhcr initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvr baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIs scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl last)last(eq_sym(Id last))).
exact(YhUr initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.
End Qc8p.
Module Qc8q.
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
Import QaA Qbd Qc3w Qar QA8 QgV QY QU QbF QZ QgT QfG Qx2 Qc3x Qc4G Qyz Qbnq Qd6 QQ QJ Qb9 QHb QaR QN Qaq Qas QG Qvx Qc4F Qkm Qu4 QsT QwU QaQ Qae Qbq QeQ Qcp QyD.
Open Scope N_scope.
Import alignment.
Import panLang.
Lemma Yhcx {F}(s t:state 64 F)bs tx msg fence first owns X:Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns ->Yjy s bs tx msg owns X ->Yb9 X s t ->memaddrs t=memaddrs s ->be t=be s ->YcG s bs ->YcG t bs.
Proof.
intros(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&Block&Tx&Warm&Group&_)
(top&os2&fs2&ws2&Top&_&_&_&_&_&_&_&_&_&Block2&_&_&Group2&_)Cover Keep Dom Byte R.
assert(Frame:forall a,Yh8 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Tx Warm Group a C)as(p&k&A&S);exact(Keep p k a A S). }
destruct R as(h&item&P0& (D&Cell) &R&W).
unfold Yo in H,P0;rewrite H in P0;injection P0 as<-.
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ _ Block In)as(pre&q&post&ListEq&Sq&_).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready&Apart).
assert(E:item=q).
{ apply(Ya8 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaF record_offset]in Q;congruence. }
subst item.
assert(Slot:Yj t bs 72=Word(Yx q)).
{ unfold Yj;rewrite Frame;[exact Cell|left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Rt:YaP t hp q).
{ apply(Yeq s t hp q R Dom Byte).
intros b len x Seg C;apply Frame;right;right;right;exists q,b,len;auto. }
destruct(Ybn t bs _ _ _ Block2 In)as(xs&q2&ys&Eq& (_&V) &_).
assert(J:List.In q2((os2++fs2)++ws2))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group2 q2 J))as Ready2.
assert(q=q2)by(apply(Ya8 t hp top q q2(proj1 Rt)Ready2);cbn[YaF record_offset]in V;congruence).
subst q2;exists top,q;split;[exact Top|split;[split;[now rewrite Dom|exact Slot]|exact(conj(conj Ready2(proj2 Rt))W)]].
Qed.
End Qc8q.
Module Qc8r.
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
Import QaA QTT QHn Qc8l QOl Qc8p Qc3w Qar QA8 QgV QT QU QbF QZ QIM QfG Qx2 Qc3x Qyz Qbnq QQ QmA Qc4T QJ QjH QN Qaq QG Qc4p Qaz Qvx Qc4F QyD Qu4 QsT QwU Qc4W QsS.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Qc8q QgT.
Theorem Yhcy(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N):let Carry:=fun X u=>YhN u hp sources X/\YlX u bs bo buf(Ydp sources) /\YVU u bs tx sources/\(Yby scan msg ->YmA u msg) /\YW2 scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbJ scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yh(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbJ scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynq s tx a) ->Inv t) ->evaluate(YbJ,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(Yhcw initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R&P&St&Hdr&Payload&Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YS3 u v hp sources X E R)|split;[exact(YWd u v bs bo buf _ E P)|split;[exact(YhVq u v bs tx sources E St)|]]].
split;[intro Seed;exact(Yh5r u v msg E(Hdr Seed))|split;[exact(protected_frame scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources E Payload)|split;[intro I;exact(Ynp u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YMe u v bs tx buf arr E Q)|split;[exact(YpT u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P&St&Hdr&Payload&Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgJJ u v hp sources X R D B W)|split].
+refine(YhUe u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+split;[exact(YhVp u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)|].
split;[intro Seed;exact(Yh5u u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(Effect scan sources Payload)|]].
split;[intro I;exact(Yhcx u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhVG u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yf1h u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhVF u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YB in G.
rewrite(W _ _ y Prefix ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YB;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhUz initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
End Qc8r.
Module Qc8s.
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
Import QaA Qbd QbP Qxz QeE Qar QY QT QU Qbnw QbF Qan QZ QgT QfG QboE QboG Qbnq QLz Qarr Qai Qbs QJ Qb9 QBn QeJ QjH Qaa QHb QaR QOS Qaq Qas QG Qvx Qkm Qbo9 QaQ Qae Qbq.
Open Scope N_scope.
Import panLang.
Local Abbreviation index_body:= (Yi guestFn_idx_start_storage).
 
Theorem Yhcz input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X scope:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys index_body en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YdP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X en dir packet) ->Ydn en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->YbA en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n/\YB b n a) ->
(forall h,Yo en h ->w2n bo+72<=w2n h) ->
(forall hp st,Yo en hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx st)) ->YaB en hp st ->w2n bs<=w2n(Yx st)) ->Ysv en bs ->
(forall h st,Yo en h ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx st)) ->YaB en h st ->forall b len,YZ st b len ->X b len) ->
(forall addr,Ya en(strlit "addr")addr ->Ynq en tx addr) ->YVJ start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Y7 t bs tx msg fence first owns ->YcG en bs ->YcG t bs.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Sites Run Cut End Index.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YVg en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,YFa bs r b n ->YV b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(Yeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybn en bs _ _ YaF Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yj en bs 72=Word(Yx q))in Field.
assert(q=r)by(apply(Ya8 en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YV in*;lia. }
pose proof(Yeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Index as(h0&old&Ph& (_&Field) &Link&_).
unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
assert(old=r)by(apply(Ya8 en hp hp old r(proj1 Link)(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence).
subst old.
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en(YRV true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynq g tx addr ->evaluate(YRV true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(Yh1f input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(Yn _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Suffix u h(Yn _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhH true)pre ->Tables pre ->Yo pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YV b n buf 64) /\YEb pre h buf Z/\Y7 pre bs tx msg fence first owns/\Yjy pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z&B&Diff0&LiveZ&C&Rest);exists Z;exact(conj B(conj Diff0(conj LiveZ(conj(proj1 Tb)C)))). }
specialize(Room hp H).
destruct(Yh24 input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret D Sys At U Pair Ret Link RowLow Room ltac:(lia)H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia)SepBuf CacheSites ltac:(lia)ltac:(lia)ltac:(lia)Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)as(h&q&P&_&_&Eq&Loc&Lq&Rq&Choice).
pose proof(proj1(proj2 Rq))as Slot.
exists h,q;split;[exact P|split;[exact Slot|split;[exact Lq|]]].
destruct End as(h2&os2&fs2&ws2&H2&_&_&_&_&_&_&_&_&_&Block&_&_&GroupT&_).
destruct(Ybn t bs _ _ YaF Block ltac:(apply in_or_app;right;left;reflexivity))as(xs&q2&ys&E& (_&V) &Width&_).
assert(J:List.In q2((os2++fs2)++ws2))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=q2)by(apply(Ya8 t h h2 q q2(proj1 Lq)(proj1(proj1 GroupT q2 J)));pose proof(proj2 Slot);cbn[YaF record_offset]in V;congruence).
subst q2;exact Width.
Qed.
End Qc8s.
Module Qc8t.
Import Qbok Qb7A Q8G QU QHn QTT QmA Qard Qc3x Qbnq QA8 Qc3w QwU Qr7 Qaj QeE Qav Qai Qyz Qc49.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qa7 QWw Qay3 Qfj QvJ Qag Qkm Qxz Q7c QG.
Import QbF QaA QHb ProtectedGlobal Qab QZ QL8 Qb6A QeJ Qb69 Qx2 QfG Qb6C QiG Qjs.
Import panLang.
Import QaP Q6b QjO Qb6D QDs Qb6E Qb6J Qb6I Q0j Qpr Qaxm Qaxk QpA QrI Qaxj QQe QXC QdB Qb3 QiG QG Qep QBG Qc44 QjH Qaxi Qaxh Qjw Qew Qb69 Qx2 QfG Qb6A QWw QgV Qar Qhz QeJ QHb QZa QawC QawK Qc45 Qvx Qc4A Qc4G QboG QaV Qb7A.
Local Example directory_tail_index_entry:FLOOKUP Yh(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QsT Qxm Qbni Qc4F Qu4 Qc4H QaR QjH.
 
Import Qc4S Qc4U Qc4W Qc4V QIM Qc4T QsS Qaz Qkm QboF QyD Qaxn QboE QgF Qn0 QboC.
 
Import Qc4p Qc4q Qc8r QOl Qc8s QgT.
Theorem Yhd0 input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YbJ scan ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\YVU u bs tx sources/\(Yby scan msg ->YmA u msg) /\YW2 scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in
FLOOKUP(globals sys)YbC=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
(forall s X,reached YbJ scan(Yi guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Ydn s bs tx buf arr msg owns X ->YW2 scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->Ynq s tx addr) ->YVJ start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(Yvq s sources) /\
forall t v,evaluate(Yi guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(YgY s t X)t ->Ydn t bs tx buf arr msg owns(YgY s t X) ->YhN t hp0 sources(YgY s t X) ->YW2 scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgY s t X)sources) ->evaluate(YbJ,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(Yhcy start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G&St&Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)YbC=Some(ValWord buf))by(rewrite(YVW sys s _(YP _ _(proj1 M)_ _ Sys)(Yn _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yo s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(YaO _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(Yeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh2H s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs/\len=Yc6(YE bs)arr).
set(extra:=fun b len=>(Ydp sources b len \/YQg bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaR s bs)(block_rows++[YaF])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybd s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaB s hu r).
{ pose proof(proj2(Yeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yo in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yhx s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yo s hp ->Yor s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->YaB s hp ix ->
(forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\
(forall b len,extra b len ->YV b len buf 64) /\Yaw extra r/\Yaw extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yo in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya8 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yj s bs 72=Word(Yx r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yc6;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yc6;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(YRp s hu ix Ready c w Sg)as Up;left;unfold Yc6;lia. }
destruct(Yh2J input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(Yvq s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgJK s t hp0 sources X(YgY s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh28 t bs bo buf extra(Ydp sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh2F s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YB,Yc6;lia. }
assert(WyT:forall y:word 64,YB(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YB in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YB;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YB tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Yb9(YQg bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YVg t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YgY s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaR t bs)block_rows os0).
{ apply(Y33 s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh2D);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybd t hpt r).
{ intros r I;apply(Yh2E s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:YeZ t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YsJ t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya8 t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yj t bs 72=Word(Yx r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(StT:YVU t bs tx sources).
{ refine(YhVo s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:Yby scan msg ->YmA t msg).
{ intro Seed.
refine(Yh3B s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh5t s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcG bentry bs ->YcG t bs).
{ intro InitialIndex.
pose proof(Yhcz input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(Yvq s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(YgY s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj StT(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(Yvr baseline s t tx wanted Obs Observed)(YIs scan s t _ _ tx Snap E Outer))).
Qed.
End Qc8t.
Module Qc8u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qfo Qpp Qxf Qboj Qbp7 Qbp6 QOl QgV Qag Qx2 Qyz QJ Qac QaR QN Qaq Qne Qkm Qck.
Open Scope N_scope.
Import Ast.
Local Opaque guestAst Yh.
 
Lemma Yhd1 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:YkB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->forall b len,X b len ->YV b len packet 96.
Proof.
intros((_&hp&parts&records&zones&old&fresh&index&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&registry&regions&Inv&_) &_)) &_) &_)b len J.
destruct Inv as((_&Sep&_) &_&_&_&_&Out&_).
exact(proj1(proj2(proj2(proj2(Sep b len J))))packet 96 Out).
Qed.
Definition Yhd2 {F}(mid s:state 64 F)bs pl tx msg fence first X:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
Yg9 s ws bs pl msg X item/\
Y7 s bs tx msg fence first(YdF msg item).
Import QsT.
Definition Yhd3(X:word 64->N->Prop)sources(p:word 64)k:=X p k/\forall q l,Ydp sources q l ->YV q l p k.
Lemma Yhd4 {F}(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YW2 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->Yhd2 mid s bs pl tx msg fence first(Yhd3 X sources).
Proof.
intros(L&ws&item&W&Data&Peer&Rt&_).
split;[exact L|exists ws,item;split;[exact W|split;[|exact Rt]]].
refine(YwI s ws bs pl msg X _ item Data _).
intros p k High J;split;[exact J|].
intros q l S;exact(proj1(Peer p k High)q l(or_introl S)).
Qed.
Lemma Yhd5 {F}(b mid s final:state 64 F)bs pl tx msg fence first X:code b=Yh ->reached YbB b YbJ mid ->evaluate(YbB,b)=(None,final) ->Yl final=Yl s ->Yhd2 mid s bs pl tx msg fence first X ->Yh45 final bs pl tx msg fence first X.
Proof.
intros C At Run E(L&ws&item&W&Data&Rt).
apply(Yh48 s final bs pl tx msg fence first X E).
split;[exact L|exists ws,item;split;[|exact(conj Data Rt)]].
rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)YbB b _ _ C
ltac:(vm_compute;reflexivity)At))in W.
rewrite<-(f_equal(@globals 64 F)E:globals final=globals s).
rewrite(Yar _ _(proj1 decoder_keeps_ws)(YbB,b)C
ltac:(vm_compute;reflexivity)_ _ Run);exact W.
Qed.
End Qc8u.
Module Qc8v.
Import Qqw QLD Qbp7 Qfo Qbp6 Qpp Qxf QZ Qkm Qbok Qb7A Qbnq QeE QU QHn QTT QmA Qvx QYk Qb7D Q8G Qb7B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import Qb67 Qc3W Qb72 QaI QaA QY Qar QbF QU QbN QgV QiA Qck QfJ QE3 Qaf SiteTracker Qew Qet Qak QZ Qau5 Qb66 Qbh QZa QJ.
Import alignment.
Import Qc3X Qx2 QfG Qb69 Qbnj QT7 Qatw Qatu Qxz QeE Qcz Qan Qai QaV Qfj.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Import Qc3Y Qc3Z.
Import panLang.
Import Qc3a QUK QcJ QfN Qag QTm Qx2 QZa QbA QaQ Qof Qeb Qbq QbQ QaW Qa9 QaO.
Local Abbreviation YUl:=(While outer_guard Ydk).
Import QB8 QMm QBG QOE Qb3 QaI Qas Qaq Qae QgJ.
Import Qc3s Qc3t Qc3v QyD QCs Qvx Qb69 QaR QjH.
 
Import Qard Qc3x Qbnq QA8 Qc3w QwU Qr7 Qaj QeE Qav Qai Qyz Qc49.
Import list.
Import pan_commonProps.
Import Qaz Qca Qcq QeR Qan Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import QT QU Qcq QaD QgU Qd6 QQ Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad Qbh Qa9 QcK Qdc QaW Qa3 Qa7 Qay3 Qfj QvJ Qag Qkm Qxz Q7c.
Import QbF QaA ProtectedGlobal Qab QZ QL8 Qb6C Qjs.
Import QaP Q6b QjO Qb6D QDs Qb6E Qb6J Qb6I Q0j Qpr Qaxm Qaxk QpA QrI Qaxj QQe QXC QdB Qb3 QiG QG Qep QBG Qc44 Qaxi Qaxh Qjw Qew Qb69 QfG Qb6A QWw QgV Qar Qhz QeJ QHb QZa QawC QawK Qc45 Qvx Qc4A Qc4G QboG QaV Qb7A Qxm Qbni Qc4F Qc4H QyD QboF QboC QaR QjH.
Import QIM Qc4V Qc4X Qc4U Qc4W QsS Qaz Qc4S Qyz Qx2 QwU Qu4 QsT.
Import QAM Qc4o Qard QA8 QNc Qbd Qbq Qb9 Qas QY.
 
Import Qc8A QOl QbpN QbpM QXU Qc8t Qne.
 
Import Qc4p Qc4r Qc30 Qt6 Qb90 QgT Qc8u Qnp Q4n QTT.
Theorem Yhd6 input ctxt s0 k out(sys:state 64 HostMemory.HostMemory)en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)hp0 outer sources(len0:N):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YPO u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydn u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\YbA u msg) /\YnH b u tx/\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnH x u tx/\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybm en ->reached Ybm en YbB b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/YgR pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)YbC=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->Yj2 b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ybm en ->FLOOKUP(globals sys)YbC=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n bo+72<=floor ->YwR b bs ->Yia b tx hp0 outer sources ->YhN b hp0 sources seed ->
(forall p k,Ydp sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->Yby b msg ->w2n msg+176<=w2n fence+len0 ->Ykc b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0(Ydp sources) ->Yh46 b fence ->(forall hp,Yo b hp ->w2n hp<=w2n fence+len0) ->
(wanted(pl+n2w 48)%w/\
Yh45 b bs pl tx msg fence first seed/\
forall(_:exists v,Yf8 sources v),Yhal b bs pl msg sources/\
forall mid,reached YbB b YbJ mid ->let Loop:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\Yj2 u bs tx buf arr) /\YbA u msg) /\YmQ b u tx wanted/\Ykd mid u tx in(forall s X,reached YbJ mid(Yi guestFn_idx_start_storage)s ->Done s ->YmA s msg ->Loop X s ->Ydn s bs tx buf arr msg owns X ->YW2 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->Ynq s tx addr) ->YVJ start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(Yvq s sources) /\
forall t v,evaluate(Yi guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(YgY s t X)t ->Ydn t bs tx buf arr msg owns(YgY s t X) ->YhN t hp0 sources(YgY s t X) ->YW2 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgY s t X)sources)) ->evaluate(YbB,b)=(None,final) ->
(exists Z,YkB final bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\
Yh45 final bs pl tx msg fence first(Yhd3 Z sources) /\
YhN final hp0 sources Z/\Yia final tx hp0 outer sources/\
Ydn final bs tx buf arr msg owns Z/\YVU final bs tx sources/\
YlX final bs bo buf(Ydp sources)) /\
(YcG b bs ->YcG final bs) /\Yoh b bs bo arr tx buf lo final/\(forall a,YB tx 72 a ->memory final a=memory b a) /\YmQ b final tx wanted/\YlM final dir/\YmA final msg/\Yhc5 final bs.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Emp Dir0 Rows0 Inside Warm Fit Seed Ceiling Limit0(WantedPl&InitCache&Sites0)Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
set(Need:=fun a=>wanted a \/ (lo<=w2n a/\Yh42 pl bs a)).
assert(Sp:104<=lo)by(unfold lo;change(w2n YG)with 2701132496;lia).
assert(RangeN:forall a,Need a ->104<=w2n a/\w2n a+8<=floor).
{ intros a[W|(L0&_&E)];[exact(Range a W)|lia]. }
assert(SelN:forall a,Need a ->(88<=w2n a/\w2n a+8<=w2n bs) \/YgR pl bo a).
{ intros a[W|(L0&_&E)];[exact(Selected a W)|left;lia]. }
assert(WordsN:forall a,Need a ->YfA owns lo bs arr buf a).
{ intros a[W|(L0&E)];[exact(Words a W)|].
exact(Yh43 bs pl rows n bo arr tx log buf fence first packet stop lo a ltac:(lia)L0 ltac:(lia)E). }
destruct(Yh47 b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 seed(Ydp sources)True Seed Ceiling Limit0(fun _=>InitCache))as(Extra&Joined&InsideEx&Bind).
set(AllParts:=fun p k=>Ydp sources p k \/Extra p k).
assert(AllInside:forall p k,AllParts p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0).
{ intros p k0[J|J];[exact(Inside p k0 J)|exact(InsideEx p k0 J)]. }
destruct(YhVl input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib Need seed len0 AllParts
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend RangeN SelN Msg Init KB Nib L F I Before Hi Align Stable WordsN U P Cut Cb Rb BoArr88 ArrBuf ArrFloor AllInside Warm Fit Joined Run)as(mid&TailS& (((Facts&Sep) &Dsc&KeepN) &LinkMid&WarmMid&Src&SnapMid&Em&CarryMid&TxMid) &Empty&LastS).
pose proof(fun a(W:wanted a)=>KeepN a(or_introl W))as Keep.
destruct LastS as(endTail&returnTail&Eval&Exit&Clock).
destruct Facts as(Y&Ext& (RegisteredMid&NamedSpan&SepMid&ReadMid&CoverMid) &WorkMid).
assert(HeadFloor:Y4x mid bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(NamedSpan hp ix Pt Named Rd(Yx ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof Src as(Slab&RtAll&KeepAll&Kai).
pose proof(Yej mid bs tx msg fence first(fun p k=>owns p k \/Ydp sources p k)_ RtAll
ltac:(intros p k0[J|J];[now left|right;now left]))as Rt.
assert(Kept:Yb9(Ydp sources)b mid)by(intros p k0 a J;exact(KeepAll p k0 a(or_introl J))).
pose proof Rt as(_&_&_&_&_&_&_&_&_&_&_&_&_&TsMid&_).
pose proof(YMf b mid tx hp0 outer sources Dir0 SnapMid TsMid)as Directory.
pose proof(YgJK b mid hp0 sources seed Y Rows0(proj1 SnapMid) (proj1(proj2 SnapMid))Ext Kept)as InitialRows.
pose proof(source_peers mid bs tx msg fence first bo buf dir owns(Ydp sources)Rt NamedSpan Before Hi(fun p l S=>proj1(Inside p l S)))as GeometryMid.
assert(K88:88<=w2n(YE bs))by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
pose proof(Yn _ _ _ _ _ _ SiteS(Yn _ _ _ _ _ _ Build TailS))as ToMid.
pose proof(YhVr mid bs tx msg fence first owns sources Rt(Em Emp))as St.
destruct(Bind Logic.I)as(ws0&item&W0&Data&EqExtra).
pose proof(proj1 InitCache)as Lpl.
assert(Mb:=path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build))).
assert(Input:YmQ b mid tx(Yh42 pl bs)).
{ split;[exact Dsc|].
pose proof(proj1(Words _ WantedPl))as Limit.
rewrite Yq in Limit by(pose proof(w2n_lt bs);lia).
intros a W;apply KeepN;right;split;[destruct W;lia|exact W]. }
assert(RowSeed:Yhal b bs pl msg sources).
{ destruct(classic(exists v,Yf8 sources v))as[Used|NoneUsed].
- exact(proj1(Sites0 Used)).
- intros w q V Name Scan p len High c k0(r&Ir&Width&Seg).
exfalso;apply NoneUsed;exists(Yx r),r;exact(conj Ir(conj eq_refl Width)). }
assert(CacheMid:YW2 mid mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Y sources).
{ refine(Yhaz b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Y sources item len0 AllParts ws0 seed
Src RegisteredMid NamedSpan Hi _ AllInside RowSeed Lpl W0 _ Data Ext(proj1 SnapMid)(proj1(proj2 SnapMid))Input).
- intros p k0 J;right;now rewrite EqExtra.
- rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)YbB b _ _(proj1 Mb)ltac:(vm_compute;reflexivity)TailS));exact W0.
}
assert(HdrMid:Yby mid msg ->YmA mid msg).
{ destruct Rt as(hM&oM&fM&wM&_&_&_&_&TX&FM&_).
exact(Yh5s mid msg dir buf NamedSpan ltac:(lia)). }
assert(End:exists u Z,YmA u msg/\YW2 mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources/\Yl final=Yl u/\
YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\
Ydn u bs tx buf arr msg owns Z/\YhN u hp0 sources Z/\
YlX u bs bo buf(Ydp sources) /\YVU u bs tx sources/\
(YcG b bs ->YcG u bs) /\Yoh b bs bo arr tx buf lo u/\(forall a,YB tx 72 a ->memory u a=memory b a) /\
YmQ b u tx wanted/\Ykd mid u tx).
{ destruct(classic(exists v,Yf8 sources v))as[Used|NoneUsed].
2:{ destruct Directory as(Ts&Slot&Ready&Term).
destruct(Yf5B mid hp0 outer sources(proj1 Ready)
(YeJL mid hp0 outer sources Ready Term))as(count&order&nodes&Count&_&_&Items).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite<-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i&v&_&_&V).
exfalso;apply NoneUsed;exists v;exact V. }
subst count.
assert(Short:YpO mid).
{ exists tx,(Yx outer);exact(conj Ts(conj Slot(proj2 Count))). }
exists mid,Y;split;[exact(HdrMid WarmMid)|split];[exact CacheMid|].
exact(conj(Empty Short)(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))
(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj LinkMid(conj CarryMid(conj TxMid(conj(conj Dsc Keep)(YUv mid tx))))))))))). }
pose proof(Sites0 Used)as(_&SiteMid).
pose proof(SiteMid mid TailS)as Sites.
assert(AtEnd:=Yhd0 input ctxt s0 k sys mid endTail b b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo returnTail lower hp0 outer sources lo D SysR ToMid U P BufKey(conj(conj(ex_intro _ Y(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj HdrMid(conj CacheMid(conj LinkMid(conj CarryMid TxMid))))))))))Sep)(conj(conj Dsc Keep)(YUv mid tx)))ltac:(lia)ArrFloor ltac:(unfold sourceBase;change(w2n YG)with 2701132496 in*;unfold lo in L;lia)ltac:(unfold lo in L;lia)ltac:(lia)BoFloor BOend Before Hi Align Words Directory K88 BO BoArr88 ArrBuf BsKey(fun s0' X0 Here Live Ts Work Payload=>Sites s0' X0 Here ltac:(destruct Live as(((X1&T1&W1&R1&G1&_&_&_&_& ((P1&_) &_)) &S1) &O1&N1);exact(conj(conj(ex_intro _ X1(conj T1(conj W1(conj R1(conj G1 P1)))))S1)(conj O1 N1)))ltac:(destruct Live as(((x1&_&_&_&_&_&HM&_) &_) &_);exact(HM WarmMid))Ts Work Payload)Eval ltac:(lia)).
destruct AtEnd as(((Z&Post&Work&RowsDone&GeoDone&StableDone&HeaderEnd&PayloadDone&LinkDone& (CarryDone&TxDone)) &StableZ) &Obs&Snap).
exists endTail,Z;split;[exact(HeaderEnd WarmMid)|split];[exact PayloadDone|].
exact(conj Exit(conj Post(conj Work(conj RowsDone(conj GeoDone(conj StableDone(conj LinkDone(conj CarryDone(conj TxDone(conj Obs Snap)))))))))). }
clear Exit Eval Clock endTail.
destruct End as(endTail&Z&Header&Protected&Exit&Post&Work&RowsDone&GeoDone&StableDone&LinkDone&CarryDone&TxDone&Obs&Snap).
pose proof(Y3m endTail final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z Exit Post)as LF.
pose proof(proj1(Yeg final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LF)))as(hN&osN&fsN&wsN&_&_&_&_&_&_&_&_&_&TsN&_).
pose proof(YDG mid endTail final tx Exit Snap)as SnapN.
pose proof(Yhd4 mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected)as CacheDone.
pose proof(Yhd5 b mid endTail final bs pl tx msg fence first(Yhd3 Z sources) (proj1 Mb)TailS Run Exit CacheDone)as FinalCache.
split;[exists Z;split;[exact LF|refine(conj FinalCache _);split;[exact(YS3 endTail final hp0 sources Z Exit RowsDone)|split;[exact(YMf mid final tx hp0 outer sources Directory SnapN TsN)|exact(conj(Yzv endTail final bs tx buf arr msg owns Z Exit Work)(conj(YhVq endTail final bs tx sources Exit StableDone)(YWd endTail final bs bo buf _ Exit GeoDone)))]]]|split;[intro Link;exact(Ynp endTail final bs Exit(LinkDone Link))|split]].
- destruct CarryDone as(P1&R1&W1&B1);split;[exact(YMe endTail final bs tx buf arr Exit P1)|split;[exact(YpT endTail final bs _ Exit R1)|split]].
+intros y G Ly Ky;rewrite<-(W1 y G Ly Ky);exact(f_equal(fun z=>memory z y)Exit).
+intros off FitOff;rewrite<-(B1 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)Exit).
- split.
2:{ split;[exact(Yvr b endTail final tx wanted Obs(YHf endTail final tx wanted Exit))|].
assert(KeysEnd:FLOOKUP(globals endTail)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws")).
{
rewrite<- (f_equal(@globals 64 HostMemory.HostMemory)Exit:globals final=globals endTail).
rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)YbB b _ _(proj1 Mb)ltac:(vm_compute;reflexivity)TailS)).
exact(Yar _ _(proj1 decoder_keeps_ws)(YbB,b)(proj1 Mb)ltac:(vm_compute;reflexivity)_ _ Run). }
split.
2:{ split;[exact(Yh5r endTail final msg Exit Header)|].
exact(Yhc7 endTail final bs Exit(Yhc6 mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd)). }
apply(Yhcn endTail final dir Exit);split.
- exact(Yhc4 mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd ltac:(lia)ArrFloor).
- exact(Yhck mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd ltac:(lia)ArrFloor). }
intros a Ca;rewrite<-(TxDone a Ca);exact(f_equal(fun z=>memory z a)Exit).
Qed.
End Qc8v.
