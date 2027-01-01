From Candidate Require Import ProofBatch0113 ProofBatch0095 ProofBatch0014 ProofBatch0058 ProofBatch0000 ProofBatch0022 ProofBatch0002 ProofBatch0099 ProofBatch0097 ProofBatch0100 ProofBatch0096 ProofBatch0103 ProofBatch0093 ProofBatch0092 ProofBatch0080 ProofBatch0090 ProofBatch0054 ProofBatch0006 ProofBatch0034 ProofBatch0071 ProofBatch0001 ProofBatch0067 ProofBatch0081 ProofBatch0021 ProofBatch0055 ProofBatch0078 ProofBatch0004 ProofBatch0024 ProofBatch0039 ProofBatch0007 ProofBatch0013 ProofBatch0047 ProofBatch0062 ProofBatch0075 ProofBatch0057 ProofBatch0023 ProofBatch0091 ProofBatch0077 ProofBatch0084 ProofBatch0026 ProofBatch0056 ProofBatch0065 ProofBatch0035 ProofBatch0019 ProofBatch0010 ProofBatch0063 ProofBatch0028 ProofBatch0098 ProofBatch0109 ProofBatch0101 ProofBatch0036 ProofBatch0085 ProofBatch0108 ProofBatch0110 ProofBatch0032 ProofBatch0009 ProofBatch0044 ProofBatch0102 ProofBatch0089 ProofBatch0083 ProofBatch0073 ProofBatch0076 ProofBatch0088 ProofBatch0040 ProofBatch0011 ProofBatch0003 ProofBatch0086 ProofBatch0072 ProofBatch0064 ProofBatch0012 ProofBatch0025 ProofBatch0059 ProofBatch0045 ProofBatch0066 ProofBatch0094 ProofBatch0082 ProofBatch0046 ProofBatch0037 ProofBatch0111 ProofBatch0106 ProofBatch0018 ProofBatch0107 ProofBatch0105 ProofBatch0079 ProofBatch0053 ProofBatch0043 ProofBatch0112 ProofBatch0070 ProofBatch0005 ProofBatch0074 ProofBatch0052 ProofBatch0068 ProofBatch0060 ProofBatch0051 ProofBatch0104 ProofBatch0069 ProofBatch0038 ProofBatch0029 ProofBatch0061 ProofBatch0049.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
Module Qc7m.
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
Import Qc6r QbWY QbWa QbWX QbWT Qa4 Qbq QaR Qb6 Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhXg head a b(C G:state 64 F->Prop): (forall x y,Yj y=Yj x ->C x ->G x ->C y/\G y) ->C a ->G a ->Good head ->YgLE head(fun x=>C x/\G x)a b -> (exists pre,Qbq.driver_prefix head pre/\Yan Yar pre=true/\ Yj a=Yj(dec_clock pre) /\clock b<clock pre/\ forall x,Qbq.driver_prefix head x ->clock pre<=clock x ->(C x/\G x) /\Good x) \/exists cut,clock b<cut/\ (forall x,Qbq.driver_prefix head x ->cut<=clock x ->C x/\G x) /\ (forall x,Qbq.driver_prefix head x ->cut<clock x ->Good x) /\ YgLY bs pl rows n bo arr tx log buf address msg fence first lo head cut C.
Proof.
intros Move Ca Ga Seed(pre&Prefix&On&Frame&Lt).
pose proof Prefix as Trace.
assert(Path:Qbq.driver_prefix head pre).
{ clear Trace On Frame Lt;induction Prefix as[|x y T IH P Guard Z Run].
- constructor.
- exact(Qbq.prefix_next head x y P Guard Run). }
assert(States:forall x,Qbq.driver_prefix head x ->clock pre<=clock x ->C x/\G x).
{ intros x Visit Earlier;exact(YgLa head _ pre x Prefix Visit(Move a pre(eq_sym Frame)Ca Ga)Earlier). }
pose proof Frame as Entry;pose proof Path as Path0;clear Frame Path Trace.
assert(First:Good pre/\layout_trace head Good pre \/exists cut,clock pre<=cut/\(forall x,Qbq.driver_prefix head x ->cut<clock x ->Good x) /\ YgLY bs pl rows n bo arr tx log buf address msg fence first lo head cut C).
{ clear States Lt Entry Path0.
induction Prefix as[|x y Trace IH P Guard[Layout State]Run].
- left;split;[exact(Ywx bs pl rows n bo arr tx log buf address msg fence first lo head(Yc9 head)eq_refl Seed)|constructor].
- destruct(IH Guard)as[(Yes&Earlier)|(cut&Bound&Rest)].
+pose proof(layout_next head Good x y Earlier P Guard Yes Run)as Through.
destruct(classic(Good y))as[Ok|No];[left;auto|].
right;exists(clock y);split;[lia|split].
*intros z Path Lt;exact(YhWG head Good y z Through Path Lt).
*exists x,y;exact(conj P(conj Guard(conj Run(conj On(conj(N.le_refl _) (conj Layout(conj(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl Yes)No))))))).
+pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
right;exists cut;split;[lia|exact Rest]. }
destruct First as[(Yes&Tr)|(cut&Bound&Rest)].
- left;exists pre;refine(conj Path0(conj On(conj Entry(conj Lt _)))).
intros x P Le;exact(conj(States x P Le)(YgLa head Good pre x Tr P Yes Le)).
- right;exists cut;split;[lia|split;[|exact Rest]].
intros z P Earlier;exact(States z P ltac:(lia)).
Qed.
End Head.
End Qc7m.
Module Qc7n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbfA Qbbo QbeR Qbfr QPc Qbed Qbm4 QbWX QeQ Qep QmI Qbek QzT Qbfu Qbbi QbbL QDp QbWT Qro QcI Qas QZ QT Qaw QYJ Qan Qa4 QaG Qah Qcm QaE Qos Qbq QaR QQ QaH Qa9 QnO Qb6 Qbd Qac Qai Qci QJ QY QN QG Qay QdJ Qd3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhXh input ctxt s0 k sys head lower bound cut kb(G:S->Prop)dst:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->reached QG.entry_call start driver head ->lower<=bound ->bound<cut ->Yrc head bound ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->bound<clock x ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x/\YbZ start x/\ Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) -> (forall x,Qbq.driver_prefix head x ->cut<=clock x ->Layout start kb x/\G x) -> (forall x,Qbq.driver_prefix head x ->cut<=clock x ->Good x) -> (forall x,G x ->Yb8 x tx) -> (forall v,G v ->YbG v msg) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> (forall v,G v ->exists cell dir floor packet stop,lo=w2n packet+96/\w2n msg+176<=w2n packet/\lo<=w2n stop/\ w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr/\w2n log+YP<=floor/\ Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock v)) -> (forall v,G v ->YgVp(dec_clock v)bs pl rows n bo arr tx log buf address msg fence first) ->w2n YG<=w2n pl ->Ybd start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs -> (forall p v,reached driver head p v ->FLOOKUP(globals v)Yeu=Some(ValWord kb)) ->Yl head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs -> (forall ev,YF head ev ->Yl head ev 112=panSem.Word msg) ->Ygm head tx ->Yyl(dec_clock(Yc9 head)) ->YpX bs tx msg fence first(dec_clock(Yc9 head)) ->Yal bs tx ->forall pre,Qbq.driver_prefix head pre ->Yan Yar pre=true ->cut<=clock pre ->Ye2 bs tx msg fence first(dec_clock pre).
Proof.
intros D start U P Sys Path Time Sponge KeyGap At LeBound EarlyClock Credit Before After Past States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed Order.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
intros pre TracePre OnPre CutPre;apply NNPP;intro Paid.
destruct(Ygv7 bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower bound head kb G dst pre D At Sys Path Time U P Credit LeBound ltac:(lia)Sponge Before KeyGap After ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed TracePre OnPre(fun z Pz BoundZ=>States z Pz ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia))Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey(path_mapped _ _ _ _ M At) (fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))Paid Order)as(TraceLoss&Boundary).
refine(YgvA bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb head pre(Layout start kb)G D At Sponge(fun en PathEn BoundEn=>Ymi start en Yb9 lower M(Qaw.Yac guestAst _ s0 D)U P eq_refl PathEn ltac:(lia)) (fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia))TracePre OnPre Paid(path_mapped _ _ _ _ M At)Boundary(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))Sys Path U P Time Before After KeyGap Kpl PL StableKey(fun z Pz BoundZ=>conj(Orders z(proj2(States z Pz ltac:(lia)))) (conj(proj1(proj1(Earlier z Pz ltac:(lia)))) (proj1(States z Pz ltac:(lia)))))SP Nib(fun z Pz BoundZ=>conj(WarmOrd z(proj2(States z Pz ltac:(lia)))) (Storage z(proj2(States z Pz ltac:(lia)))))_ Order).
apply(Ygv6 bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower head(clock pre) (Layout start kb)G D U P ltac:(lia) (path_mapped _ _ _ _ M At)At(fun en PathEn BoundEn=>Ywc input ctxt s0 k lower en D U P PathEn ltac:(lia)) (fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia)) (fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia))).
- intros z Pz GuardZ BoundZ LayoutZ Gz(Separated&Banked&JointZ)OldZ.
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head z Pz))as SL.
destruct(Yfe z GuardZ)as(wz&EnterZ&PosZ&ClZ).
pose proof(reached_child _ _ _ _ _ _ SL(while_body_run _ _ _ wz EnterZ PosZ ClZ))as SI.
split.
+exact(Ygf6 bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After(Ymi start z Yb9 lower M(Qaw.Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ(proj1(proj1(Earlier z Pz ltac:(lia))))).
+split.
*exact(YgfK bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After(Ymi start z Yb9 lower M(Qaw.Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ(proj1(proj1(Earlier z Pz ltac:(lia)))) (fun h Eq=>proj1(YrF z h(Credit z Pz GuardZ ltac:(lia))Eq))).
*split.
-- exact(YgeL bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After(Ymi start z Yb9 lower M(Qaw.Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ(proj1(proj1(Earlier z Pz ltac:(lia))))).
-- split.
2:{ intros yy;exact(YghR(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb yy D Sys SI U P Time Sponge(YjO start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)Order Before After). }
exact(YggA(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb D Sys SI U P Time Sponge Order Before After(YjO start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)).
- exact TraceLoss.
Qed.
End LogCases.
End Qc7n.
Module Qc7o.
Import Q2I.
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
Import QN QzT Qas QT Qcu.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbRb QZ Qui Qab QJ QAx QcF Qgj FrameIterationWork QdE Qnp QfK QlE.
Import QbRq QDp QbWT QbbY QbRv QaP.
Import HostMemory.
Import QbbZ Qbfu Qbft Qbm7 Qbbi Qbm6 Qbmh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXi(s t:S)msg:Yj t=Yj s ->Yx0 s msg ->Yx0 t msg.
Proof.
intros Frame Clear r p Edge Bad.
apply(Clear r p(YgwL t s r p(eq_sym Frame)Edge)).
change(YKt(Yj s)p msg);rewrite<-Frame;exact Bad.
Qed.
Section StorageFinish.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=storage_layout start(F:=HostMemory.HostMemory).
Let Layout:= (fun x=>C x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
Definition YhXj(x y:S):Prop:=forall ep en z result,evaluate(epilogue_call,x)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo x Ygg ep ->evaluate(Ygg,ep)=(None,y) ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yl en ptr 16=panSem.Word(n2w 2) ->Layout z/\G z.
Lemma YhXk(x y:S):Ye2 bs tx msg fence first x ->Yx0 x msg ->YhXj x y ->YgWI start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y.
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
End Qc7o.
Module Qc7p.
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
Import Qbc7 Qbxo QbWW QbWX Qbxg Q9e Qbis QDp QbWU QbOU Q97 QbbW Qas QZ QBm Qa2 QU QC5 QXw Qmo QbQw Qaa Qao QaG QqO QaE Qbn QQ QP8 Qcn Qab QN QLm Q8T Qbc6 QzT QsB Qb2.
Open Scope N_scope.
Local Example tail_registered:forallb(fun k=>call_global_check k(preserves_key k 8)push_address)(Yag true::Yjb)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhXl(start s t:S)kb ev rec r bs pl rows n bo arr tx log buf address msg fence first lo(head:S)cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJR,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow Layout Gs.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgY9 s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAq s x ev rec Slots Bank)as Bk.
assert(Sx:Ya7 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yo in A by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
refine(YbN k _(YbK k 8)push_address _ x z _(proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
split.
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(KeysT:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))tail_registered _ Kk)x z _(proj1 Mx)Push). }
eapply Yv2;[exact M|exact Dom|exact Be|intros;apply KeysT;now right|apply KeysT;now left| |exact Gs].
intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption. }
exact(YgLF start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s t(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx)) (eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))K ltac:(intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption)Layout).
Qed.
Theorem YhXm(start head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let builder:=BuilderKeyBuffer buf in let lo:=w2n packet+96 in let Good:=fun s:S=>YfY s bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhHm head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YAx,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v.
Proof.
intros builder lo Good Before After Mu Fr Low Gap Above Ch Pl Bo(Gu&Iu&Bank&Cu&Pu&Logs&Fu&ReservedLog&Clear&Capacity)Arm Ok Lu Active.
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YF in E,A.
rewrite A in E;injection E as<-;exact Clear. }
pose proof(Y9B u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqv Ydm YJR _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yfz0 head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(Gc&Ic&Fields).
assert(Bc:Yl3 c parent previous).
{ apply(YAq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBp;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
destruct(YhHY start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u c child parent previous Mu Fr Above Ch Iu Cu Pu Logs Fu Active Lu Succ)as[Lc|Conflict];[|contradiction].
exact(YhXl start c v kb parent previous o bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop Before After Mc Fr Low Gap Bc Ic Tail Ok Lc Gc).
Qed.
Lemma YhXn(start head mid u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let lo:=w2n packet+96 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfO mid parent previous) ->YhHm head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YAx,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v.
Proof.
intros lo Before After Mu Fr Low Gap Above Ch Pl Bo Frame Ready Arm Ok Layout Live.
refine(YhXm start head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb Before After Mu Fr Low Gap Above Ch Pl Bo Ready Arm Ok(YgLG start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After mid u parent previous Frame Layout)_).
destruct Ready as(_&Ix&_&_&_&_&_&Res&_).
assert(Unique:forall e,YF u e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as A;unfold YF in E,A;rewrite A in E;now injection E. }
split;intros ev E;rewrite(Unique ev E);[exact Res|].
exact(switch_packet_live mid u parent previous bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Frame Before After Live).
Qed.
End Qc7p.
Module Qc7q.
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
Import QcD Qjo Qc7Q Qbm5 Qbx7 Qc6y Qc7p Qbxo Qbgh Qc0g Qc7R Qhc QnK Qbgc Q63 Qc7P Qbgb QXd QbOH QDp QbWT QbWU Qbm7 Qas QZ Qag QjD Qck Qcu Qyh Qvx QbQw QaG QaE QbJ QK6 QQ Qac QJ Qab QaS QY QN QG QcG QbOT Qui QzT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhXo input ctxt s0 k start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YkR before en ->Yx0 before msg -> (exists ws item,Yaz before ws item/\Yaz en ws item) ->YDE bs pl rows n bo arr tx log buf msg fence first en ->YsA before en child rec parent prev(n2w 2)message rest ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->mapped en ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start Qcu.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) -> (forall sn mid,Yj sn=Yj en ->evaluate(YcE,sn)=(None,mid) ->returned_deposit en sn mid child message ->Yl mid child 160=panSem.Word(n2w 0) /\ (forall low,YaK low(globals en) ->YaK low(globals mid)) /\ ((exists L,YbL en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbL mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\ (exists ws item,Yaz en ws item/\Ych mid ws bs/\Ylc pl bs msg item/\ YbS mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->YhWO head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M D Boot Root Result Cache(sn&mid&u&last&Site&Frame&K&Ch&Ms&Pre&Gm&Mm&Records&Replay&High&Keys&Choice&At&Child&Kind&Msg&Shift&Dispatch&End&Mark&Mem&Saved).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root At)as StartU;rewrite Boot in StartU.
destruct(YeV input ctxt s0 k _ _ u(strlit "evm_empty")D StartU(or_introl eq_refl))as(e0&Empty0).
pose proof Target as(_&_&_&_&_&_&_&ParentFrame&_).
assert(Arms:forall t o,evaluate(YjG,u)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t).
{ intros t o PrefixRun Flow.
destruct(YhGV _ en u t child e0 o At Kind Child Empty0 PrefixRun Flow)as(p&v&Name&Which&Seen&Run&FrameV).
set(x:=set_var(strlit "empty")(ValWord e0)u)in*.
assert(Eq:Yj x=Yj u)by reflexivity.
enough(BothEnd:storage_layout start v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v).
{ exact(conj(YjO start v t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After FrameV(proj1 BothEnd)) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v t FrameV(proj2 BothEnd))). }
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
pose proof(YhX3 start before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest Parked Target sn Before After Layout ParentLive Frame)as Seed.
destruct(YhX6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start kb en parent en sn mid child message empty(proj1 M)Me(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre(YjO start en sn bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Layout)Seed)as[Returned|(Post&State&Grow)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
destruct(YgkZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en sn mid child message empty(proj1 M)Me(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_&Protect&_)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
refine(proj1(YhX7 start before en mid x v o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches M Mm Gm Replay(Ygka en sn mid child Frame Protect)Parked Target High State _(eq_trans Eq Shift)(Ygjz en u x parent prev bs tx msg fence first Eq Saved)Before After Post _(path_mapped _ _ _ _ M Seen)Name Run Flow)Pl Bo).
+intros low Al;apply Grow;rewrite(f_equal globals Frame:globals sn=globals en);exact Al.
+exact(YhX4 before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)child rec parent prev message rest Parked Target mid High State).
- destruct(Cache sn mid Frame Pre Ret)as(_&Grow&Reduce&Prefix).
destruct Rest as(Live&Setter&Words).
pose proof Prefix as(ws&item&Old&_&_&New).
pose proof(YhHn start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow(eq_trans Eq Shift)(Ygjz en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_&_&_&_&Bottom&Room&Ahead&Fr&Gap&_).
subst p.
assert(Both:storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\ packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)).
{ apply NNPP;intro Damage;apply Reduce;exact(YhMR start before en mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest Parked Target High Layout ParentLive Prefix Damage). }
refine(YhXn start head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb Before After(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo(eq_trans Eq Shift)Ready Run Flow(proj1 Both) (proj2 Both)).
} }
enough(BothEnd:storage_layout start last bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last).
{ exact(conj(YjO start last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym End) (proj1 BothEnd)) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last z(eq_sym End) (proj2 BothEnd))). }
change(evaluate(Seq YjG YjE,u)=(Some result,last))in Dispatch;rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YjG,u))as[[q|]t]eqn:Body in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Body).
+exact(Arms last _ Body(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Body Mu)as Mt.
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,u)(proj1 Mu)dispatch_before_release_check None t Body);exact(proj1 Saved). }
destruct(Arms t None Body(or_introl eq_refl))as(Lt&Gt).
split;[|exact(Yfyv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t last parent _ Mt ParentFrame Ev Dispatch Gt)].
exact(YgLI start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After t last parent _ Mt ParentFrame Ev Dispatch Lt).
Qed.
End Qc7q.
Module Qc7r.
Import QcY Qd1.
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
Import QLN Qbm5 QbmD Qc6v QbmG Qc6y Qbbo Qc7q Qc6x Qbju Qc7o QnK QbWY QbWX QzT Qbfu Qui Qc7T QXd QDp QbWT Qbm7 QZ QT Qaw Qan FrameIterationWork QaE QQ Qa9 Qac Qai QJ Qab QY QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhXp input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let lo:=w2n packet+96 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys Ybo mid ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->Yj mid=Yj(dec_clock x) ->clock mid<=clock x ->G mid ->YhL bs pl rows n bo arr tx log buf address msg fence first lo mid ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->Ye2 bs tx msg fence first mid ->Yx0 mid msg ->YfY mid bs pl rows n bo arr tx log buf address msg fence first lo ->forall y,YhXj start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb mid y.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr X Cut Gmid L Cmid Bx Rmid Clear Logs y ep en z result Epi Test ArmPath Arm Same Visit Flow Run ptr Ptr Two.
pose proof(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Sys Path))as Mm.
change(Yj mid=Yj x)in X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-X;exact Mm).
pose proof(Yog bs tx msg fence first mid x(eq_sym X)Rmid)as Ready.
pose proof(YhXi mid x msg(eq_sym X)Clear)as Safe.
destruct(YgvY start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid x(eq_sym X)Gmid) (YjO start mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym X)Cmid)Bx(Ywx bs pl rows n bo arr tx log buf address msg fence first lo mid(dec_clock x) (eq_sym X)Logs)Fit Before After Low Addr X Epi Test Same)as(M&Ge&Ce&H&R&Cache&_).
pose proof Bx as(Sep&Bank&Joint).
destruct(Y0H start x ep en Bank Test Same H)as(child&rec&parent&prev&kind&message&rest&Target).
pose proof Target as(Chain&Link&_&_&_&_&_&_&_&_&Cur&_&_&Tag&_).
rewrite Cur in Ptr;injection Ptr as<-;rewrite Tag in Two;injection Two as ->.
pose proof(Ygvb start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same)as Parked.
pose proof(YhWK start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en child rec parent prev(n2w 2)message rest Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same Target)as ParentLive.
pose proof(Ygqw bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mm L Before After Low Addr Epi)as Restore.
pose proof(Yho x mid en tx msg(YgV x mid tx msg X) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same)))as Calls.
pose proof(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ ArmPath Visit))as Here.
assert(Matched:Yl x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YgX1 x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:YhL bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws&item&L0&_&_&_&_&_&_&prior& (rn&Data) &Base).
exists prior;split;[now exists rn,L0|exact Base]. }
refine(YhXo input ctxt s0 k start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result Pl Bo Bx H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M D eq_refl(reached_trans _ _ _ _ _ _ Sys Here)Flow _ _).
{ intros sn post Frame Pre Ret.
destruct(YhWN x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS&MatchS&ExS).
exact(YhX9 kb input ctxt s0 k lower sys head x en sn post bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest D Mstart(Yac guestAst _ s0 D)Sys Here Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(YhWP input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Mstart(Yac guestAst _ s0 D)Sys Here Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
Qed.
End Qc7r.
Module Qc7s.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qlz QbNT QYl Qas QZ QT Q8d QU Qv8 Qvx QaE Qit QQ Qg7 Qac QbG QJ Qab Qcy Qb8X QbLk QkY QaQ QN Qat Qau QG Qay QaT Qae Q73 QbbF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition protected_regions {F}(s t:state 64 F)bs tx msg fence first:Prop:=Yfm s t bs tx msg fence first/\ forall extra,Y7 s bs tx msg fence first extra ->forall b len x,extra b len ->w2n msg+176<=w2n b ->YC b len x ->memory t x=memory s x.
Lemma YhXq {F}(s u t:state 64 F)bs tx msg fence first:protected_regions s u bs tx msg fence first ->protected_regions u t bs tx msg fence first ->protected_regions s t bs tx msg fence first.
Proof.
intros(A&K)(B&L);split;[exact(YqA s u t _ _ _ _ _ A B)|].
intros extra Rt b len x O Low Cell;destruct(A extra Rt)as(more&Ru&Inc).
exact(eq_trans(L more Ru b len x(Inc b len O)Low Cell) (K extra Rt b len x O Low Cell)).
Qed.
Lemma protected_frame {F}(s u t:state 64 F)bs tx msg fence first:Yj t=Yj u ->protected_regions s u bs tx msg fence first ->protected_regions s t bs tx msg fence first.
Proof.
intros E(A&K);split;[exact(Yvp s u t _ _ _ _ _ E A)|].
intros;rewrite(f_equal(@memory _ _)E:memory t=memory u);eapply K;eassumption.
Qed.
Theorem YhXr {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->YbL s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YD bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->protected_regions s t bs tx msg fence first.
Proof.
intros Ms Facts Before After Slot T K Cases;split.
{ exact(YgVi start s t bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret Ms Facts Before After Slot T K Cases). }
intros extra Rt base len x Item Low Cell.
destruct Facts as(prior& (rn&N&_&D&_&R&O&_) &_).
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:Y7 s bs tx msg fence first owns)by exact(Yrm s bs tx msg fence first extra _ Rt R).
assert(Old:owns base len)by now left.
assert(Outside:forall hp,Yn s hp ->w2n x+8<=w2n hp/\~(w2n log<=w2n x<w2n log+YP)).
{ intros hp H;destruct Pair as(top&old&fresh&warm&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Bounds base len Old);unfold YC in Cell;lia. }
assert(Own:owns log YP)by(right;left;left;unfold YbC;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEH QG.entry_call start s t hp log tab(YD bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgVh s en bs tx log msg fence first hp next _ rn tab owns M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
assert(Buf:owns(YD bs)64)by(right;left;left;unfold YbC;right;right;right;left;left;left;split;reflexivity).
destruct(Yf0x en fin bs tx msg fence first(Build_record_table 64 52 56 8)tab(YD bs)value rv owns ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto) (path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (Yfw4 en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)Se Te Ke Ve Ev)as(_&Words&_).
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin), (Words base len x Old Cell).
destruct(Outside hp H);apply Jf;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(Yfqs QG.entry_call start s t hp log tab(YD bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
now rewrite Mem.
+destruct(YgVh s en bs tx log msg fence first hp next _ rn tab owns M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x(or_introl(proj1(Outside hp H))) (proj2(Outside hp H)))).
refine(proj1(proj2(Yf0K en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields(Build_record_table 64 52 56 8)tab rv owns ltac:(intros;now right)Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te Ev _))base len x Old Cell).
intros _ h q _((_&Field) &_)Ready;change(Yl en tx 64=Word(Yq q))in Field;rewrite Se in Field.
assert(q=r)by(apply(Ya9 en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End Qc7s.
Module Qc7t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QFj QbbF QbNe Qas QU QL7 Qw6 Qvx QgY QaE QQ Qko Qaf Qaq QbLq QJ QN QG Qay QaA QanD Qc7s.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Theorem YhXs {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=YfwQ::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YD bs) ->YbL u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->protected_regions u t bs tx msg fence first.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y5k _ _ _ _ _ Call))). }
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeVT u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(YfwP u f YfwQ rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcX u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(protected_frame u z(empty_locals(set_locals(locals u)z))_ _ _ _ _ eq_refl _).
refine(YhXq u en z _ _ _ _ _ _ _).
{ split;[|intros;reflexivity]. intros owns R;exists owns;split;[exact(YTN u en _ _ _ _ _ owns eq_refl R)|auto]. }
refine(YhXr start en z bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo L tab v M Inp Before After Slot T K _).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qko.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVV)as ->.
destruct(Yfqy false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVW)as ->.
right;exact(conj Visit Body).
Qed.
End Qc7t.
Module Qc7u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC Qbw Qbc QaD QFj QbNg QbIQ QbFK Qey Qas QT Q8d QU Qxv Qec Qv8 Qvx QnJ QgY QaE QQ Qa9 Qax QxJ Qac QbG QIA Qko QJ Qab Qbgy QY QaQ QN SiteTracker QG Qay Qby QH0 Qae Qad.
Import QCO Qc7s Qc7t Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Theorem YhXt {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in let P:=fun s=>YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YBq e ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YBq,e)=(Some(panSem.Return ret),t) ->protected_regions e t bs tx msg fence first.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YGb in Hi;lia).
cbn[YBq Yh guestFn_set_transient_storage body]in Run.
destruct(Yxv YBq e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgY.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVZ)as ->.
destruct(YjT(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YFK(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YD1 e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(Pair2:protected_regions e x2 bs tx msg fence first).
{ split.
2:{ intros extra Rt b len x Reg Low Cell.
destruct Rt as(_&_&_&_&_&_&_&_&TFp&FMp&_).
unfold YC in Cell;apply W;lia. }
intros extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 e bs tx msg fence first owns)by exact(Yrm e bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(G:globals x2=globals e)by exact(eq_trans G2 G1).
refine(YglT e x2 bs tx msg fence first h h owns(YD bs)64 RO Hp _ Al(conj(N.le_refl _)Hi) (or_introl Early)ltac:(lia)_ _ _(eq_trans Dom2 D1) (eq_trans B2 B1)_).
- unfold Yn;now rewrite G.
- exists(YD bs),64;split;[|lia]. right;left;left;unfold YbC;right;right;right;left;left;left;split;reflexivity.
- now rewrite G.
- now rewrite G.
- intros;apply W;lia. }
assert(K2:Ya x2(strlit "k")(YD bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Move:forall x y,Yj y=Yj x ->protected_regions e x bs tx msg fence first ->protected_regions e y bs tx msg fence first)by(intros x y;apply protected_frame).
eapply(Move t2);[reflexivity|].
destruct(Yfgk _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(YhXq e x2 t2 _ _ _ _ _ Pair2 _).
exact(YhXs start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yeb _ _ _ _ _ _ _ _ YeA D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdX(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeTF _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoU in D.
injection D as<-;injection E as<-;apply YeKy;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YxE x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(K5:Ya x5(strlit "k")(YD bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(YhXq e x2 t4 _ _ _ _ _ Pair2 _).
refine(YhXq x2 x5 t4 _ _ _ _ _ _ _).
+split.
2:{ intros own R0 b len x Reg Low Cell.
destruct R0 as(h0&_&_&_&Ptr0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Ptr:Yn x2 h).
{ unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
unfold Yn in Ptr0,Ptr;rewrite Ptr in Ptr0;injection Ptr0 as<-.
specialize(Bounds b len Reg);unfold YC in Cell;apply Keep;lia. }
intros owns R0;exists owns;split;[|auto].
refine(Yt7 x2 x5 _ _ _ _ _ owns h stop R0 _).
constructor.
*unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
*unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
*unfold stop,Yab;apply aligned_align.
*lia.
*apply RestG;discriminate.
*apply RestG;discriminate.
*exact(eq_trans D5 D4').
*exact(eq_trans B5 B4).
*exact Keep.
+exact(YhXs start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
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
Import Parameters.
Import panLang.
Import QaC Qk1 QeU Qbc Qlz QbYo QCi QbNk QtO QNq QbNi QFj QbIP QbbF QbNh QbIS QbOC QbIR Qas QZ QT Q8d Qa2 QDD Qvx Qaa Qao QEK QgY QaE QaU Qfs QrD QQ Qa9 QzB QfP QxJ Qac QbG QdK Qko QJ Qaj QfM Qbgy Qb5R QY Qnl QaQ QN QyK SiteTracker QG QLm Qkj Qay Qby Qae Qad.
Import Qc7s Qc7u Qab Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhXu {F}(h x:state 64 F)bs tx msg fence first ev rec addr:=protected_regions h x bs tx msg fence first/\cellP x ev rec addr(memory h addr).
Lemma YhXv {F}(h x y:state 64 F)bs tx msg fence first ev rec addr:Yj y=Yj x ->YhXu h x bs tx msg fence first ev rec addr ->YhXu h y bs tx msg fence first ev rec addr.
Proof.
intros E(R&C);exact(conj(protected_frame h x y _ _ _ _ _ E R) (cellP_data x y ev rec addr _(f_equal(@Yx _)E)C)).
Qed.
Lemma YhXw {F}(s t:state 64 F)bs tx msg fence first: (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Yfm s t bs tx msg fence first ->protected_regions s t bs tx msg fence first.
Proof.
intros Keep Reg;split;[exact Reg|].
intros owns(hp&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)b len x O Low Cell.
specialize(Bounds b len O);unfold YC in Cell;change(w2n hp<=scratchStart)in Bound;apply Keep;lia.
Qed.
Theorem YhXx {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:let builder:=BuilderKeyBuffer buf in let Q:=fun x=>YbL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx -> (forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab) ->scratchStart<=w2n rec ->YeR ev rec addr ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->YhXu h t bs tx msg fence first ev rec addr.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YC tx 72(tx+n2w 64)%w)by(unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfy7 bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YC in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\protected_regions h x bs tx msg fence first/\(forall a,Yfy7 bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ refine(YhXq h x y _ _ _ _ _ PairX _).
apply YhXw;[intros;now rewrite(f_equal fst E:memory y=memory x)|].
intros owns Rt;exists owns;split;[|auto].
apply(Yje x y _ _ _ _ _ owns Rt D B);intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(YzE x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
assert(Id:protected_regions h h bs tx msg fence first)by(split;[intros owns Rt;exists owns;auto|intros;reflexivity]).
refine(Y3j(Yh guestFn_op_tstore)h P Move YMj _ M tstore_checked r t(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YMj in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAm f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yug;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YEI _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ refine(YhXq h x z _ _ _ _ _ PairX _).
apply YhXw;[exact LowW|].
intros owns Rt;exists owns;split;[|auto].
pose proof Rt as(top&_&_&_&Ptr&A&Lim&_).
refine(Yt7 x z _ _ _ _ _ owns top top Rt _).
constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YDD _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YxE x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbK key 7 f((proj1(forallb_forall _ _))Check f(YCt f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Yxk guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7P x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+refine(YhXq h x z _ _ _ _ _ PairX _).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
split.
2:{ intros extra Rt base len a O Above Cell;unfold YC in Cell.
destruct Rt as(_&_&_&_&_&_&_&BTp&TFp&FMp&_).
apply Words;right;lia. }
intros extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 x bs tx msg fence first owns)by exact(Yrm x bs tx msg fence first extra _ Rt RM).
exists owns;split;[|intros;now left].
pose proof RO as(top&_&_&_&Ptr&A&Lim&_).
refine(YglT x z bs tx msg fence first top top owns kb 32 RO Ptr _ A(conj(N.le_refl _)Lim) (or_intror Kgap)ltac:(lia)_ _ _ D B Words).
*unfold Yn;now rewrite G.
*exists(n2w 88),(w2n bs+80-88);split;[right;left;left;unfold YbC;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
*now rewrite G.
*now rewrite G.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YPM x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current(YKQ x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeVi h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(Yfgm h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YPM x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current(YKQ x z ev rec Fr Gap(Yfgi x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:YeZ(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QyK.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVj)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ At))as Hit.
destruct(YfwT start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qko.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfy8 bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(YcX x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+refine(YhXq h x z _ _ _ _ _ PairX _).
refine(YhXq x en z _ _ _ _ _ _ _).
{ split;[|intros;reflexivity]. intros owns Rt;exists owns;split;[exact(YTN x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(YhXt start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qko.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(YcX x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qc7v.
Module Qc7w.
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
Import QhU QcD QEg QY2 Qjo QCi Qhc Qyu QbNE QFj QDp QbVZ QbOC Qc7s Qc7v Qas QZ QT Qag QU QYJ Qf6 QdZ QSn QKo Qayw Qayv QDD QJl Qvx QaF Qao Qayy Qzy QaE QaxN QaU Qfs QQ Qbd QxJ Qac Qai Qaz Qcn Qaf Qc4 QJ Qab Qaj QsB QgH QY QaxM QN QKi Qds QG Qap QaT QfN Qae QdJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YhXy input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya7 s ev rec ->Yb8 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YeR ev rec addr ->Ye9 ev rec addr ->cellP s ev rec addr(memory s addr) -> (exists w q,Yaz s w q/\Yaz t w q) /\ protected_regions s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows)Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeW9 input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGw;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as<-;rename K0s into Key.
destruct(YLN input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
split.
{ exists ws,cache;split;[exact(proj1 Prefix)|].
set(Post:=Ych t ws bs/\YbS t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name YmU ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YVo x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya7 t ev rec).
2:{ destruct Result as(_&Qt&_);exact(proj1(proj2(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)))). }
refine(YfvQ Q KeepQ main sys s t ev rec 93 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lo Before After _ Call).
intros h y r Hit Eq Body Good.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRU h bs pl rows n bo arr tx log builder msg fence first ev kb(YRT h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiI s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yfy9 start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&Py&Saved&St).
split;[exact Ry|split;[|exact St]].
destruct(YgJj start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r ws cache ltac:(lia)ltac:(lia)Sep(conj(YoP s h ws bs Eq Placed) (YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix))M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Py0&Cy).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yap _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(Yhn y t ws bs cache kb pl rows n bo arr tx log builder msg fence first Cy Py0).
intros;apply Words;assert(LimHp:w2n hp<=scratchStart)by exact Top;lia.
- exact(Yy1 ws cache kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}
set(op:=93).
rename Key into Kbuf.
assert(Byte:List.In op YCg)by(unfold op;cbn;auto 9).
set(en:=YaY s(n2w op)).
pose proof(YiG _ sys s t _(proj1 Ms)Path Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuQ op))h ->Yj h=Yj s ->evaluate(Yh(YuQ op),h)=(r,y) ->Yah r ->YhXu s y bs tx msg fence first ev rec addr).
{
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRU h bs pl rows n bo arr tx log builder msg fence first ev kb(YRT h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiI s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YhXx start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)as(Reg&Cy).
split;[|now rewrite Mem in Cy].
refine(YhXq s h y _ _ _ _ _(protected_frame s s h _ _ _ _ _ Eq _)Reg).
split;[intros owns Q;exists owns;auto|intros;reflexivity]. }
clear - en op main BodyCell Ms Dispatch Fetch Call Byte Fr Gap Lo Hand.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YhXu s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main sys en z op _ _ ret(YG7 op Byte)(YG6 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(YhXv s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main sys en z op _ _ exn(YG7 op Byte)(YG6 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(YhXv s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&WorkDispatch& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(protected_frame s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(protected_frame s u t _ _ _ _ _ End _).
refine(YhXq s z u _ _ _ _ _ Reg _).
destruct(Yux entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
apply YhXw;[intros;apply Words;lia|].
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(Yt7 z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qc7w.
Module Qc7x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qv8 SiteTracker QaU Qay Qby Qa9 Qko QJ QT QQ QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QDD Qao.
Import QbIP QbIR QtO QzC Qdu QfM QbCC Qbc QzB QrD Qaj.
Import Qgz Qe0 QeU Qaa QEK.
Import Qac QZ QbIS Qfs Qkj QbE QdS Qak.
Import ListNotations.
Lemma YhXz {F}(x y:state 64 F)ev rec l:Yx y=Yx x ->placeP x ev rec l/\Yae x ev ->placeP y ev rec l/\Yae y ev.
Proof. intros E(A&B);exact(conj(placeP_data x y ev rec l E A)(Yee x y ev E B)). Qed.
Lemma YhY0 {F}(x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->placeP x ev rec l/\Yae x ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory z a=memory x a) ->placeP z ev rec l/\Yae z ev.
Proof.
intros Fr Gap((Live&Pl&Cell) &Buf)Keys Words.
pose proof(YcS x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->Yl z ev i=Yl x ev i).
{ intros i I;unfold Yl;apply Words;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(YKQ x z ev rec Fr Gap Keys(fun a K=>Words a ltac:(lia))Live)|split].
+intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+now rewrite Same by lia.
- apply(Yjs x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold YnG in I;lia|exact Buf].
Qed.
Theorem YhY1 {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb l r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->placeP h ev rec l/\Yae h ev ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->placeP t ev rec l/\Yae t ev.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YfHn(Yh guestFn_op_tstore)h(fun x=>placeP x ev rec l/\Yae x ev) (fun x y H _ _ W=>YhXz x y ev rec l H W)YMj _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YMj in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAm f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yug;intros x b ls rt o z At(Bank&Meter)En Body Flow.
split;[exact(Y6k _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex&Cur&Empty&Sx).
unfold YcP in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+exact(Ydbz x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(Ydc0(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Flow(Yee x _ ev eq_refl Meter)).
+apply bool_decide_spec in Push;subst f;destruct(YEj x args b ls rt(proj1 Mx)En)as(-> &Width).
exact(Ydc1(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Flow(Yee x _ ev eq_refl Meter)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(Yb3 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(YhXz x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Yxk guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YhY0 x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(YhY0 x z ev rec l Fr Gap W).
+exact(Yfgi x z args b ls rt o(Ydb _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(Yfgm h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End Qc7x.
Module Qc7y.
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
Import Qgx Qas QT Qem QaF QaU Qxf QQ QbM Qbz Qbd Qaz QJ QN Qap QuN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import QKo QDD QJl FirstDirectRows QzC Qao QaK Qby Qay QaE Qa9.
Import Qaj Qab Qf6 QfN QbTB Qc7x Qfs QbE QGK QbW Qwi QZ Qaa.
Theorem YhY2 {F}(s t:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first kb:mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l/\Yae s ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l/\Yae t ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 93)))).
pose proof(Yhb s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRU h bs pl rows n bo arr tx log builder msg fence first ev kb(YRT h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w 93))=(r,z) ->Yah r ->placeP z ev rec l/\Yae z ev).
{ intros z r Step Good.
refine(YzY(YaY s(n2w 93))z _ _ _(fun x=>placeP x ev rec l/\Yae x ev)r tstore_route(Yxw _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq;exact(YhXz x y ev rec l Eq).
- intros y o Body Flow.
exact(YhY1 h y bs pl rows n bo arr tx log builder msg fence first ev rec kb l o Ms Ready(proj1(proj1(proj1(proj1 Live))))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
split.
2:{ refine(proj2(YdcZ s t ev rec _ Fetch Ms Fr Gap(conj(proj1(proj1(proj1 Live)))(proj2 Live))_ Run)).
intros z r Step Good;destruct(Action z r Step Good)as((St&_) &Buf);exact(conj(proj1 St)Buf). }
set(en:=YaY s(n2w 93)).
rename Ms into M;rename Run into Call.
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t(n2w 93)kk(proj1 M)Fetch Call W)as(z&j&Cost& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj1(Action z _ Run Logic.I)).
- destruct(proj1(Action z _ Run eq_refl))as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End Qc7y.
Module Qc7z.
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
Import Qlz Qnd Qas QT QaF Qaa QfC QQ QaH Qbz Qbd QwD QJ QN QaT Qao Qat Qe0 Qc7s Qc1n QsY QdU Qma QeC QAt QgC Qsf Qfs Qgz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qlz.
Theorem YhY3 {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:mapped s ->evaluate(Yz,s)=(None,t) ->nested_frames root stack((ev,rec)::tail) ->Yn s hp ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfm s t bs tx msg fence first -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeO s p b len ->forall x,YC b len x ->memory t x=memory s x) ->placeP t ev rec l ->Yei s t ev rec -> (forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp(Stack&Pack&_) (owns&R&Own)Pass Heap(Exec&Place)Obs Hot.
pose proof Pack as(Act&Tl&_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_).
assert(High:forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
{ intros x H;apply Obs;split;[now right|intro E;rewrite E in H;rewrite Yo in H by(pose proof(w2n_lt ev);lia);lia]. }
assert(Keep:forall p r,List.In(p,r)((ev,rec)::tail) ->forall x,Yev s p x ->memory t x=memory s x).
{ intros p r I x Cell.
assert(Full:YcF s p r)by exact(Yf8Z s ev rec tail Act Tl p r I).
assert(Pr:YH p).
{ destruct I as[E|I];[injection E as<- <-;exact Fr|exact(proj2(Ymd _ _ _ _ _ N p r I))]. }
destruct(Yf8I s p r hp(Yfi s p r Full)Hp Pr x Cell)as[H|H].
- destruct(YK6 s p r hp x(Yfi s p r Full)Pr Hp Cell H)as(b&len&Seg&C).
exact(Heap p r I b len Seg x C).
- destruct I as[E|I].
+injection E as<- <-;apply Hot;[exact Cell|pose proof(YcS s ev rec Stack);lia].
+destruct(Ymd _ _ _ _ _ N p r I)as(A&_);apply High;lia. }
split.
- split;[exact Exec|split;[|exact Place]].
exact(YUv s t root stack ev rec tail hp N Pack Hp D(YhOK s t M Run) (Keep ev rec(or_introl eq_refl))High(fun p r b len I=>Heap p r(or_intror I)b len)).
- split;[|exact Obs].
destruct(Pass owns R)as(more&T&Add).
exists more;split;[exact T|].
intros p r I b len Seg.
pose proof(YfGq s t p r b len(Yf8Z s ev rec tail Act Tl p r I)(Keep p r I)Seg)as Old.
destruct(Own p r I b len Old)as(O&B);exact(conj(Add b len O)B).
Qed.
Theorem YhY4 {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:mapped s ->evaluate(Yz,s)=(None,t) ->nested_frames root stack((ev,rec)::tail) ->Yn s hp ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->protected_regions s t bs tx msg fence first ->placeP t ev rec l ->Yei s t ev rec -> (forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp Inv Chain(Pass&Safe)Place Obs Hot.
refine(YhY3 s t root stack ev rec tail l bs tx msg fence first hp M Run N Hp Inv Chain Pass _ Place Obs Hot).
destruct Chain as(owns&R&Own);intros p r I b len Seg x Cell.
destruct(Own p r I b len Seg)as(A&B).
exact(Safe owns R b len x A B Cell).
Qed.
End Qc7z.
Module Qc80.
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
Import QY2 QbNE QDp Qc7s Qas QZ QT Qag QYJ QSn Qayw Qayv QDD QaF Qao Qayy Qzy QaE QaxN Qfs QQ Qbd Qac Qai Qcn Qaf Qc4 QJ Qab QY QaxM QN QG QaT QdJ Qaa Qc7w QbTB Qc7y Qc7z QbYa QUP QfC QwD Qem QsY QbE Qbz.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YhY5 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya7 s ev rec ->Yb8 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->nested_frames root stack((ev,rec)::tail) ->YdK s ev ->rj_inv s ev rec tail l bs tx msg fence first s ->Yae s ev ->rj_inv s ev rec tail l bs tx msg fence first t/\Yae t ev.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL Layout Fetch Call N Align(X&C&_)Buf.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
assert(Floor:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeW9 input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGw;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as<-;rename K0s into Key.
destruct(YLN input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&HiKey).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof X as(Exec&Packet&Place).
destruct(YhY2 s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb Ms Fr Gap(conj(conj Exec Place)Buf)R Key Low88 ltac:(lia)Before After Journal Cap K0 Order Fetch Call)as(Post&Bt).
destruct(YgEg s t ev rec bs pl rows n bo arr tx log builder msg fence first kb Ms Fr Gap(conj Exec Align)R Key Low88 ltac:(lia)Before After Journal Cap K0 Order Fetch Call)as((_&Obs) &_).
split;[|exact Bt].
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n hp<=scratchStart)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Packet)as Full.
assert(KeepOwned:forall x,Yev s ev x ->scratchStart<=w2n x ->protected_regions s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YFC s root stack ev rec tail l hp N X Hp Top x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YzP s ev rec hp x(Yfi s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Top;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(YhXy input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x D M Base Sys Path Time U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)). }
refine(YhY4 s t root stack ev rec tail l bs tx msg fence first hp Ms Call N Hp X C _ Post Obs(fun x A H=>proj2(KeepOwned x A H))).
destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj1(KeepOwned(ev+n2w 88)%w _ ltac:(rewrite Off by lia;change(scratchStart<=w2n ev)in Pf;lia))).
left;exists tab;split;[exact Name|now left].
Qed.
End Qc80.
Module Qc81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qnd QeQ QmI Qjl Qbre QDp QbWT QcI Qas QZ QT Qan QaF Qcp FrameIterationWork Qa4 QbT Qam QaG Qah Qcm Qzy Qbq QaR QQ QaH Qb6 Qac Qai Qaz QlQ QJ Qab QY QN QG Qap QdJ.
Import Qbv5 Qc80 Qep QbXz QYJ Qaw QaE QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import Ast.
Import ListNotations.
Lemma YhY6 input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrc head edge ->Yb8 x tx ->Yln x ->FLOOKUP(globals x)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(n2w 93)) ->Head y/\YbZ start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Meter Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Ix0&W0&_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(Yh5V input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
destruct(Y4x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yfe x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yac guestAst _ s0 D)as Base.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in TimeSys;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Fen:Yb8 en tx).
{ apply(Yih x en tx Fields);intros;reflexivity. }
pose proof(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof Len as(ws&item&items&_&_&_&_&_&_&Rows).
split.
- refine(YhY5 input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb root stack tail l D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1(proj1 J)))Fen Key Kpl PL Len Fetch Call N _ J Buf).
destruct Meter as(base&credit& (_&e&r0&Ev&_&Align&_) &_).
change(YF en e)in Ev;unfold YF in Ev;rewrite E in Ev;injection Ev as<-;exact Align.
- split.
+exact(YhCw input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1 J))Fen Rows(Y4x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))Fetch Call).
+right;intros old Ro.
assert(FloorT:forall tab,Yl en tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fen(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
exact(proj1(YgPF input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower first(n2w 0)address lo old D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1(proj1 J)))FloorT Ro Fetch Call)).
Qed.
End Qc81.
Module Qc82.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd QeQ Qbut QmI Qbuv QDp QT Qan FrameIterationWork Qa4 QaE Qbq QaR QaH Qb6 Qbd Qai QJ QN QG QdJ.
Import Qbvl Qbv6 Qc81 QYJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhY7 start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrc head cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Yb8 x tx/\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yeu=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhDv start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhCx ->YhDv start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhCj.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap PL Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)93)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(YhCy _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(YhY6 input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo D U P Sys Path Time Floor Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Fields Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qc82.
Module Qc83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbpr Qgj QT QdE QU QcR FrameIterationWork Qa4 Qbq Q6i QaR QaH Qb6 Qaz QaB Qbps QJ Qab QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
  Theorem YhY8 {F}(head mid b ep last:state 64 F)rv:code head=Yi ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->reached driver head Ybo mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,b) ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->evaluate(Ygg,ep)=(None,b) ->exists z,Qbq.driver_prefix head z/\Yan Yar z=true/\Yj z=Yj b/\clock z=clock b.
Proof.
intros C Drive Hit Done Run Epi Arm.
destruct(Yh2q head mid C Hit)as(x&Past&On&Sel).
set(z:=YcU(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YR,dec_clock x)=(None,z)).
{ unfold z.
change YR with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YeC Ybo)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(YeC,?st)]=>change(evaluate(YeC,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
assert(Guard:eval z Yar=eval x Yar).
{ pose proof(YfQ6(strlit "go")YeC eq_refl _ _ _ Sel Logic.I)as K.
pose proof(YfQ6(strlit "go")QdE.epilogue_call eq_refl _ _ _ Epi Logic.I)as Ke.
pose proof(YfQ6(strlit "go")Ygg eq_refl _ _ _ Arm Logic.I)as Ka.
unfold z;cbn[Yar eval];unfold YcU;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals(dec_clock x))(strlit "done"));rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;rewrite Ka,Ke,K;cbn[YaX set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(prefix_next head x z Past On Step)as Next.
exists z;split;[exact Next|split;[|split;reflexivity]].
destruct(YaB YE driver head)as(k&Work).
destruct(Yai8 _ _ _ _ Drive Work)as(fin&j&Trace&_).
destruct(Yh2k head fin z j Trace Next)as(cost&Rest).
inversion Rest;subst;try assumption.
destruct(Yfe x On)as(w&G&Pos&_).
match goal with H:eval _ Yar=Some(ValWord(n2w 0)) |- _=>rewrite Guard,G in H;injection H as EqW;contradiction end.
Qed.
End Qc83.
Module Qc84.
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
Import Qc83 Qbpr QnK QbRv QmI QzT Qui QcI Qas Qgj QdE QU Qe0 Qcu QfK QAx FrameIterationWork Qa4 Qbq QaR QaH Qbz QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=YhL(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition YhY9(start:state 64 F) (x y:state 64 F):Prop:=forall ep,evaluate(QdE.epilogue_call,x)=(None,ep) -> (G ep ->Live ep ->YkR x ep ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo x Ygg ep ->evaluate(Ygg,ep)=(None,y) ->YbZ start y -> (exists next,Qbq.driver_prefix head next/\Yan Yar next=true/\ Yj next=Yj y/\clock next=clock y/\ Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)next) ->forall en,Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->G en ->Live en ->YkR x en -> (forall z rv,evaluate(Qcu.finish_body,en)=(Some(panSem.Return rv),z) ->Yj y=Yj z ->Yg9H head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y) /\ (forall z exn,evaluate(Qcu.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg85 en \/Yg9H head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y)).
Theorem YhYA start x y last rv lower:code head=Yi ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->reached driver head Ybo x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->lower<=clock last -> (forall pre,Qbq.driver_prefix head pre ->Yan Yar pre=true ->lower<=clock pre ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre/\YbZ start pre) ->YhY9 start x y ->Yg9K head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros C Run Hit Done Body Time Prefixes Sites ep Epi Ge Le Prot Kind At Arm.
destruct(YhY8 head x y ep last rv C Run Hit Done Body Epi Arm)as(z&Trace&On&Eq&T).
pose proof(Yh2m head z lower ltac:(rewrite Run;exact Time)Trace On)as Strict.
destruct(Prefixes z Trace On ltac:(lia))as(Sep&Bank).
pose proof(Yt9 start z y(eq_sym Eq)ltac:(lia)Bank)as By.
split.
- destruct By as(ev&rec&tail&root&stack&X&Nest&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;exact(conj Fr(conj(YcS y ev rec X)(conj Gap(proj1 X)))).
- refine(Sites ep Epi Ge Le Prot Kind At Arm By _).
exists z;auto.
Qed.
End Finish.
End Qc84.
Module Qc85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb4l Qgx QcI QEH Qb2 QT Qag Qaw Qan QaF Qa4 QaG QmA Qbq QaR QQ QaH Qbd Qac Qai Qb5 QJ Qab QsB QY QN QGE QG QFx Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import QbTj QbVj QbRv QmI Qc84 Qjl Qe0 Qbz.
Theorem YhYB input ctxt s0 k sys head s t lower v hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yn s hp ->w2n hp<=w2n Yy ->Ycr s ->Ynd s v ->eval s Yaq=Some(ValWord(n2w v)) ->evaluate(Yz,s)=(None,t) ->Ycr t/\ (forall key,List.In key Yjb ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\ (forall key,List.In key Qb4l.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start main M U P Root Path At Time Prefixes H Lim(child&r&Fr&Lo&Gap&E' &R' &_)Kind Fetch Call.
pose proof(Yac guestAst _ s0 D)as Base.
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time Prefixes)as(Arena&_&rt&stack&ev&rec&tail&l&_& (X&_) &_&Buf).
pose proof(proj1 X)as(E&R&_);unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgE3 input ctxt s0 k s t v ev rec hp D Site Kind(YUk start s M Base Site)Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St&Keys&W).
destruct memory_route_keys as(KT&KF&KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+exact(Keys key I).
+exact(Yap _ _(proj1 accounts_key_preserved)(Yz,s)(proj1 Ms)KA _ _ Call).
+exact(Yap _ _(proj1 system_account_index_name)(Yz,s)(proj1 Ms)KF _ _ Call).
- split;[exact(Yap _ _(proj1 system_keeps_builder_globals)(Yz,s)(proj1 Ms)KT _ _ Call)|].
exact(conj(YT4 s t _ Ms Fetch(YgK0 s v Kind)Call)W).
Qed.
Import Qui QzT.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Theorem YhYC start x y z:Qbq.driver_prefix head z ->Yan Yar z=true ->Yj y=Yj z ->clock y=clock z ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z ->YbZ start z ->YhY9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y ->Yg9K head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros Trace On Eq T Sep Bank Sites ep Epi Ge Le Prot Kind At Arm.
pose proof(Yt9 start z y Eq ltac:(lia)Bank)as By.
split.
- destruct By as(ev&rec&tail&root&stack&X&Nest&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;exact(conj Fr(conj(YcS y ev rec X)(conj Gap(proj1 X)))).
- refine(Sites ep Epi Ge Le Prot Kind At Arm By _).
exists z;exact(conj Trace(conj On(conj(eq_sym Eq)(conj(eq_sym T)Sep)))).
Qed.
End Finish.
End Qc85.
Module Qc86.
Import QcY Qd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QVg QbFU Qlz Q73 QgL QbVr QbjL QFG QzT Qbh3 QdA Qbk3 QbjT QbgK Qui Q3e QFj Qas QZ QT Qky Qan Qvx Qaa Qah QqO QaE Qgo QaU QsY QdH QdD QQ Qw1 Qa9 Qbz QeY Qac Qai Qb5z QJ QaV QY QN Qkl QG QLm QdJ Qd3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhYD input ctxt s0 k sys h t r lower head root stack ev rec tail l bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first cm target address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Rows:=fun x:state 64 HostMemory=>YbL x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yct bs tx msg fence first h target ->Yb8 h tx ->let P:=fun s=>G s/\Rows s/\Yfm h s bs tx msg fence first/\ rj_inv h ev rec tail l bs tx msg fence first s/\ Ye0 s bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start builder G Rows main body Sys At U V Time Sponge Nib OriginHead Order PL B After O BA LowDir N Lim C Target TK Fields P Live Run End.
assert(Floor:w2n YG<=w2n bs)by lia.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(_&_&_&J0&Ix0&_).
refine(Yglb body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Gx&Rows0&Rec&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y F Gx)|].
split;[exact(YcX x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After F Rows0)|].
split;[exact(Yvp h x y _ _ _ _ _ F Rec)|].
exact(conj(Yj0 x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkI x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (ex_intro _ a(ex_intro _ b(proj2(Yhl x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Gx&Rows0&Rec&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
destruct(Yub stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[exact(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (YeuU stmt x y fuel o Check Mx Call Flow)Words Gx)|].
split;[exact(YfeV stmt x y ev rec fuel o bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Check Mx Fr St Call Flow B After Rows0)|].
split;[exact(YgM7 stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(Yue x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (ex_intro _ a(ex_intro _ b(proj2(Ytm stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid&Fee&Eq)Key(Gx&Rows0&Rec&J&Ix&a&b&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfq en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
destruct TK as[Sep|TK].
{ assert(Mode:Yem en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YpT en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygr en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split;[exact(YgqA input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v D M Sys Visit U V Gx PL B ltac:(lia)O BA LowDir Sponge Nib OriginHead Kp Kb Key Get ltac:(lia))|].
split;[exact(YgKB input ctxt s0 k en z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor B After target Kp Kb Key Rows0)|].
destruct(Y9u input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split;[exact(YqA h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YPL input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(YfZE input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I&Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:Yb8 en tx).
{ apply(Yih h en tx Fields).
intros spec I;pose proof(YDe spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Yub YsC h mid ev rec 2%nat None eq_refl(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YT1 h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YlY en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(Ygj1 input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&Linked&_&Protected&Pass&Marks&Words).
pose proof(Ygla en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split.
{ refine(proj1(YgqK input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target v D M Sys Visit U V Gx _ PL B After O BA LowDir Sponge Nib OriginHead Kp Kb Key Get ltac:(lia))).
destruct Rows0 as(prior& (rn&State) &Bound);exists prior;split;[exists rn,items;exact State|exact Bound]. }
split;[exact(YgrB input ctxt s0 k lower sys en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items target v D M Sys Visit U V Rows0 B After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(YqA h en z _ _ _ _ _ Rec _);intros owns Own;exists owns;exact(conj(Pass owns Own)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End Qc86.
Module Qc87.
Import Qno.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz Q73 Qnd QzT Qbfu QdA Qui QbNE Qc86 QFj Qas QZ QT Qky Qan QzJ Qvx QaF QaG QqO Qzy QaE Qos QdD QQ QaH Qac Qai Qb5 Qcn QJ QY QN QG QdJ Qd3 QbTj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhYE input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->G s ->Live s ->Ye2 bs tx msg fence first s ->G t/\Ycr t/\Live t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low Fetch Call Before(prior& (rn&items&State) &Floor)Ready.
pose proof(Yka input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(_&_&root&stack&ev&rec&tail&l&N&X&C&_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(proj1 Ready ev E)as(cm&target&Ptr&Tgt&Key&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(Keep:forall x y,YVo x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->G x ->G y).
{ intros x y[Eq|(Mx&Dm&Byte&Keys&Idx)]Words Gx.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx Words Gx). }
assert(Result:YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\G t/\Ya7 t ev rec).
2:{ destruct Result as((next& (count&End) &Bound) &Gt&StT).
split;[exact Gt|split;[exists ev,rec;auto|exists next;split;[exists count,items;exact End|exact Bound]]]. }
refine(YfvQ G Keep main sys s t ev rec 71 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items(or_introl eq_refl)Hit Fetch Ms Fr Gap Lo B After _ Call).
intros h y result Visit Eq Run Good.
pose proof(f_equal(@memory 64 _)Eq:memory h=memory s)as Mem.
assert(RegH:Yfm s h bs tx msg fence first).
{ refine(Yvp s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:Yb8 h tx).
{ apply(Yih s h tx(proj2(proj1(proj2 Before))));intros;unfold Yl;now rewrite Mem. }
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Before)as Gh.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After Eq(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as Rh.
pose proof(Yj0 s h h root stack ev rec tail l bs tx msg fence first N Eq(conj X(conj C(fun addr _=>f_equal(fun st:state 64 HostMemory=>memory st addr)(eq_sym Eq)))))as J.
assert(Id:Yfm h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(YhYD input ctxt s0 k sys h y result lower head root stack ev rec tail l bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first cm target address lo items D Sys Visit U P Time Sponge Nib OriginHead Order PL B After O BA Low N Lim ltac:(unfold Yl;rewrite Mem;exact Ptr)ltac:(unfold Yl;rewrite Mem;exact Tgt) (Ymo bs tx msg fence first s h target RegH Key)FieldsH(conj Gh(conj Rh(conj Id(conj J(conj(proj2(YkI s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))) (ex_intro _ a(ex_intro _ b(proj2(Yhl s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))))))))))Run Good)as(Gy&Ry&_&Jy&_).
exact(conj Ry(conj Gy(proj1(proj1(proj1 Jy))))).
Qed.
End Qc87.
Module Qc88.
Import QcY Qd1.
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
Import QCT Qbn9 QbnB QEk QbnC QbnD QbgD QEE Qbg7 QbnK Qbg6 QbmM QT QiS Qan Qaa Qbj QaG Qah QbJ QQ Qac Qai QJ QaV Qab Qaj QY QN Qdf QG Qk5 QE5 QbnM QbnN QbnP QbnQ QbnL QDp Qbkj Qbkk Qas QaE Qae Qbz3 Qbz4 QbyJ Qbz6 QzT Qui Qby0 Qd3 QbWX Qb2 QeD Qag.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yof origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhYF head cell dir floor packet stop parent sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybl en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybl,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Y0n pre en bs tx msg fence first ->Ygxw en t rec ->memaddrs t=memaddrs en ->be t=be en ->let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped pre ->G pre ->YF origin parent ->YfY origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->Y3M start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals)Dt Bt G Mpre Gpre Parent Packet L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final t(YI _ _ _ _ Run Mi) (eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))_ _ _ _).
{ intros;now rewrite(f_equal snd End:globals t=globals final). }
{ now rewrite(f_equal snd End:globals t=globals final). }
{ intros;now rewrite(f_equal fst End:memory t=memory final). }
refine(YhJk head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygic pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yj p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yn entry hp).
{ unfold Yn;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(Ygxu origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(Gp:G p).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E).
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre entry Mpre(eq_trans Di Dom) (eq_trans Bi Byte)_ _ _ Gpre).
- intros key I0;rewrite(Keys key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- assert(Check:forallb(Qag.entry_ok(Yag true)YhP)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(K:keeps_key(Yag true)YhP Ybl=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _ Check _ _ _ _(proj1 Me)K At)),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a Bound;rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(YhIS pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first head cell dir floor packet stop parent sys input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(proj2(YhJn pre bs pl rows n bo arr tx log head buf cell dir floor packet stop msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Before After FP FB(conj Seed Gp)Body Flow TimeP _(YhJi pre bs pl rows n bo arr tx log buf msg fence first head cell dir floor packet stop input ctxt s0 k p child sys D Sys HeadPath Visit A Fr Low Front Input PL Before After ltac:(lia)ltac:(lia)BA FB))).
- change(Yhw(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y2p input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(proj1(Frame site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End Qc88.
Module Qc89.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QbeS QbeU QPc Qbbr Q3q Q7I Qc1E QPb QdA QFa Qbmv QbYc QDp QbWT QbYi Qas QyV QT Qe0 QbW Qan Qao Qbo QaG Qfo QbE Q62 QaE QaU Qbn Qml QaM QQ Qa9 Qai Qb5 QJ QaV Qab Qaj QY QN QG Qay Qk5 Qar Qa6 QzT QbyD Qui Qb2 QeD Qag QbyX QbWX QbyQ Qd3.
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
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhYG head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo -> (forall pre u en mid val,evaluate(before_mark Yb5(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb5 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybl en ->YF en ev ->Yx en=Yx u ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFD u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->G mid) ->G t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycr t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YPT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb5(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre/\YhIe head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YhIq s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Closed:forallb(Qag.entry_ok(Yag true)YhP)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Reject:forall pre result,evaluate(before_mark Yb5(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre ->G pre ->YsR pre t ev ->G t/\Ycr t).
{ intros pre result Pre Fl((Watch&_) &_)L Tail.
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykh ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdC in Eq;cbn[Ykh List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split.
{ refine(YhIK head pre t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(YI _ _ _ _ Pre Mh)L Path _).
assert(K1:keeps_key(Yag true)YhP(Yh f0)=true)by(unfold f0;destruct Op as[->| ->];vm_compute;reflexivity).
assert(K2:keeps_key(Yag true)YhP(before_mark Yb5(Yh f0))=true)by(unfold f0;destruct Op as[->| ->];vm_compute;reflexivity).
exact(eq_trans(Yap _ _ Closed(Yh f0,h)(proj1 Mh)K1 _ _ Exec) (eq_sym(Yap _ _ Closed(before_mark Yb5(Yh f0),h)(proj1 Mh)K2 _ _ Pre))). }
exists ev,rec;auto. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(YgeN h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L&Q).
destruct(Reject t _ Early eq_refl LiveP(YhIh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t Q)(Y0w t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&Record&L&Q).
pose proof(YhIh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(YsR pre t ev))as[Tail|No].
{ destruct(Reject pre None Run I LiveP Gpre Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybl en ->YZ en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(Ywc input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
pose proof(YaP _ _ _ _ A)as T.
destruct(evaluate(Ybl,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Ygec f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid t Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End Qc89.
Module Qc8A.
Import Qno.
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
Import Qbdl Qnd Qb8R QPc Qbym Q19 Qbdv Qbdt Q7I QbcB QEk Qc26 QPb Qbds Qbfw Qbg4 Qbfu QbnS QEE Qbg6 Qbg8 QbYl QDp Qbdi Qro Qas QT QbW Qan QaF Qbj QbN QaG Qfo Qzy QaE Qos Qbn Qml QQ QaH Qbd Qac Qai QJ QaV Qab Qaj QY QN QG Qay Qar Qbkj QbWX QbnR QE5 Qc88 Qc89 QbzJ Qby0 QzT Qd3 QbTj Qbms.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhYH cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->Y3M start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs.
destruct(Ygx5 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhK3 head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):YkB s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkO bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhYG s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target SP Nib(Yka input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact E).
assert(Flow:YaZ(@None(result 64)))by exact Logic.I.
pose proof(YPT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygd3 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YgiT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(Ygd0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygcy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YgYS s bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRx s bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(YgcU s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ AtEn))as Clock.
assert(Aen:YZ en).
{ refine(Ywc input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(YeB pre en ev rec Same Stack)as St.
pose proof(YUn _ _ _ _ Up(YQK _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaH pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y9m s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y6F pre bs pl rows n bo arr tx log buf address msg fence first lo labels Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(Y1X s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YBk en).
{ refine(Y5I _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(Y0m h pre u ev(Yax op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(YgiP pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YUw h pre u en ev(Yax op)target bs tx msg fence first Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.
assert(BaseLow:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Floor;lia).
assert(Initial:Yof s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(Ygxy pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
exact(YhYF pre bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop ev sys input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt(YI _ _ _ _ Exec Mh)Gpre E Good L0 PL BO BA FL Nib(Yka input ctxt s0 k sys driver head D Root Path) (ex_intro _ driver Path)Inp FP FB).
Qed.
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
Import Ast HostMemory.
Import QCi QPc Qbbr Q7I QPb QbyC QFa Qbmv QbYc QbYb QDp QbWT QbYi Qas QT Qe0 QbW Qan Qao QaG QbE QFI Q62 QaE QbJ QaU QbDw Qbn Qml QaM QQ QbM Qjy Qa9 Qac Qai Qb5 Qqp QJ QaV Qab Qaj Qly QY QN QG Qay Qk5 Qar Qa6 QzT QbyD Qui Qb2 QeD Qag.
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
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhYI head cell dir floor packet stop input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(forall pre result,evaluate(Ydw(Yh f0),h)=(result,pre) ->YaZ result ->G pre) -> (forall pre en mid,evaluate(Ydw(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybl en ->Ymv en ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->(exists v,r=Some(panSem.Return v)) ->Yj t=Yj mid ->G mid) ->G t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycr t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout G Catalog Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YhIJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(Ydw(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Closed:forallb(Qag.entry_ok(Yag true)YhP)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Reject:forall pre result,evaluate(Ydw(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre ->Layout pre ->YsR pre t ev ->G t/\Ycr t).
{ intros pre result Pre Fl((Watch&_) &_)L Tail.
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykh ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdC in Eq;cbn[Ykh List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split.
{ refine(YhIK head pre t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(YI _ _ _ _ Pre Mh) (Catalog pre result Pre Fl)Path _).
assert(K1:keeps_key(Yag true)YhP(Yh f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
assert(K2:keeps_key(Yag true)YhP(Ydw(Yh f0))=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(eq_trans(Yap _ _ Closed(Yh f0,h)(proj1 Mh)K1 _ _ Exec) (eq_sym(Yap _ _ Closed(Ydw(Yh f0),h)(proj1 Mh)K2 _ _ Pre))). }
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(Ylp(Yh f0))=fst(Ylp(Ypv op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgC[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Yh f0)))QFI.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaP _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfR2 op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid t(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(Catalog pre None Run I) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgQt en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre None Run I LiveP L(YgQz h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:G t/\Ycr t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfR3 op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t _ Early eq_refl LiveP L(Y0w t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya8 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywc input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre None Run I LiveP L(YgR5 h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QbGF QbGV QbGQ QbBa QT QbGI Qag QtE QbG6 Qan Qao QbA QaW QaG QbGr QMG QbGB Qbg QrX QbGP QbGO QbGq QbGW QbGY QbGi QbGj QbGt QbG5 QbG1 Qf2 QZj QIB Qko QbGJ QbFw Qaf Qaq QJ QbGZ QbGc QL6 QMW QY QN QbGC QG Qvk Qae Qcs Qwc.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name:List.In name Yfb9 ->name=YfbO \/List.In name YfbT \/name=Y0a \/name=YYT \/name=pR \/name=mR.
Proof.
unfold Yfb9,YfbO,YfbT,Y0a,YYT,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.
  Import Qbyy QBe Qgu.
Theorem YhYJ input ctxt s0 k f s head child bs hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh f)s -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yh f)s(Yh guestFn_frame_start)head ->YF head child ->YH child ->w2n YG<=w2n bs ->YNJ start bs ->Yif start bs ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->YfaA head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Key Digits Ptr High Above Bound.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGB.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:Yfu Yea ProofBatch0085.QbGB.Yfai ProofBatch0085.QbGB.Yfaj(Yh f)=false)by(destruct Kind as[->| ->];assumption).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc3 Yea _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhJb input ctxt s0 k st bs D InitAt Key Digits)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YJ _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YHZ head(w2n a)).
{ refine(YfaV _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(Yfcu head hp a(YJ _ _ C _ _ Root) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YF entry child)by(unfold YF;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YHZ handler(w2n a))by(unfold YHZ;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YNT p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeOg input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qf2.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaI entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yh guestFn_frame_start)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeRg input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfaW head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YFa entry h x pad)by(unfold YFa;rewrite G;exact RG).
assert(B:Qf2.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaT entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Yft(Qf2.bodyof b2R)handler a).
{ refine(Yfb3 entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof b2R,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(YfbA name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _ YeOn _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,reached(Qf2.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfbN YfbR kzg_in entry actual als art child a(proj1 kzg_check)YfbS M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yfbl entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfbx entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeOk input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfc9 entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfcR entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfFA input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry) (call_child p entry _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yai _ _(YHI _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfcm entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YlA;lia. }
assert(Full:Yft(Qf2.bodyof name)handler a).
{ refine(Yfb8 entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
Import Qbdl Qby7 QZ QT Qag Qan Qaa Qfo Qah QbJ QQ Qac QbFw Qaf QJ Qbu QY QN QG Qk5 Qae.
Lemma YhYK input ctxt s0 k op h en t ev rec tail root stack ws hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh(Yax op))h -> (op=244 \/op=250) ->reached(Yh(Yax op))h Ybl en ->Ygci en t ev rec tail root stack ->YNJ(set_clock k s0)ws ->Yif(set_clock k s0)ws ->w2n YG<=w2n ws ->Yn en hp ->w2n hp<=scratchStart ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path(entry&last&child&cr&cm&out&At&Run&Back&Active&Cur&Fr&Lo&Gap&_&_&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low)Key Digits Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YeV input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
assert(Hp:Yn entry hp)by(unfold Yn;rewrite Keys;[exact Heap|left;reflexivity]).
pose proof(YhYJ input ctxt s0 k(Yax op)h entry child ws hp a D Site Kind Reach Active Fr Front Key Digits Hp Hi Above Below)as Keep.
assert(Link:Y8(memory entry)child 112=cm).
{ unfold Y8;unfold Yl in Ptr;rewrite Ptr;reflexivity. }
refine(YfaC entry last child cr out a(path_mapped _ _ _ _ M Root)Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qc8C.
Module Qc8D.
Import Qc8C Qb8U Qb8V Qbz1.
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
Import Qnd Qb8R Qbym Qc3k QaH Qbd.
Import Qbdm Qbdl QbdX QbwM Qbd8 Q19 QmI Q7I QbYu QbdA QbwN QbnD QbdY QbdZ QbwO Qbfu Qbg1 QFa QVX QbYl Q8s Qbbi QbwP QSu QDp QbWT Qbmh Qbm7 QbwQ QbdT Qbdi Qas QZ QT QbW Qan QaF FrameIterationWork Qbj QbN QaG Qfo Qzy QaE Qos Qbn QQ Qbz Qac QhM Qai QJ Qab Qly QY QN QG Qay.
Import Qbmu Qbn4 Qbee QPc QaV Qad Qae.
Import alignment.
Import Parameters.
Import Qc8B QbzJ Qby1 Qby0 Qby8 QzT Qaa QbTj Qbms.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhYL cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in w2n pl+64<=w2n bs ->Y3M start pl ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence -> (forall h pre result,reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Ydw(Yh(Yax op)),h)=(result,pre) ->YaZ result ->G pre) ->G t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim)G PL Input Low O BA FB Pre.
destruct(Ygx5 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhK3 head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhYI s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) (fun pre result=>Pre h pre result Hit Eq)_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Gpre(value&Result)ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygau input ctxt s0 k sys s s op lower bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(Ygar s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgRp s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgRZ s bs pl rows n bo arr tx log buf address msg fence first lo start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout(ex_intro _ aa(ex_intro _ ak L))h(Yax op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(YgcU s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(Ywc input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(YeB pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:YpD en ev rec).
{ unfold YpD,Yl;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YUn _ _ _ _ Up(YQK _ _ _(proj1(proj1(proj2 X))))). }
pose proof(Ygc4 en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaH en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhF pre en ev rec _(eq_sym(f_equal fst Data)) (Y9m s pre ev rec tail root stack Chain N Up)))). }
pose proof(Ygcj en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(YhI4 en mid _ Men Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yn mid stop).
{ change(Yn(Yj mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ygf7 en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Keep:forall p,w2n pl<=w2n p ->w2n p+8<=w2n top ->memory mid p=memory pre p).
{ intros p Above Below.
rewrite(f_equal fst Data:memory pre=memory en).
exact(YhIF input ctxt s0 k op h en mid ev rec tail root stack pl top D GlobalHit Op Reach Entry Input SP He HighTop p Above Below). }
pose proof Cache as(_&_&_&ptr&_&_&_& (Hptr&_&_&AboveTx&_&_&_&FirstTop&_) &_).
unfold Yn in Hptr;rewrite Htop in Hptr;injection Hptr as<-.
pose proof(w2n_lt top).
destruct Cache as(_&_&_&hpC&oldC&freshC&warmC&Runtime&_).
refine(YhJe head pre mid top stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(YI _ _ _ _ Prefix(path_mapped _ _ _ _ M GlobalHit))Htop Hz Al(conj Growth Lim)_ _ _ Before ltac:(lia)Low O BA FB _ _(ex_intro _ hpC(ex_intro _ oldC(ex_intro _ freshC(ex_intro _ warmC Runtime))))Gpre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros;apply Keep;lia.
- intros watcha[watchEarly|(watchSmall&watchBound&watchFront&watchWork&_)].
+destruct watchEarly as[<-|[<-|[<-|[<-|[]]]]];apply Keep;rewrite Yo by lia;lia.
+destruct(proj1(Yf0C input ctxt s0 k sys driver head watcha D Root Path)watchWork)as(Dig&KeyA).
rewrite(f_equal fst Data:memory pre=memory en).
exact(YhYK input ctxt s0 k op h en mid ev rec tail root stack watcha top D GlobalHit Op Reach Entry KeyA Dig watchFront He HighTop watcha(N.le_refl _)ltac:(lia)).
Qed.
End Qc8D.
Module Qc8E.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QbwV QbYf Qbbr QbWk Q7I QbcB QPb QYM Qbd3 QbdY QFa QVX Qbmv QI2 QbYd QbYe QSu QN5 QbwZ QDp QbWT QbYr Qas QZ QT QkX Q0w QDd QbW Qao Qb9 QbE QaE Qfs Qbn Qqh QdH Qml QQ QfP QeY Qac Qaq QJ Qab Qaj Qly QN QG QCI Qak QAR QbS4 Qar Qa6 QbyQ QaU QaG QbyR Qui QzT.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhYM head cell dir floor packet stop start h pre f0 r ev rec kb: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yj h=Yj s ->evaluate(Ydw(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->YgRv s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygc5 bs pl rows n bo arr tx log buf msg fence first h f0 ev ->let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Q:=YhIe head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\Q x in w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s -> (forall site args x p ls rt v z,mapped x ->Yae x ev ->YZ x ->YaC x ev rec ->YN site(strlit "extend_memory")args ->reached QG.entry_call start site x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yah v ->G x ->G z) -> (forall args x p ls rt v z,mapped x ->YH ev ->YF x ev ->YkB x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGu(set_locals ls(dec_clock x))ev ->G x ->G z) -> (forall site args x p ls rt v z,YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydw(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack LayoutS Init Safe Price G0 Q0 Layout PL FL O BA FB Gs Expand Warm Lookup Seed.
pose proof(YhIg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YhIf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YhIh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\Ymq s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx&Qx) &T);exact(conj(conj(Y0u start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((Ylr s pre bs tx msg fence first ev rec a/\Extra pre) /\Yae pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z -> ((Ylr s z bs tx msg fence first ev rec a/\Extra z) /\Yae z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgX YgC _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(YhFX start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (Expand site' args x p ls rt v z Mx Bf Ga(proj1(proj2 Wa0))Hc Root Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(Yrd s x z rec Rx(Y6w start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YY3 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6i _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ym0 in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeZ f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(Ydw(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YGc bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygc7 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGu(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\YfX opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgRX opcode h x site args Op Mh Visit Here _).
destruct(wmark(Yhu opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y82 x ev ls Fr(proj2(proj2 I0))).
exact(YgR0 opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6N s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgRd x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ split;[exact(YhFY start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (Warm args x p ls rt val z Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Enter Body Key(HereQ x(proj2 Lx0)))). }
2:{ exact(Yrd s x z rec Rx(YTp x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydw(Yh f0))h Yjt en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YhIj en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ split;[|refine(ShiftQ u y _(proj2 Su))].
2:{ refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
refine(Y0u start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _) (proj1 Su)).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Mu My Fresh(Lu&Ru&Su);split.
-- exact(YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhFO start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh(proj1 Su))|exact(YhIi head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop start u y address lo kb Mu My Fresh PL Before ltac:(lia)FL O BA FB(proj1 Su) (proj2 Su))]].
destruct Fresh as(_&_&_&_&Hi).
exact(Yrd s u y rec Ru(YTp u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjt en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yrd s x y rec Rx Kp)(Pass(conj(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(proj1 Lx0)) (ShiftQ x en(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) (proj2 Lx0)))))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yrd s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(conj(YjO start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)(SeedQ h Mh(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc8E.
Module Qc8F.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPb QbdY QbyB QbwW Qao QbE Qbn Qml Qab Qar Q7I QFa QVX QDp QbWT Qas QT QkX QbW Qan Qah QaE Qyl QQ Qa9 Qac Qai Qaq QJ QaV Qly QY QN QG Qay Qak Qui QzT Qc8E QbyS QbyT QbyU QbyQ Qd3.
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
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhYN head cell dir floor packet stop input ctxt s0 k sys lower h pre f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Ydw(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed SP Nib OriginHead PL O BA Low FB Gs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YPT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygc6 s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
assert(Q:YhIe head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ refine(proj2(proj2(proj2(YhYM s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop start h pre f0 r ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing PL Low O BA FB Gs _ _ _ Seed)))).
- intros site args x p ls rt v z Map Bf Ga Sx Here Path.
exact(YhIk head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site args p ls rt v(proj1 M)Path Here Map Fr Gap Sx Bf Ga).
- intros args x p ls rt v z.
exact(YhIm head x z ev args p ls rt v bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop Before Low ltac:(lia)ltac:(lia)).
- intros site args x p ls rt v z Sx Handles Here At Enter Run Key.
destruct(YhFP address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Hit U P Time Sponge Order Before KeyGap After Gap Sx Handles Here At Enter Run Key)as(Rec&Pass).
split;[exact Rec|intros(Lay&Cat);split;[exact(Pass Lay)|]].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX YgC _ _ _ _ _ _ _ _ Hit At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as Map.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
apply(YhIf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(YI _ _ _ _ Run Map)).
exact(YhIn input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After SP Nib OriginHead PL O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl(YhIh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Cat))RM C Idx Order Addr Mode Run). }
exact(YhIh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q).
Qed.
End Loss.
End Qc8F.
Module Qc8G.
Import Qno.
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
Import Qnd Qb8R Qbym Qc3k QaH Qbd.
Import Qbdm Qbdl QbdX QbwM Qbd8 Q19 QmI Q7I QbYu QbwN QbnD QbdY QbdZ QbwO Qbfu Qbg1 QFa QVX QbYl Q8s Qbbi QbwP QSu QDp QbWT Qbmh Qbm7 QbwQ QbdT Qbdi Qas QT Qan QaF FrameIterationWork QaG Qfo Qzy QaE Qos QQ Qbz Qac Qai QJ Qab QY QN QG Qay.
Import Qbmu Qbn4 Qbee Qad Qae.
Import alignment.
Import Parameters.
Import Qc8B QbzJ Qby1 Qby0 Qby8 QzT Qc8D Qc8F Qd3 QbTj Qbms.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhYO cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in w2n pl+64<=w2n bs ->Y3M start pl ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybd start pl ->G s ->G t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP Heap G PL Input Low O BA FB Nib Gs.
refine(YhYL cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP Heap PL Input Low O BA FB _).
destruct Orders as(_&Fields);destruct Read as(_&Marks&_).
destruct(Ygx5 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
intros h pre result Hit Eq Run Flow.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
exact(YhYN s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower h pre(Yax op)result ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))SP Nib(Yka input ctxt s0 k sys driver head D Root Path)PL O BA Low FB Gs).
Qed.
End Qc8G.
Module Qc8H.
Import QcY Qd1.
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
Import Qbf8 QbnW Qbyi Qbcs QbdO QXM Qbyn QbdQ QgL Qbye Qbyf QbfL Qbyo QbnX Qbyp QbdS Qbyd Qbyh Q19 Qy3 Qbys QbgL QdA Qbmv QDp Qas QZ QT Qaw Qhw Qv8 Qan QaF Qaa QbK Qao QaG QaE QbEx Qcr Qbn QQ Qa9 Qbz Qbd Qac Qai QJ Qab QY QN QG Qay Qio QzT QbzE QbzK QbzL QbzM QbzO QbzP QbzR QbzS QbzT QbzW QbyD Qag Qb2 QeD Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhYP head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhJw head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhK4 head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YhK4.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhJI s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YhK6 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh0.
assert(Closed:forallb(Qag.entry_ok(Yag true)YhP)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Ck:keeps_key(Yag true)YhP(creation_body second)=true)by(destruct second;vm_compute;reflexivity).
assert(Index:forall q v,reached(creation_body second)h q v ->FLOOKUP(globals y)(Yag true)=FLOOKUP(globals v)(Yag true)).
{ intros q v Reach;exact(eq_trans(Yap _ _ Closed(creation_body second,h) (proj1 Mh0)Ck _ _ Run) (eq_sym(proj2(Yai _ _ Closed _ _ _ _(proj1 Mh0)Ck Reach)))). }
pose proof(reached_trans _ _ _ _ _ _ At0 Post)as ToPost.
destruct(Ygj2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(YgyJ _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YgyK u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(YhIK head _ y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Mp Gpost Back(Index _ _ ToPost))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YgaC h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydf prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb6 h Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(Ygbl h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(Ygbp h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhKC s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow(YhK9 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(YhKE s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Gv&ToV&Rec&Handles&Reject&Path&_)|Deploy].
{ assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YgyK u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(YhIK head v y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(path_mapped _ _ _ _ Mp ToV)Gv Back(Index _ _(reached_trans _ _ _ _ _ _ ToPost ToV)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Yct bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yl in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yl pre pm0 32=Yl s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yl in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhKH s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YhKJ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YhKL s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhKQ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)as(hit&entry&after&stop&sender&Gaft&_&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(Ygg4 after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(YgyI after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YgyK u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(YhIK head after y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Ma Gaft Back(Index _ _(reached_trans _ _ _ _ _ _ ToPost NextA)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgU8 prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygga _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step Gaft).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YUn _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(Ygbr _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Yqt s after ev rec _ _(proj2(proj2 Chain)) (proj1(YqG _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qc8H.
Module Qc8I.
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
Import QnK QbRv QmI QzT Qui QcI Qas Qgj QdE Qcu QfK QAx FrameIterationWork Qa4 Qbq QaR QaH Qbz QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qc84 Qbfu QbRq Qb8t Qb0 QaG QZ Qc7o.
Section Finish.
Local Abbreviation F:=HostMemory.HostMemory.
Context(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=YhL(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition YhYQ(start:state 64 F) (x y:state 64 F):Prop:=forall ep,evaluate(QdE.epilogue_call,x)=(None,ep) -> (G ep ->Live ep ->YkR x ep ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo x Ygg ep ->evaluate(Ygg,ep)=(None,y) ->YbZ start y -> (exists next,Qbq.driver_prefix head next/\Yan Yar next=true/\ Yj next=Yj y/\clock next=clock y/\ Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)next) ->forall en,Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->G en ->Live en ->YkR x en ->forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yl en rec 16=panSem.Word(n2w 2) -> (forall z rv,evaluate(Qcu.finish_body,en)=(Some(panSem.Return rv),z) ->Yj y=Yj z -> (G z/\Yg90 bs pl rows n bo arr tx log buf msg fence first packet address en z)) /\ (forall z exn,evaluate(Qcu.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg85 en \/(G z/\Yg90 bs pl rows n bo arr tx log buf msg fence first packet address en z))).
Lemma YhYR start x y:Ye2 bs tx msg fence first x ->YLD x bs tx msg ->(forall ev,YF x ev ->Ybh x ev msg) ->YhYQ start x y ->YhY9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y.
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
- intros z exn R;destruct(classic(Yg85 en))as[Room|No];[now left|].
right;right;right;split;[exact Parent|].
intros rec K V;destruct(proj2(Sites rec K V)z exn R)as[Room|Post];[contradiction|exact Post].
Qed.
Lemma YhYS start kb x y:YhXj start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y ->YhYQ start x y.
Proof.
intros Exit ep Epi Ge Le Prot Kind At Arm By Next en Eq Hit Gen Len Pen rec K V.
specialize(Exit ep en).
assert(Post:forall z result,((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->G z/\Live z).
{ intros z result Flow Run.
destruct(Exit z result Epi Kind At Arm Eq Hit Flow Run rec K V)as((ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor) &Gz).
split;[exact Gz|exists prior;split;[exists rn,items;exact State|exact Floor]]. }
split.
- intros z rv R Z;destruct(Post z _(or_introl(ex_intro _ rv eq_refl))R)as(A&B);exact(conj A(or_introl B)).
- intros z exn R;destruct(Post z _(or_intror(ex_intro _ exn eq_refl))R)as(A&B);right;exact(conj A(or_introl B)).
Qed.
Lemma YhYT start x y: (forall z,Qbq.driver_prefix head z ->Yan Yar z=true ->G z/\Live z) ->YhY9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y.
Proof.
intros Prefix ep Epi Ge Le Prot Kind At Arm By(z&Trace&On&Eq&_)en Same Hit Gen Len Pen.
destruct(Prefix z Trace On)as(Gz&Lz).
assert(Post:G y/\Live y).
{ exact(conj(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z y(eq_sym Eq)Gz) (YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z y(eq_sym Eq)Lz)). }
split;[intros;now left|intros;right;now left].
Qed.
End Finish.
End Qc8I.
Module Qc8J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd Qbrn QpX QpT QbWX QeQ Qep Qbut QeO QpU QT Qan Qa4 QaE Qbq QaR QaH Qb6 Qbd Qai QJ QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhYU start head bs pl rows n bo arr tx log buf address msg fence first lo lower input ctxt s0 k sys cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n bs ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrc head cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo) ->YhCd start head cut bs pl rows n bo arr tx log buf address msg fence first lo ->YgB8 start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Decl Equal main Sys Path TimeSys U P After Before KeyGap Sponge Le EarlierAt Past Good Pack.
pose proof(YhCe start head cut bs pl rows n bo arr tx log buf address msg fence first lo Good Pack)as Packet.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y(Qbq.prefix_next head x y Prefix On Eval)Active ltac:(lia))as(Sep&Buf&_);exact(conj Sep Buf). }
destruct(Yfe x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock y<=clock x-1)in T.
pose proof(Past x Prefix On ltac:(lia))as Bound.
destruct(classical_dec(Yh5v(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo))as[(NC&pc&b&Pc&Fetch&Range&Scratch)|Other].
{ rewrite Equal in U,P,Root,Head,Bank|- *.
destruct Scratch as[Scratch|Prepared].
2:{ exact(YgDH input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Range After Bound Prepared). }
exact(Yh5c input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Before After Range Bound Scratch). }
destruct(classical_dec(Yh5Y(dec_clock x)y j bs tx))as[Account|Rest].
{ pose proof(proj2(proj2(EarlierAt x Prefix On ltac:(lia))))as Joint.
rewrite Equal in U,P,Sys,Head,Bank|- *.
exact(Yh5Z input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Sys Path TimeSys Sponge Before After KeyGap Prefix On Eval ltac:(lia)Head Bank Work Joint Bound Account). }
refine(Packet x y j Prefix On Eval Active Eq Bound Head Bank Work _ Other Rest).
destruct Pending as[Cleanup|(No&pc&b&Pc&Fetch&NE&NS&Kind)];[now left|].
right;split;[exact No|];exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]].
destruct Kind as[Hit|(_&Bad)];[exact Hit|].
exfalso;exact(proj2(proj2(YrF x(dec_clock x)Bound eq_refl))_ Bad).
Qed.
End Qc8J.
Module Qc8K.
Import QCO.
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
Import QaC Qbh8 QbNO QbNN QzT Qb3 Qui QFj QbNg QbNn Qas QDY Qjm Qb0 QZ QT QEr QxH Qec FirstDirectRows Qw6 QE9 Qvx Qao QaE QIR QQ Qa9 Qg7 Qax QaB Qab Qbu Qkf QaK QN Qau Qay Qby QH0 QaT Qx7 Qa8 QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Import QIP.
Lemma YhYV {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in 216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfs c fl ev a b ->Ybh c ev msg ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->YlP c t bs tx msg fence first sel.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCh in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFK c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhb c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBf c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi2 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWw x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y9e x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yhb z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YV8 e hp fl ev msg old fresh warm a b _ Wm Gr(Yi2 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YZW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(YcX z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD1 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(Yl e msg 160=Word(Yq b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Q:YLp(Yq b)(array_order(table_arrays_at b))(Yc5(table_arrays_at b)) (YD bs)hp(Yau b)).
{ destruct WarmOrder as(A&B).
unfold Y8 in B;unfold Yl in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yq b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yj(YcU c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Ycb c e bs tx msg fence first).
{ refine(YJM c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(YiV c e _ bs tx msg fence first sel(YhOO c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(YiV e u2 _ bs tx msg fence first sel _(Ypp u2 _ bs tx msg fence first sel Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT e bs tx msg fence first base X Re RX)as Tables.
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yfwh e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables(or_intror Field)Tb2 Hp Q T K V Run2)as(Post&Keep&_).
split;[exact(Yd3 u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
End Qc8K.
Module Qc8L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbh8 QNq QzT QbIN Qui QbNj QbIO QFj QbIP Qas QT Qa2 QxH Qw6 QDD Qvx Qaa Qao QgY QaE QdH QQ Qa9 Qbb Qac QjF Qaq QJ QN SiteTracker Qay Qby Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Import QIP Qc8K.
Theorem YhYW {F} sel(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->YHc f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->G x ->R x ->YlP x y bs tx msg fence first sel.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YHc in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Yw2)as ->.
pose proof(YVF h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Yfgf h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
apply(YiV x c y bs tx msg fence first sel(Ypp x c bs tx msg fence first sel eq_refl)).
exact(YhYV sel head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a' b' prior kbuf address lo items v ltac:(lia)Mx Fr Ex Sx(Yi2 x c fl ev a' b' eq_refl Car)L Order PL Gap After O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run). }
assert(Foot:globals y=globals x/\ ((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/YdV x y(w2n kb)32 \/YdV x y(w2n(YD bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YVb x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxk guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
destruct(YLP c y v(YD bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QDD.charge_lookup)as ->.
destruct(YI6 c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YhOO x y bs tx msg fence first sel _ _).
2:{ intros u High End;pose proof RM as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
destruct W as[Heap|[Key|Block]];[apply Heap;exact End|apply Key;right;lia|apply Block;right;lia]. }
refine(YJM x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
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
Import lemmas.
Import alignment.
Import asm.
Import QaC QbNO QbNG QbNN QzT QbNI QbhI Qb3 Qui QbNy Qas QZ QT QU QqS FirstDirectRows Qv8 Qw6 Qvx Qao QaE QQ Qa9 QJ Qab Qkf QN Qau SiteTracker Qay QKR Qae QcN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QeF QaC QhV QbNG QbNH QzT QbNI Qb3 Qui QbNy Qas QZ QT QU QqS Qvx QaE QQ Qa9 Qab Qkf QN Qau Qay QKR QaT Qae QbC Qa0 QcN QIP.
Theorem YhYX {F} sel(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yhe s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->YlP s t bs tx msg fence first sel.
Proof.
intros builder G R M After Ready Before Rows K Run X Rx.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(YiT s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(Yglt s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YpW s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj Rq(conj(YiL s en h r Entry Row)Q)). }
destruct(Yfvh en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YvG s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (Yfvb en O tab key TargetE)T Key V Body)as(Final&Protected&_).
pose proof(YvG fin t bs tx msg fence first O Exit Final)as Own.
split;[exact(Yd3 t bs tx msg fence first O X(fun b len P=>or_intror P)Own)|].
intros ptr size loc Hit _ _ Cell.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
exact(Protected ptr size loc(or_intror Hit)Cell).
Qed.
Theorem YhYY {F} sel(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yal bs tx ->G s ->R s ->Ya s(strlit "k")(YD bs) ->evaluate(Yec 24 "k",s)=(None,t) ->YlP s t bs tx msg fence first sel.
Proof.
intros builder G R M After Order Before Rows K Run X Rx.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(YiT s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybq s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yq item).
set(key:=YD bs).
destruct(Yl4 s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 24=Word tab)by(change(Yl(Yj en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:Yfvf en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:Yfva en O tab key).
{ exact(Yfx0 head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(Yfvh en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YvG s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final&Protected&_).
pose proof(YvG fin t bs tx msg fence first O Exit Final)as Own.
split;[exact(Yd3 t bs tx msg fence first O X(fun b len P=>or_intror P)Own)|].
intros ptr size loc Hit _ _ Cell.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
exact(Protected ptr size loc(or_intror Hit)Cell).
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
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import Qbh8 QbNs QEg Qjo QbNO QbNG QbNN QzT QbhI Qb3 Qui QFj QbNz QbNg QbNy QbFM QbFK Qas QT QEr QU Qbe Qec FirstDirectRows Qv8 Qw6 Qan Qvx Qao QgY QaE QQ Qa9 QJ Qab Qkf QN Qau SiteTracker Qay Qby QH0 QaA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QIP Qc8M.
Theorem YhYZ {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfV c YCF mid/\ evaluate(YCF,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ YlP c mid bs tx msg fence first sel/\ Ya mid(strlit "addr")addr/\Yhe mid bs addr/\YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv YfV c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YCh)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFK c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
pose proof(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:Ycb c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
refine(YJM c x1(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rc0(N.le_refl 88)_ Order G1 D1 B1(fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
refine(YiV c x1 mid bs tx msg fence first sel(YhOO c x1 _ _ _ _ _ _ Pre _)_).
{ intros a Lo _;apply U1;right;pose proof Rc0 as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_);lia. }
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
refine(YhYY sel head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD1 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
- split.
+destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhb c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yglx c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
exact(Yglz x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs) (Yhb z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (Yio z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaT _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y5j c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfx4 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark).
*refine(Yfx2 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD1 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End Qc8N.
Module Qc8O.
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
Import QzT Qas QT Qan Qai Q6U QJ QN Qat QG Qb9d QaT Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcD QbO9 QbX Qau QaQ Qno Qd3.
  Theorem YhYa input ctxt s0 k sys s t bs pl tx msg fence first ws item lower ret(X:word 64->N->Prop)owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybd start pl ->Ya6 start ws ->Yaz s ws item ->Yav X item ->Y7 s bs tx msg fence first owns ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->forall b len x,X b len ->owns b len ->w2n msg+176<=w2n b ->YC b len x ->memory t x=memory s x.
Proof.
intros D start Sys At U P SP PL Order Work(hp&H&_&Limit&_&Ready)Gap(h&_&_&_&Ptr&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Bounds)Run Time b len x Region Own Above Cell.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu s D Sys At)as Eq.
pose proof(Order nib Nib)as Low.
pose proof Cell as(L&_).
refine(Yf3Z input ctxt s0 k sys s t ret nib hp x lower X D Sys At U P H Limit(eq_trans Eq Nib)ltac:(lia)ltac:(lia)_ _ Run Time).
- exists b,len;exact(conj Region(conj Cell(Bounds b len Own))).
- refine(YDR input ctxt s0 k sys s hp ws item lower X D Sys At U P H Limit Work Ready Gap _).
rewrite Run;exact Time.
Qed.
End Qc8O.
Module Qc8P.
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
Import QEg Qjo QzT QbhI QbhO QbhJ Qui QFj QbNw QbFM QbO4 QbhB Qas QT QU Qan Qvx QaE Qno QQ Qa9 Qac Qai Q6U Qgv QJ QbX Qab QY QN SiteTracker QG Qay QbO9 Qby Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QIP Qc8M Qc8N Qc8O Qau.
Theorem YhYb {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr -> (forall before last,reached YfV c Ycu before ->Ya before(strlit "addr")addr ->YbS before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycu,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->YlP before last bs tx msg fence first sel) ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->YlP c t bs tx msg fence first sel.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YhYZ sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&Prefix&A&Km&Cm&Gm&Rm).
apply(YiV c mid t bs tx msg fence first sel Prefix).
refine(YiV mid last t bs tx msg fence first sel _(Ypp last t bs tx msg fence first sel Close)).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfy0 YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Ypp mid last bs tx msg fence first sel Frame).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(YgmK head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(YiV mid mark last bs tx msg fence first sel(Ypp mid mark bs tx msg fence first sel Entry)).
apply(YiV mark marked last bs tx msg fence first sel(YhYX sel head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio mid mark bs addr Entry Km)Gk Rk K Write)).
apply(YiV marked before last bs tx msg fence first sel(Ypp marked before bs tx msg fence first sel Next)).
refine(YiV before done_ last bs tx msg fence first sel _(Ypp done_ last bs tx msg fence first sel Exit)).
pose proof(Y4z mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcT mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yio mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(YfV,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFm _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YhYc sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhe c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yav sel item ->YlP c t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Apart.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YhYb sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb Sponge(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
intros X RX;split.
2:{ intros b len x Own I High Cell.
exact(YhYa input ctxt s0 k sys before last bs pl tx msg fence first ws item lower v sel X D Sys Visit U P Sponge PL Order Work(proj1 Cb)Apart RX Read End b len x I Own High Cell). }
refine(Yglk input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End X RX).
- destruct KeyOrd;lia.
- apply(YDR input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfwx before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qc8P.
Module Qc8Q.
Import Qb9f QbOH Qno QcY Qd1 Qau Qb9e.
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
Import Qk1 QeU Qbc Qbh8 QbNB QEg Qjo QbNO QbZl QtO QzC QNq QbNi QzT QBe QbhI QbhN QbhP Qui QbNE QbNj QbN8 QbIT QbNv QFj QbNw QbIP QbOC QbN7 QbIa QbIb QbIZ Qh1 Qas QZ QT Qag Qa2 QU QYJ Ql9 Qe0 QSn Qayw Qayv Qan Qvx QaF Qao Qzy QaE QaxN QaU QdH QQ QbM Qa9 QzB QfP QxJ Qac Qai QdK Qcn Qaf Qc4 Qaq QJ QaV QbX Qaj Qb5R QY QaxM Qnl QN SiteTracker Qds QG QLm Qay Qby Qae Qd3 Qad.
Import QIP Qc8L Qc8P Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem YhYd sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yav(YKr pl)cache ->Yav sel cache ->G h ->R h ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YlP x t bs tx msg fence first sel/\G t/\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Apart Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YgmG head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top&Away)].
- exact(YgTW h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(Yfwv h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(Yfww x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
apply(YiV x c t bs tx msg fence first sel(Ypp x c bs tx msg fence first sel eq_refl)).
exact(YhYc sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Apart).
exact(YgmP input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5y=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhYe sel input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yav(YKr pl)cache ->Yav sel cache ->G h ->R h ->w2n rec+104<=w2n ev ->Yid h ev rec ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->YlP h t bs tx msg fence first sel/\R t/\YdO h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib InputGap Apart Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfgr h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>YlP h y bs tx msg fence first sel).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx&Gx&Rx).
split.
{ intros X RX;destruct(Hx X RX)as(RXx&Frame).
split;[|intros;rewrite(f_equal fst Eq:memory y=memory x);eapply Frame;eassumption].
refine(Yje x y bs tx msg fence first X RXx Dom Byte _ _).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:YlS x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YPv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx) (YzE x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(Y3j(Yh guestFn_op_sload)h Q Move YO1 _ M sload_checked r t(conj(Ypp h h bs tx msg fence first sel eq_refl) (conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Yaa _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YO1 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAm f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YEI _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ refine(YiV h x z bs tx msg fence first sel LiveX _).
refine(YhOO x z bs tx msg fence first sel _(fun u _ H=>LowW u H)).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(Yt7 x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
split.
{ refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbK _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCt f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YxE x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbK key 7 f((proj1(forallb_forall _ _))Check f(YCt f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxk guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(YgmE head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
apply(YiV h x z bs tx msg fence first sel LiveX).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YhOO x z bs tx msg fence first sel _ _).
2:{ intros u High ExHi;apply Words;right;lia. }
refine(YJM x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _).
intros u _ I _;exact(Words u I).
- apply bool_decide_spec in Ch.
assert(Quiet:YeZ f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(YhYd sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yaa _ _ _ _ L))Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Apart Gh Rh Visit Here En Body ltac:(lia))as(Keep&Rest).
exact(conj(YiV h x z bs tx msg fence first sel LiveX Keep)Rest).
+assert(Allowed:YHc f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(YgmF head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
apply(YiV h x z bs tx msg fence first sel LiveX).
exact(YhYW sel head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx).
Qed.
Theorem YhYf sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->(exists p,reached main sys p head) ->(YNJ start pl \/w2n kb+128<=w2n pl) ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeu=Some(ValWord kb) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Yhe s bs target ->Ya6 start ws ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->Ylc pl bs msg cache ->Yav sel cache ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YlP s t bs tx msg fence first sel.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Apart Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGw;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
destruct HeadPath as(phead&AtHead).
pose proof(Yka input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yeu=Some(ValWord kb)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YBW pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=YlP s t bs tx msg fence first sel).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name YmU ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YVo x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya7 t ev rec).
2:{ destruct Result as(Rt&Qt&St);exact(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
refine(YfvQ Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:YfvC start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(YgmG head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Yaa _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(YfZ1 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(YfvE input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfut start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfh6 start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfh9 input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(Yfuq input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfh4 input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(YhYe sel input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(Yio s h bs target Eq Account)Ch Sep OriginHead InputGap Apart Gh Rh Gap Stack Frames Eval Good End)as(Reserve&Ry&Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
refine(YiV s h t bs tx msg fence first sel(Ypp s h _ _ _ _ _ _ Eq)_).
refine(YiV h y t bs tx msg fence first sel Reserve _).
refine(YhOO y t bs tx msg fence first sel _(fun u _ H=>Words u H)).
intros X RyX.
pose proof RyX as(top&_&_&_&H&A&Lim&_).
refine(Yt7 y t bs tx msg fence first X top top RyX _).
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim).
Qed.
End Qc8Q.
Module Qc8R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbWX QzC QbYa QzT QbhI Qbfu QbhQ QoP QbaR QbaS QDp Qas QT QYJ QdU Qan QzJ Qcl QaF QaG QaE Qos QQ Qbz QwD Qai QJ QeC QN QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import Qac QY Qbvn Qc7z Qc8Q Qbm7 QbN Qfs QsY Qma.
Theorem YhYg input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yer s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ye2 bs tx msg fence first s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaH s ev rec tail ->Yx0 s msg ->placeP t ev rec l ->rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target((Res&Pack) &Clear&Capacity)Layout Chain Susp Place.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yid s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
destruct(YFW s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
destruct(YgEF input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)as((_&Obs) &_).
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(YFC s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Watch).
exact(YgUS input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(YhE1 s ev rec tail bs pl tx msg fence first ws cache Chain C(proj1 Prefix)Loc(Clear ev E)Susp)as CacheGap.
refine(YhY3 s t root stack ev rec tail l bs tx msg fence first hp(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))Call N Hp X C _ _ Place Obs Keep).
- intros O0 R0;exists O0;split;[|auto].
exact(YgmU input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache initial cm target D M Base Sys Site Time U P Sponge Nib(or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work Prefix Sep0 Loc Rows0 Before Fetch Call O0 R0).
- intros p q I base len Seg x CellX.
destruct C as(owns&Rt&Protect).
destruct(Protect p q I base len Seg)as(Hit&Above).
exact(proj2(YhYf(YeO s p)input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache initial cm target D M Base Sys Site Time U P Sponge Nib HeadPath(or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work Prefix Sep0 Loc(CacheGap p q I)Rows0 Before Fetch Call owns Rt)base len x Hit Seg Above CellX).
Qed.
End Qc8R.
Module Qc8S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QeU Qbc QtO QzC QbIC QbIO QbFL QbID QbFM QbIP QbCC QZ QT Qa2 Qe0 FirstDirectRows Qb9a Qw6 Qaa Qao QEK QgY QaU QrD QdH QQ Qa9 QzB QfP QhN QdK QJ Qdu QfM QN SiteTracker Qay Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YGC k))(Yh guestFn_warm_storage_key))frame_keys=true.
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
Import Qv8 SiteTracker QdK QfP QaU Qay Qby Qa9 Qko QJ QT QQ QaT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QDD Qao QgY.
Import QbIP QtO QzC Qdu QfM QbCC Qbc QzB QrD.
Import Qgz Qe0 QeU Qaa QEK.
Import Qac QZ Qfs Qkj QbE QdS Qak.
Import ListNotations.
Import QbIT Qc7x.
Lemma YhYh {F}(x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->placeP x ev rec l/\Yae x ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,w2n rec<=w2n a ->memory z a=memory x a) ->placeP z ev rec l/\Yae z ev.
Proof.
intros Fr Gap((Live&Pl&Cell) &Buf)Keys Words.
pose proof(YcS x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->Yl z ev i=Yl x ev i).
{ intros i I;unfold Yl;apply Words;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(YKQ x z ev rec Fr Gap Keys(fun a K=>Words a ltac:(lia))Live)|split].
+intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+now rewrite Same by lia.
- apply(Yjs x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold YnG in I;lia|exact Buf].
Qed.
Local Transparent Yi.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YhYi {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 l r:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yid h ev rec ->placeP h ev rec l/\Yae h ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->placeP t ev rec l/\Yae t ev.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Live Run Good.
destruct(Yfgr h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Run Good)as(_&_&Sites).
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YD bs)+52<=scratchStart)by(destruct Order;lia).
refine(YfHn(Yh guestFn_op_sload)h(fun x=>placeP x ev rec l/\Yae x ev) (fun x y H _ _ W=>YhXz x y ev rec l H W)YO1 _ M sload_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YO1 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAm f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yug;intros x b ls rt o z At(Bank&Meter)En Body Flow.
split;[exact(Y6k _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex&Cur&Empty&Sx).
unfold YcP in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+exact(Ydbz x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(Ydc0(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Flow(Yee x _ ev eq_refl Meter)).
+apply bool_decide_spec in Push;subst f;destruct(YEj x args b ls rt(proj1 Mx)En)as(-> &Width).
exact(Ydc1(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Flow(Yee x _ ev eq_refl Meter)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(Yb3 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(YhXz x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Yxk guestFn_op_sload h x z site args b ls rt o kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YhY0 x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeZ f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
pose proof(All _ _(Yaa _ _ _ _ At))as K.
destruct(YLP(set_locals ls(dec_clock x))z v(YD bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YhY0 x z ev rec l Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+destruct(Yfgh h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(Yhb x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Yw2)as ->.
apply(YhY0 x z ev rec l Fr Gap W).
-- intros k In;exact(YbN k _(@YnJ F k)_(proj1(forallb_forall _ _)warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
-- exact(YfYj(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx R' E Fr Links K Order Body).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(Sites site x At))as H.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(Yffj(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(YhYh x z ev rec l Fr Gap W).
-- exact(Yfgq(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfYn(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v Mx R' K Order(YcS x ev rec(proj1(proj1 W))) (Yfft(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcS x ev rec(proj1(proj1 W)))H)Body).
Qed.
End Qc8S.
Module Qc8T.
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
Import QzC Qx3 QbN8 QbN7 QbIb Qe0 QbIa QbIZ QbIT QT Qag QfD QYJ QSn Qayw Qayv Qem QaF Qao Qayy Qzy QaxN QaU Qxf QdH QQ Qa9 Qbd Qac Qaf Qc4 QJ QY QaxM QN QG Qay QuN Qby.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Example sload_route:exists cost,Yge(n2w 84)dispatcher=Some(cost,Some(Ykl(strlit "op_sload"))).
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
Import Qgx Qas QT QfD Qem QaF QaU Qxf QQ QbM Qbz Qbd Qac Qai Qaz QJ QY QN QG Qap QuN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import QDD FirstDirectRows QzC Qao Qby Qay Qa9.
Import Qaj Qab Qf6 QfN Qc7x Qfs QbE QGK QbW Qwi QZ Qaa Qc8S QoP.
Theorem YhYj {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb a b l:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->let h:=set_locals FEMPTY(dec_clock(YaY s(n2w 84)))in(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->placeP s ev rec l/\Yae s ev ->placeP t ev rec l/\Yae t ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Order h All Frames Fetch Run Init.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w 84))=(r,z) ->Yah r ->placeP z ev rec l/\Yae z ev).
{ intros z r Step Good.
refine(YzY(YaY s(n2w 84))z _ _ _(fun x=>placeP x ev rec l/\Yae x ev)r sload_route(Yxw _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq;exact(YhXz x y ev rec l Eq).
- intros y o Body Flow.
exact(YhYi h y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b l o Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Kb Lo Hi All Order Frames Live Init Body Flow). }
split.
2:{ refine(proj2(YdcZ s t ev rec _ Fetch Ms Fr Gap(conj(proj1(proj1(proj1 Init)))(proj2 Init))_ Run)).
intros z r Step Good;destruct(Action z r Step Good)as((St&_) &Buf);exact(conj(proj1 St)Buf). }
set(en:=YaY s(n2w 84)).
rename Ms into M;rename Run into Call.
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t(n2w 84)kk(proj1 M)Fetch Call W)as(z&j&Cost& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj1(Action z _ Run Logic.I)).
- destruct(proj1(Action z _ Run eq_refl))as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import Qai QaV.
Import Q0s QbNB QbIN Qab SiteTracker.
Theorem YhYk input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YO2 start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->placeP s ev rec l/\Yae s ev ->placeP t ev rec l/\Yae t ev.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Run Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGw;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&_&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YLN input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YPQ main sys s t _ _ _ sload_route Fn Path Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 84)))).
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(YgEE start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Ms Ready(proj1(proj1(proj1 Live)))Fr Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi(proj2(All _ _ Path))Order Head)as Entry.
pose proof(YfvE input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfut start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfh6 start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfh9 input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(Yfuq input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfh4 input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
refine(YhYj s t ev rec bs pl rows n bo arr tx log builder msg fence first kb a b l Ms Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi Order _ Frames Fetch Run Init).
intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))).
Qed.
End Qc8T.
Module Qc8U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbWX QzC QzT QbhI Qbfu Qbk9 QbOY QbaR QbaS QbNw QDp Qas QT QYJ QdU Qan QzJ Qcl QaF QaG QaE Qos QQ Qbz Qai QJ QeC QN QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import Qbm7 QbN Qfs QsY Qvx Qc8R QbE Qc8T.
Theorem YhYl input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yer s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ye2 bs tx msg fence first s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaH s ev rec tail ->Yx0 s msg ->Yae s ev -> (rj_inv s ev rec tail l bs tx msg fence first t/\Yae t ev) /\ forall items,YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->exists kept,YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo kept/\ forall q,List.In q kept ->List.In q items.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Pack Layout Chain Susp Buf.
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yid s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
destruct(YFW s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
destruct(YhYk input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower l D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call(conj(conj(proj1 X)(proj2(proj2 X)))Buf))as(Place&BufT).
split.
- split;[|exact BufT].
exact(YhYg input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time N X C Copy Joint Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Pack Layout Chain Susp Place).
- intros old Rold.
destruct(YfzU s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial old Rows0 Rold)as(items&Rows&Both).
assert(Sep:Yhi bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
destruct(YgrL input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib HeadPath(or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(_&_&RowsT&_).
exists items;exact(conj RowsT(fun q I=>proj2(Both q I))).
Qed.
End Qc8U.
Module Qc8V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qnd QeQ QmI Qjl Qbfu Qbre QDp QbWT QcI Qas QT Qan QaF Qcp FrameIterationWork Qa4 QbT Qam Qah Qcm Qbq QaR QQ QaH Qb6 Qac Qai Qaz QlQ QJ Qab QY QN QG Qap.
Import Qep QYJ Qaw QaE QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import Ast.
Import ListNotations.
Import QhM Qay Qc8U QbvP QzT Qui QbWX QbWY Qep Qbfu Qbm7 Qc7o Qos Qd3.
Lemma YhYm input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrc head edge ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo -> (1<clock x ->Yx0 x msg) ->Yln x ->FLOOKUP(globals x)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(n2w 84)) ->Head y/\YbZ start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Joint).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(Yh5U input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Nonzero:clock en<>0).
{ intro Zero;pose proof Call as E.
rewrite evaluate_eqn in E;cbn[Yz evaluate_body extra.OPT_MMAP]in E;rewrite Fetch in E.
change(extra.OPT_MMAP(eval en) [])with(@Some(list(panSem.v 64)) [])in E.
cbn[option.OPTION_BIND]in E.
lazymatch type of E with context[lookup_code ?c ?f ?vs]=>destruct(lookup_code c f vs)as[[? [? ?]]|];[rewrite Zero in E|];discriminate E end. }
change(clock x-1<>0)in Nonzero;specialize(Clear ltac:(lia)).
destruct(Yfe x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yac guestAst _ s0 D)as Base.
assert(FromHead:reached driver head Yz en).
{ refine(Ykn _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Ycl head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(Yog bs tx msg fence first x en eq_refl Targets)as Ready.
destruct(YhYl input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Here TimeSys N(proj1 J) (proj1(proj2 J)) (proj1(YrF x en Meter eq_refl))Je SP Nib(ex_intro _ driver Path)PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key Ready(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)Len(conj(proj1 Cs)(conj(proj1(proj2 Cs))(YhF(dec_clock x)en ev rec((ev,rec)::tail)eq_refl(proj2(proj2 Cs))))) (YhXi x en msg eq_refl Clear)Buf)as(Post&Rows).
split;[exact Post|split;[|now right]].
refine(YhDN input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path FromHead TimeSys _ Je SP Nib PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key ltac:(lia)Ready Len).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
Qed.
End Qc8V.
Module Qc8W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd QbWX QeQ Qbut QmI Qbuv Qbfu QDp QT Qan FrameIterationWork Qa4 QaE Qbq QaR QaH Qb6 Qbd Qai QJ QN QG.
Import Qbvl Qbv6 QYJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qc8V QbvQ QzT Qbm7 Qui Qd3 Qay.
Theorem YhYn start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrc head cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ Ye2 bs tx msg fence first x/\YfY x bs pl rows n bo arr tx log buf address msg fence first lo/\ (1<clock x ->Yx0 x msg) /\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yeu=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhDv start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhDO ->YhDv start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhCx.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After Le Prior Credit Snap PL Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)84)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(sload_partition _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx&Targets&Pack&Clear&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(YhYm input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qc8W.
Module Qc8X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSH QmI QbRt QbRr Qjl Qbre QcI Qas Qky Qgz Qhw QbW QdU QaF Qcp FrameIterationWork Qa4 QbT Qam QbN QaG QbE Qah Qcm QsY Qbq QaR QQ QaH Qbz Qb6 Qac Qai Qaz Qo9 QlQ QJ Qab Qaj Q4y QeC QY QN QG Qap Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.
  Lemma YhYo input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybj(YaX(dec_clock x))pc in(forall root stack ev rec tail l u,YaH(dec_clock x)ev rec tail ->reached QG.entry_call start Yz en ->nested_frames root stack((ev,rec)::tail) ->rj_inv en ev rec tail l bs tx msg fence first en ->Yae en ev ->evaluate(Yz,en)=(None,u) -> (rj_inv en ev rec tail l bs tx msg fence first u/\Yae u ev) /\ YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u/\ (Y20 en tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y20 u tail bs pl rows n bo arr tx log buf address msg fence first lo)) ->Head y/\YbZ start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof Live as(Rd&_&_).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaH(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first Nest eq_refl(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen&Cen&_).
assert(Buf:Yae en ev).
{ destruct Bx as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
pose proof(fun u Site=>Body root stack ev rec tail l u Cs Site Nest(conj Xen(conj Cen(fun a _=>eq_refl)))Buf)as Effects.
split.
2:{ apply(YgAT input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E&R&_).
change(YaC en child prev)in S.
pose proof(proj1 S)as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
destruct(Effects u Site Call)as((((St&_) &_&Obs) &Buffer) &_).
exact(conj(conj St Obs)Buffer). }
destruct(Yfe x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(YlZ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Effects u Site Call)as(((Xu&Cu&Ob) &_) &Owned&Rows).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(YiH u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(Ygk u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yei(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfWd start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YXf start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End(Yh5T u _ _ _ _ _ _ _ _ _ _ _ _ Owned)). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Ymx y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg9A u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
apply Rows.
exact(Yg9A(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(proj2(proj2 Live)ev rec tail Cs)).
Qed.
End Qc8X.
Module Qc8Y.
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
Import QaC QIP Qb3 Q0n QT QU Qan Qah QSQ QQ QbM QtS Qn9 QZM Qac Qai QJ Qkf QnN QY QRm QaK QaQ QQ8 QN Qat QG Qy7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YhYp sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YlP s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YHE(Yh guestFn_get_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y4M en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf45 en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(Post&Own&Keep).
split;[exact(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply Keep;split;[unfold YC in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.
Theorem YhYq sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YlP s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)as(Post&Own&Keep).
split;[exact(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply Keep;split;[unfold YC in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.
End Qc8Y.
Module Qc8Z.
Import QcY Qd1.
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
Import QgL QbhY QbUS QbNN Qc8Y QIP QzT Qb3 Qui QbUG QFj QbTz Qas QT QU Qan Qvx QaE QQ QbM QtS Qn9 Qb9j Qac Qai QJ Qeh Qab QY QN QG QGL Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YhYr sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->account_key_phase true s tx target ->Yfn s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YF8 s ->YF8 en) /\YlP s en bs tx msg fence first sel/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YG4 en tx prior log kb address lo items hp outer registry count/\ evaluate(Yru,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHM s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(YcX x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgI6 input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase) (YiX s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:YlP s after bs tx msg fence first sel).
{ apply(YiV s account after bs tx msg fence first sel(Ypp s account bs tx msg fence first sel Entry)).
exact(YhYp sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(account_key_phase_frame true s account tx target Entry Phase) (YiX s account bs target Entry Block)Arg(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgHn head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(YiV s after x bs tx msg fence first sel Save(Ypp after x bs tx msg fence first sel E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem YhYs sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ycj s bs tx msg fence first target ->Yb2 s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YF8 s ->YF8 en) /\YlP s en bs tx msg fence first sel/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YG4 en tx prior log kb address lo items hp outer registry count/\ evaluate(Yru,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHM s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(YcX x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya4 s account bs tx msg fence first Entry)as Pre.
destruct(YlY account bs tx msg fence first target(Yci s account bs tx msg fence first target Pre Created) (Yd1 s account bs tx Entry Ix))as(Phase&Block).
destruct(Ygmq input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead Phase Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:YlP s after bs tx msg fence first sel).
{ apply(YiV s account after bs tx msg fence first sel(Ypp s account bs tx msg fence first sel Entry)).
exact(YhYq sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgHn head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(YiV s after x bs tx msg fence first sel Save(Ypp after x bs tx msg fence first sel E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End Qc8Z.
Module Qc8a.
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
Import QaC QbU8 QbkM QbhV QbUL QbUK QbUG QU QPq QQJ Qvx QaE QaxR QQ Qcy QaK QaQ QN Qat Qau QGL Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YhYt {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yav X q) ->mapped s ->YbL s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YG4 s tx floor log kb address lo items hp outer registry count ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YEK=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YAS s hp outer target) ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->forall b len x,X b len ->YU b len log YP ->YC b len x ->memory t x=memory s x.
Proof.
intros RX Away M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(Ygml s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeXK s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YAS s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgHs s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YUE outer active).
assert(Group:Ydd s hp owns(outer::(items++rest))).
{ apply(YxQ s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YsT _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yq outer<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YsT _ _ _)I0)))]. }
destruct(Ygrh s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
intros b len x Part;exact(Keep b len x(or_intror Part)).
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yq r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya9 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YUE r items).
assert(Group:Ydd s hp owns(r::(rest++active))).
{ apply(YxQ s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YsT _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yq r<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YsT _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeJ7 s hp kb r Al Tr Earlier)as Q.
destruct(YgHY s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
intros b len x Part;exact(Keep b len x(or_intror Part)).
Qed.
End Qc8a.
Module Qc8b.
Import QcY Qd1.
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
Import QgL QbkY Qc8Z QzT Qc8a QbaI Qas QT QU Qan Qvx Qm2 QaE QQ QtS Qn9 Qai QJ Qeh QaQ QN Qat Qau QG QaT Qa0 Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YhYu input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yb2 y bs tx ->YcG bs target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Y7 y bs tx msg fence first X ->(forall q,List.In q L ->Yav X q) ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->forall b len x,X b len ->w2n msg+176<=w2n b ->YC b len x ->memory z x=memory y x.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target/\Yfn y bs target).
{ destruct Position as[Early|Hi].
- exact(YgUF y bs pl rows n bo arr tx log builder msg fence first target(Yqg y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy))) (proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase&Block).
destruct(YhYr X input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(Ygs7 head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf&Query).
destruct(Save X RY)as(RX&Keep).
intros b len x Part High Cell.
pose proof RY as(_&_&_&_&_&_&_&_&TF&FM&_).
rewrite(f_equal(@memory _ _)Frame:memory z=memory fin),<-(Keep b len x Part Part High Cell).
exact(YhYt en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X RX Sep Me We Selected A K T(fun _=>Query)Update b len x Part ltac:(right;lia)Cell).
Qed.
Theorem YhYv input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yb2 y bs tx ->Ycj y bs tx msg fence first target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Y7 y bs tx msg fence first X ->(forall q,List.In q L ->Yav X q) ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->forall b len x,X b len ->w2n msg+176<=w2n b ->YC b len x ->memory z x=memory y x.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
destruct(YhYs X input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof Selected as(_&_&_& (_&Slot&_&_&Ptr&_&_&_& (Ro&_) &_) &_).
pose proof(YgUA en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer(Yci y en bs tx msg fence first target(fun O H=>proj1(Save O H))Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl(proj2 Slot)Ptr(proj1 Ro))as Query.
destruct(Save X RY)as(RX&Keep).
intros b len x Part High Cell.
pose proof RY as(_&_&_&_&_&_&_&_&TF&FM&_).
rewrite(f_equal(@memory _ _)Frame:memory z=memory fin),<-(Keep b len x Part Part High Cell).
exact(YhYt en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X RX Sep Me We Selected A K T(fun _=>(or_intror(or_introl(or_intror Query))))Update b len x Part ltac:(right;lia)Cell).
Qed.
End Qc8b.
Module Qc8c.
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
Import QEg Qjo QbTD QIP QzT QbhI QbhO QbhJ Qui QFj QbNw Qc8M QbhB Qc8O Qas QT QU Qan Qvx QaE Qno QQ Qa9 Qac Qai Q6U Qgv QJ QbX Qab QY QN Qau QG Qay QbO9 Qby Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhYw {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr -> (forall before last,reached original c Ycu before ->Ya before(strlit "addr")addr ->YbS before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycu,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->YlP before last bs tx msg fence first sel) ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->YlP c t bs tx msg fence first sel.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y2b original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Ypp c t bs tx msg fence first sel Frame).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(YgmK head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(YiV c mark t bs tx msg fence first sel(Ypp c mark bs tx msg fence first sel Entry)).
apply(YiV mark marked t bs tx msg fence first sel(YhYX sel head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio c mark bs addr Entry Key)Gk Rk K Write)).
apply(YiV marked before t bs tx msg fence first sel(Ypp marked before bs tx msg fence first sel Next)).
refine(YiV before done_ t bs tx msg fence first sel _(Ypp done_ t bs tx msg fence first sel Exit)).
pose proof(Y4z mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcT c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yio c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFm _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YhYx sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhe c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yav sel item ->YlP c t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Apart.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YhYw sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
intros X RX;split.
2:{ intros b len x Own I High Cell.
exact(YhYa input ctxt s0 k sys before last bs pl tx msg fence first ws item lower v sel X D Sys Visit U P Sponge PL Order Work(proj1 Cb)Apart RX Read End b len x I Own High Cell). }
refine(Yglk input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End X RX).
- destruct KeyOrd;lia.
- apply(YDR input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfwx before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qc8c.
Module Qc8d.
Import Qb9f QcY Qd1 Qau Qb9e.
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
Import QEg Qjo Qc8P Qhc QbZl Qc8c Qyu QIP QzT QbhI QbhS QbhT QbhP Qui QbOH QbUW QbUX QbUe QbVD QFj QbNw Qh1 Qas QZ QT QU Qan Qvx Qao QaE QdH QQ Qa9 Qac Qai Qaq QJ QbX Qab QY QaQ QN Qau SiteTracker QG Qay Qby Qae Qd3 Qad.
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
Theorem YhYy sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yav(YKr pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(Yav sel cache ->YlP x t bs tx msg fence first sel).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygmh head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YN3 x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(YgmX input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
- intros Apart.
apply(YiV x c t bs tx msg fence first sel(Ypp x c bs tx msg fence first sel eq_refl)).
exact(YhYx sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Apart).
Qed.
Theorem YhYz sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Yhe x bs target ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Y7 h bs tx msg fence first sel ->Yav sel cache -> (G t/\R t) /\YlP x t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Own Away.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YNb h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(Ygmh head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpR read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YN3 u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgmX input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(Yio u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Ygmb input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yio u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof(Yio x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIH x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
split.
{ exact(YgmP input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yio z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YBW pl bs msg next ltac:(lia)ltac:(lia)LocZ) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time). }
{
destruct Own as(base&_&_&_&Hbase&_&_&_&_&_&_&_&_&_&_&_&_&_&_&FitX).
assert(Apart:Yav sel next).
{ refine(First base _ sel Away FitX).
intros u0 Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yn in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgJ9 h u0 base(proj1 M)Hbase Bound(reached_trans _ _ _ _ _ _ Original Path))as(top&Pt&Growth&_).
exists top;auto.
}
apply(YiV x c t bs tx msg fence first sel(Ypp x c bs tx msg fence first sel eq_refl)).
exact(YhYc sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yio z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time Apart). }
Qed.
End Qc8d.
Module Qc8e.
Import Qb9f QcY Qd1.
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
Import Qjo QbNO QgL Qhc QbZl QbkZ QbNN QIP QzT Qbr3 Qbux Qbr5 QbhI Qbha QbhT Qb3 Qui Qbhc Qbhf QbNm QbOH QbUW QbUZ QbUu QbUa QFj QbNw Qc8K Qbv7 Qc8d QbvJ Qas QZ QT QxH Qck Qw6 Qan Qvx Qao QgY Qm2 QaE QaU QzL QdH QQ Qa9 Qac Qai Qaq QJ QbX QY QaQ QN Qat Qau SiteTracker QG Qay Qby Qd3 Qad.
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
Theorem YhZ0 sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache -> (Ycj h bs tx msg fence first target \/YcG bs target) ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Y7 h bs tx msg fence first sel ->Yav sel cache ->sel base len ->w2n msg+176<=w2n base ->YC base len loc ->G h ->R h items ->let Live:=fun u=>G u/\Ypq origin u bs tx msg/\memory u loc=memory h loc/\Y2g h u bs pl rows n bo arr tx log builder msg fence first in Ypq origin h bs tx msg -> (forall site args x p ls rt v z,lreach opcode h site x ->YN site(strlit "set_storage")args ->Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->memory t loc=memory h loc.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Part High CellX Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_).
pose proof(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
pose proof Own as(top0&_&_&_&_&_&Hi0&_&TF0&FM0&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds base len Part)as(_&_&End0).
destruct CellX as[Lx Hx].
change(w2n top0<=scratchStart)in Hi0.
assert(Done:Live t);[|exact(proj1(proj2(proj2 Done)))].
refine(YgIl h t ev Live r lower M Ev Fr _ _(conj Gh(conj Ih(conj eq_refl(fun _ _ RX=>RX))))Run Good Time).
- intros x y Mx Op(Gx&Ix&Mem&Pre).
pose proof(YPv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
assert(My:memory y loc=memory h loc)by(rewrite(proj2(proj2(proj2 Op))loc ltac:(lia));exact Mem).
refine(conj Gy(conj _(conj My(Ygn2 h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre)))).
destruct Op as(_&Dm&B&W).
pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(Y8F origin x y bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM y Gy) (proj2(Yh4c bs pl rows n bo arr tx log builder msg fence first x y hp(RM x Gx)(RM y Gy)H Dm B _))Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here(Gx&Ix&Mem&Pre)En Body Bound.
cbn[YXB List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCJ At))Ev)as Ex.
destruct(YH6 h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(YPv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx(conj Gl(conj Dom(conj Byte _)))Gx).
intros ptr H;change scratchStart with(w2n Yy)in H;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- exact(Yfwc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia)Before ltac:(lia)O BA Low Gl Dom Byte W).
- exact(YZW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL(proj1 Order)Gap ltac:(lia)O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(Y8F origin x z bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM z Gz)_ Dom Ix).
pose proof(RM x Gx)as(top&_&_&_&H&_&Cap&_).
destruct Eff as[S|[W|W]].
- refine(proj2(Yh4c bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- refine(proj2(Yh4c bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros;apply W;right;lia.
- exact(YhCn x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
split.
{ rewrite<-Mem;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(YuF ev loc Fr Bad)as LL;change(scratchStart<=w2n loc)in LL;lia.
- apply W;right;lia.
- apply W;right;lia. }
refine(Ygn1 h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(Ygn5 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_&Rx).
destruct(proj2(Ygmg head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCJ At))Ev)as Ex.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(YhD0 origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Mx Fr Ex(All site x At) (Yi2 x e fl ev c d eq_refl Car)ML Order(RM e Ge) (proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix)Body). }
pose proof(YhYV sel head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yi2 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low Ge(YcX x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)as Wp.
assert(Next:YlP x z bs tx msg fence first sel)by exact(YiV x e z bs tx msg fence first sel(Ypp x e bs tx msg fence first sel eq_refl)Wp).
split.
{ rewrite<-Mem;exact(proj2(Next sel(Pre(RM x Gx)sel Own))base len loc Part Part High(conj Lx Hx)). }
intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+destruct(Ygmw input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
destruct(YhYy sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as(_&Next).
destruct(YhDF origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz&_) &Keep). refine(conj Gz(conj(Keep Ix) (conj _ _))).
*rewrite<-Mem;exact(proj2(Next Away sel(Pre Rx sel Own))base len loc Part Part High(conj Lx Hx)).
*intros _;exact(Yfc h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:Yhe x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(YlY x bs tx msg fence first target(Yci h x bs tx msg fence first target(Pre(RM x Gx))Created)Index))as(hq&item&Pq&Sq&Rq&Wq&Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(YgsA x bs pl rows n bo arr tx log builder msg fence first target(RM x Gx)Index Pos). }
destruct(YhYz sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Own Away)as(_&Next).
destruct(YhDG origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz&_) &Iz).
refine(conj Gz(conj Iz(conj _ _))).
*rewrite<-Mem;exact(proj2(Next sel(Pre(RM x Gx)sel Own))base len loc Part Part High(conj Lx Hx)).
*intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+exact(Write site args x p ls rt v z At Here(conj Gx(conj Ix(conj Mem Pre)))En Body Bound).
Qed.
End Qc8e.
Module Qc8f.
Import QcY Qd1.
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
Import Qjo QgL QbvL QbhY Qbhd Qhc QbvH QbZl QbkZ QbNN QzT Qbr5 QbhI Qb3 Qui Qbhq Qc8b QbOH Qba0 QbVG QFj QbNw Qc8e Qro Qh1 Qas QZ QT Qan Qvx Qao Qm2 QaE QaU QdH QQ Qa9 Qac Qai QJ QbX Qeh QY QaK QaQ QN Qat Qau SiteTracker QG Qay Qby Qd3 Qad.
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
Theorem YhZ1 sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache -> (Ycj h bs tx msg fence first target \/YcG bs target) ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Ygm h tx ->Y7 h bs tx msg fence first sel ->Yav sel cache -> (forall q,List.In q items ->Yav sel q) ->lo<=w2n stop ->sel base len ->w2n msg+176<=w2n base ->YC base len loc ->G h ->R h items ->Ypq origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->memory t loc=memory h loc.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Own Away Apart Packet Part High CellX Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YhZ0 sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Part High CellX Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here(Gx&Pins&Mem&Pre)En Body Bound.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YS4 h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(Ygn3 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_&Rows&_) &_);exact Rows.
- destruct(YgsB input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_&Rows&_);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Site.
pose proof(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YDc y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(Yd1 x y bs tx eq_refl Ix)as Iy.
assert(Result:G z/\Ypq origin z bs tx msg/\ (Yam z bs pl rows n bo arr tx log builder msg fence first ->Ycb y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(Ygms input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy(Yci h y bs tx msg fence first target(Yfc h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
destruct(YhDJ origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yci h y bs tx msg fence first target(Yfc h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position) (pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz Post)).
- destruct(YhDD origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz(YgnS input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz&Iz&Post).
refine(conj Gz(conj Iz(conj _ _))).
{ rewrite<-Mem.
pose proof(Ya4 x y bs tx msg fence first eq_refl sel(Pre(RM x Gx)sel Own))as RY.
destruct Position as[Position|Pos].
- exact(YhYv input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v sel D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yci h y bs tx msg fence first target(Yfc h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg RY Apart Kpl Older Above Packet Body Bound base len loc Part High CellX).
- exact(YhYu input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v sel D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos Addr KeyArg RY Apart Kpl Older Above Packet Body Bound base len loc Part High CellX). }
intro Rt;refine(Yfc h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(Yfc x y z bs tx msg fence first(Ya4 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qc8f.
Module Qc8g.
Import Qno.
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
Import QEg Qjo QLN QgL QbY2 Qhc QzC Qyu QzT Qbr5 Qb8t QbhI QdA Qb3 Qui QbOH QFj QbNw Qc8f Qro Qas QZ QT Qag QYJ Qe0 QSn Qayw Qayv Qan Qvx QaF Qaa Qao Qzy Qm2 QaE Qgo QaxN QdH QQ Qac Qai Qaf Qc4 QJ QaV QbX Qaj QY QaxM QaQ QN Qat Qau SiteTracker QG Qay Qby Qd3.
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
Theorem sstore_dispatch_word sel base len watch ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first s ev ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->Ygm s tx ->w2n msg+176<=lo ->YLD s bs tx msg ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ya6 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Ylc pl bs msg cache ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->Y7 s bs tx msg fence first sel ->Yav sel cache -> (forall q,List.In q items ->Yav sel q) ->lo<=w2n stop ->sel base len ->w2n msg+176<=w2n base ->YC base len watch ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Work PW Placed Location Prefix Sep Rows Own Away Apart Packet Part High CellX Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGw;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YFW s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))as(cm&target&Ptr&Cell&Safe&Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
pose proof(YcS s ev rec(proj1 Live))as Lrec.
pose proof Own as(top&_&_&_&_&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds base len Part)as(_&_&Less).
pose proof(proj2 CellX)as EndWord.
change(w2n top<=scratchStart)in Hi.
refine(proj2(YgPJ 85(or_introl eq_refl)main sys s t ev rec watch(proj1(proj1 Live))Path Fetch Ms Fr Gap _ _ Run)).
{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];subst watch;rewrite Yo in EndWord by lia;lia. }
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yka input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Ygm h tx)by(exact(proj2(YgV s h tx msg Eq)Marks)).
assert(Mode:Ycj h bs tx msg fence first target \/Qm2.YcG bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(Yci s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Created). }
rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s).
exact(YhZ1 sel base len watch s input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yaa _ _ _ _ A))Safe Ptr Cell(Yio s h bs target Eq Account)Ch Sep Mode PW(YoP s h ws bs Eq Placed)Location Hm(Ya4 s h bs tx msg fence first Eq sel Own)Away Apart Packet Part High CellX HereG(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows) (pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl)))Older Above Eval Good End).
Qed.
End Qc8g.
Module Qc8h.
Import QcY Qd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbhg QzC QzT Qc7z Qbfu Qbhu QDp Qbw6 Qro Qas QT QYJ QdU Qan QzJ Qcl QaF QaG QbE QaE Qos QsY QQ Qbz Qac Qai QJ Qeh QeC Qma QY QaK QN Qat QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhZ2 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yer s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ygm s tx ->Yb2 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yae s ev ->Yam t bs pl rows n bo arr tx log builder msg fence first -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeO s p b len ->forall x,YC b len x ->memory t x=memory s x) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yae t ev.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables Heap.
destruct(YhEe input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf)as(Obs&Place&Buffer&Hot).
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yid s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
pose proof(proj1 L)as(hp&_&_&_&Hp&_).
split;[|exact Buffer].
refine(YhY3 s t root stack ev rec tail l bs tx msg fence first hp(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))Call N Hp X C _ Heap Place Obs Hot).
intros owns Init;exists owns;split;[|auto].
destruct(proj1 Target ev E)as(pm&addr&Ptr&Cell& [K|K] &Where).
- refine(proj1(YgnY input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb D M Base Sys Site Time U P Sponge Nib OriginHead Early PL Fr Gap Align L(proj1 Ix)_ Before KeyGap After ltac:(lia)BA ltac:(lia)Older Marks Key Layout Fetch Call)Tables owns Init).
exists pm,addr;auto.
- refine(proj1(Ygn8 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L(proj1 Ix)_ Before KeyGap After ltac:(lia)BA ltac:(lia)Older Marks Key Layout Fetch Call)Tables owns Init).
exists pm,addr;auto.
Qed.
End Qc8h.
Module Qc8i.
Import QcY Qd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QnC BBCopy Qbvn QbkH Qbkb Qbbr QzC QbSI QbRt QzT QbhI Qbfu QbkK QbOY Qbbi QbZd QbNw QDp Qro Qas QT QYJ Qgz QdU Qan QzJ QbQw QmN Qcl QaF Qaa QbN QaG QaE Qos QQ Qbz Qai QJ Qeh QeC QN QG Qay Qsf Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhZ3 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yer s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ygm s tx ->Yb2 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaH s ev rec tail ->Y20 s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Yei s t ev rec ->Y20 t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Chain Old Obs.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yid s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
destruct(YFW s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&Slot&Account).
destruct(proj1 Target ev E)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
intros p prev I.
destruct(YhE0 p prev rec tail I)as(ch&J).
assert(Edge:Yyu s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target))ch p Edge))))as LogP.
assert(Single:Ycx s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns&Rt&All);exists owns;split;[exact Rt|].
intros q r[Eq|Bad];[injection Eq as<- <-;exact(All p prev(or_intror I))|contradiction]. }
pose proof(Ygrf s bs tx msg fence first p prev[]Single LogP)as RX.
destruct(Ymd _ _ _ _ _ N p prev I)as(AboveP&Fp).
assert(Hi:YpI s t ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros x Xhi;apply Obs;split;[right;exact Xhi|].
intro Ex;subst x;rewrite Yo in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Y4h s t ev p prev Hi Fp AboveP(proj1(proj2(proj1(proj2 X)))p prev I))as Back.
destruct(YkM s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YMf ev(ev+n2w 112)%w).
{ intros i Im Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in Im;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YMR s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Old p prev I))as(L0&Live0&Safe).
destruct(YfzU s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhi bs pl bo tx log msg fence items cache).
{ intros base len c width J0 Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J0 as[Y|[Y|[Y|[Y|[Y|[Y|[Y|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
destruct Position as[K0|K0].
- destruct(YgsD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcH s p)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q H=>Safe q(proj2(Both q H)))Off112 ltac:(lia)Lev)as(_&RT&advanced&RowsT&Apart).
apply(Y6g t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT).
intros q Hit base len c width Alloc;exact(Apart q Hit base len c width(Back base len Alloc)).
- destruct(Ygrb input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcH s p)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q H=>Safe q(proj2(Both q H)))Off112 ltac:(lia)Lev)as(_&RT&advanced&RowsT&Apart).
apply(Y6g t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT).
intros q Hit base len c width Alloc;exact(Apart q Hit base len c width(Back base len Alloc)).
Qed.
End Qc8i.
Module Qc8j.
Import QcY Qd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbvn QbWX QzC QbRt QzT QbQu Qbfu QbOY QbNw QDp Qc8g Qc8h Qc8i Qbm7 Qro Qas QT QYJ QdU Qan QzJ QbQw Qcl QaF QbN QaG QbE QaE Qos QsY QQ Qbz Qai QJ Qeh Qkf QeC Qma QaK QN QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhZ4 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yer s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ygm s tx ->Yb2 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yae s ev ->Yam t bs pl rows n bo arr tx log builder msg fence first ->YaH s ev rec tail ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Yx0 s msg ->Y20 s tail bs pl rows n bo arr tx log buf address msg fence first lo -> (rj_inv s ev rec tail l bs tx msg fence first t/\Yae t ev) /\ Y20 t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables Chain((Res&Pack) &Clear&_)Susp OldTail.
assert(Post:rj_inv s ev rec tail l bs tx msg fence first t/\Yae t ev).
2:{ split;[exact Post|].
exact(YhZ3 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Chain OldTail(proj2(proj2(proj1 Post)))). }
refine(YhZ2 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables _).
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yid s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
destruct Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
intros p prev I base len Seg watch CellX.
pose proof(YhE1 s ev rec tail bs pl tx msg fence first ws cache Chain C(proj1 Prefix)Loc(Clear ev E)Susp p prev I)as Away.
destruct C as(owns&Rt&Protect).
pose proof(Yd3 s bs tx msg fence first owns(YeO s p) (fun u v H=>proj1(Protect p prev I u v H))Rt)as RX.
assert(Old:packet_live s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
{ destruct I as[Eq|InTail];[injection Eq as<- <-;exact(Pack ev E)|exact(OldTail p prev InTail)]. }
destruct(YMR s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Old)as(L0&Live0&Safe).
destruct(YfzU s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhi bs pl bo tx log msg fence items cache).
{ intros b0 l0 c width J0 Seg0;apply(Sep0 b0 l0 c width);[|exact Seg0].
destruct J0 as[Y|[Y|[Y|[Y|[Y|[Y|[Y|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
refine(sstore_dispatch_word(YeO s p)base len watch ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L(proj1 Ix) (proj1 Target ev E)Before KeyGap After O BA Low Older Marks Above(YRR s bs pl rows n bo arr tx log builder msg fence first Joint)Key Work PW Placed Loc Prefix Sep Rows RX Away _ Packet Seg(proj2(Protect p prev I base len Seg))CellX Fetch Call).
intros q J u v c width H;exact(Safe q(proj2(Both q J))u v c width(or_introl H)).
Qed.
End Qc8j.
Module Qc8k.
Import Qno.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qnd Qc7o Qc8X QbWY QbWX QeQ Qep QmI QbRt QzT Qjl Qbfu Qui QDp QbWT QbvO Qc8j Qbm7 QcI Qas QT Qaw QYJ Qan QaF Qcp FrameIterationWork Qa4 QbT Qam Qah Qcm QaE Qos Qbq QaR QQ QaH Qb6 Qac QhM Qai Qaz QlQ QJ QY QN QG Qap Qay Qd3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import Ast.
Import ListNotations.
Lemma YhZ5 input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrc head edge ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo -> (1<clock x ->Yx0 x msg) ->Yln x ->FLOOKUP(globals x)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(n2w 85)) ->Head y/\YbZ start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Older Above Packet Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch.
pose proof(Yka input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(Prior x Past On Strict)as(_&_&Joint).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(YhYo input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Nonzero:clock en<>0).
{ intro Zero;pose proof Call as E.
rewrite evaluate_eqn in E;cbn[Yz evaluate_body extra.OPT_MMAP]in E;rewrite Fetch in E.
change(extra.OPT_MMAP(eval en) [])with(@Some(list(panSem.v 64)) [])in E.
cbn[option.OPTION_BIND]in E.
lazymatch type of E with context[lookup_code ?c ?f ?vs]=>destruct(lookup_code c f vs)as[[? [? ?]]|];[rewrite Zero in E|];discriminate E end. }
change(clock x-1<>0)in Nonzero;specialize(Clear ltac:(lia)).
destruct(Yfe x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yac guestAst _ s0 D)as Base.
assert(FromHead:reached driver head Yz en).
{ refine(Ykn _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Ycl head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(Yog bs tx msg fence first x en eq_refl Targets)as Ready.
assert(HeadU:YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u).
{ refine(YhDM input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path FromHead TimeSys _ Je SP Nib PL Before After O BA Low Older Above Packet KeyGap Kpl Fetch Call Ge Key ltac:(lia)Ready Len).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))). }
assert(Old:Y20 en tail bs pl rows n bo arr tx log buf address msg fence first lo)by exact(Yg9A(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(proj2(proj2 Live)ev rec tail Cs)).
destruct(YhZ4 input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Here TimeSys N(proj1 J) (proj1(proj2 J)) (proj1(YrF x en Meter eq_refl))Je SP Nib OriginHead(ex_intro _ driver Path)PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key(proj1(proj2 Ready)) (proj2(proj2(proj1(proj1 Je))))Older Above Packet Ready Len Buf(proj1(proj1(proj1 HeadU))) (conj(proj1 Cs)(conj(proj1(proj2 Cs))(YhF(dec_clock x)en ev rec((ev,rec)::tail)eq_refl(proj2(proj2 Cs))))) (Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack) (YhXi x en msg eq_refl Clear)Old)as(Post&Rows).
exact(conj Post(conj HeadU(fun _=>Rows))).
Qed.
End Qc8k.
Module Qc8l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd QbWX QeQ QzT Qbfu Qc8W QDp Qc8k QbvR Qbm7 Qbv6 Qbvl QT QYJ Qan Qa4 QaE Qbq QaR QaH Qb6 Qbd Qai QJ QN QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhZ6 start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrc head cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ Ye2 bs tx msg fence first x/\YfY x bs pl rows n bo arr tx log buf address msg fence first lo/\ (1<clock x ->Yx0 x msg) /\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yeu=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhDv start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhDQ ->YhDv start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhCx.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After Older Above Packet Le Prior Credit Snap PL Other.
refine(YhYn start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop D Eq Sys Path U P Time Floor Nib ltac:(lia)BA ltac:(lia)Gap Before After Le Prior Credit Snap PL _).
intros x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)85)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(YhDR _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx&Targets&Pack&Clear&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(YhZ5 input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop D U P Sys Path Time Floor Nib O BA Low Gap Before After Older Above Packet Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qc8l.
Module Qc8m.
Import QeG.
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
Import Qat Qae Qaa Qau QQ QJ.
Open Scope N_scope.
Import QaQ Qbh QbC Qbl.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qau Qbh Qat Qae Qa8 QQ QJ Qbi QaQ Qbl QbC Qdi.
Import Base.
Import words alignment.
Import Qaa QQ QJ Qat Qae Qbi Qbh Qbl QbC Qdi Qa8 QaQ.
Import QeG QbpU QuB Qqv QBU Qb8P QKn Qc2p Qbpn Qb2.
Theorem YhZ7 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop):Y7 s bs tx msg fence first owns ->YFL s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->w2n msg+176<=w2n packet ->owns packet bytes ->memaddrs t=memaddrs s ->be t=be s -> (forall h,Yn s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Ye7 s bs arr ->Ye7 t bs arr.
Proof.
intros Runtime(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&_)After Own Dom Byte WriteAll R0.
pose proof Runtime as(h&os&fs&ws&Ptr&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,YiJ bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Write;unfold YC in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcI s hp _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(YhY s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaD t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.
Theorem YhZ8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:mapped s ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) -> (forall k,List.In k YrY ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(T&C&S)After Own Len D B Keep Keys St.
pose proof T as(h&os&fs&ws&H&_&_&Bs&Tx&Fence&_&_&_&_&_&_&_&_&_&Limit).
pose proof(Limit packet bytes Own)as(_&_&End).
pose proof(w2n_lt h).
assert(Hp:forall p,Yn s p ->Yn t p)by(intros p P;unfold Yn;rewrite Keys by(cbn;tauto);exact P).
split.
- apply(Yh2a s t bs tx msg fence first owns packet bytes T Own Len ltac:(lia)ltac:(lia)After ltac:(lia));try assumption;apply Keys;cbn;tauto.
- split.
+apply(YhQ1 s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)h h msg fence first owns packet bytes M C H(Hp h H)(N.le_refl _)T Own After ltac:(lia));try assumption;try(apply Keys;cbn;tauto).
intros a _ Apart;apply Keep;intros i I E;subst a;rewrite Yo in Apart by lia;lia.
+apply(Yezp s t bs tx buf arr msg fence first owns T S D B Hp St).
intros p P a _ A;apply Keep;intros i I E;subst a.
destruct A as[Early|(b&len&Cell&Away)].
*rewrite Yo in Early by lia;lia.
*specialize(Away packet bytes Own);unfold YU in Away;unfold YC in Cell;rewrite Yo in Cell by lia;lia.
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
Import QqT Qzh Qas QT Qaa QJ Qfv Qat Qa8.
Open Scope N_scope.
Import lemmas.
Import list.
Import extra.
Import Qbq1 Qbpo Qcy Qgm QtF Qau Qab.
Lemma YhZ9 {F}(s:state 64 F)ws bs pl msg X Y item q:YhB s ws bs pl msg X item ->YhB s ws bs pl msg Y q ->q=item.
Proof.
intros(_&_& (_&P) &_&_& (top&B' &W' &S' &T') &_) (_&_& (_&Slot) &_&_& (stop&B&W&S&T) &_).
refine(Ya9 s stop top q item(conj B(conj W(conj S(YKU _ _ _ _ _ _ T)))) (conj B'(conj W'(conj S'(YKU _ _ _ _ _ _ T'))))_).
congruence.
Qed.
Definition YhZA {F}(b:state 64 F)bs pl msg sources:=forall ws item X,FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->YhB b ws bs pl msg X item ->forall p k,YdL msg item p k ->forall q l,Yde sources q l ->YU q l p k.
Lemma YhZB {F}(s t b:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet sources:Yh2b s bs pl rows n bo arr tx log buf msg fence first packet -> (forall r,List.In r sources ->Yau r=32 ->cache_safe_row s r) ->88<=w2n pl ->w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yj b=Yj t ->YhZA b bs pl msg sources.
Proof.
intros(ws&item&kb&PW& (Live&_) &Placed&Loc&Gap)Rows Low Bound Fit D Byte Keep Name Frame.
pose proof Live as(h&Ptr&_&_&_&W&Slot&Width&Older&Ready).
assert(Data:YhB s ws bs pl msg(YdL msg item)item).
{ exact(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj(ex_intro _ h Ready)(conj Loc(fun _ _ J=>J)))))))). }
change(YhZA(Yj b)bs pl msg sources);rewrite Frame.
change(YhZA t bs pl msg sources).
intros w q X Key At p k High u l(r&I&Size&Seg).
rewrite Name,W in Key;injection Key as<-.
assert(Next:YhB t ws bs pl msg(YdL msg item)item).
{ refine(Yh1i s t ws bs pl msg _ item Low D Byte _ _ Data).
- intros c len a J C;apply Keep;intros i Lt E;subst a.
pose proof(Gap c len J)as Apart;unfold YC in C;unfold YU in Apart.
rewrite Yo in C by lia;lia.
- intros a _ E;apply Keep;intros i Lt Eq;subst a;rewrite Yo in E by lia;lia. }
pose proof(YhZ9 t ws bs pl msg _ _ item q Next At)as Eq;subst q.
exact(Rows r I Size ws item Live u l p k Seg(proj1 High)).
Qed.
End Qc8n.
Module Qc8o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QdB QqE Qat QeN.
Open Scope N_scope.
  Definition YhZC(z y:YzW):YzW:=fun ad k b len=>YxO(z ad k)b len/\YxO(y ad k)b len.
Lemma YhZD(z:word 64->N->Prop)b n m:YxO z b n ->m<=n ->YxO z b m.
Proof. intros(p&l&H&A&B)L;exists p,l;split;[exact H|lia]. Qed.
Lemma YhZE(z:word 64->N->Prop)b n:z b n ->YxO z b n.
Proof. intros H;exists b,n;split;[exact H|lia]. Qed.
Lemma YhZF {F}(s:state 64 F)z y ad k off width:YL9 s(z ad k)ad off width ->YL9 s(y ad k)ad off width ->YL9 s(YhZC z y ad k)ad off width.
Proof.
intros(l&d&n&c&A&W&B&C&D&E&G&H&L&R) (l' &d' &n' &c' &A' &W' &B' &C' &D' &E' &G' &H' &L' &R').
rewrite A in A';injection A' as<-.
pose proof(proj1 W')as J;rewrite(proj1 W)in J;injection J as<-.
assert(Header:YxO(YhZC z y ad k)l 24)by(apply YhZE;exact(conj L L')).
destruct(N.le_ge_cases c c')as[U|U].
- exists l,d,n,c;do 9(split;[assumption|]).
apply YhZE;split;[exact R|exact(YhZD _ _ _ _ R' (N.mul_le_mono_r _ _ width U))].
- exists l,d,n',c';do 9(split;[assumption|]).
apply YhZE;split;[exact(YhZD _ _ _ _ R(N.mul_le_mono_r _ _ width U))|exact R'].
Qed.
Definition joined_parts(a b:word 64->N->Prop)p k:=a p k \/b p k.
Definition YhZG(r t:word 64->Prop)ad:=r ad/\t ad.
Lemma YhZH {F}(s:state 64 F)hp a b r t z y:account_list_catalog s hp a r z ->account_list_catalog s hp b t y ->account_list_catalog s hp(joined_parts a b)(YhZG r t)(YhZC z y).
Proof.
intros[L R C D E H] [L' R' C' D' E' H'];constructor.
- intros ad[A B]k;exact(YhZF s z y ad k _ _(L ad A k)(L' ad B k)).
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
Lemma YhZI a b r t z y p n:YcL a r z p n \/YcL b t y p n ->YcL(joined_parts a b)(YhZG r t)(YhZC z y)p n.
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
Import lemmas.
Import Qc8o QdB QCh Qb4r QdN Qes.
Open Scope N_scope.
Lemma YhZJ {F}(s:state 64 F)(hp:word 64)tab k n o pos cap nx k' n' o' pos' cap' nx':YdQ s tab k n o pos 20 24 cap ->Ydj s tab(n2w 0)nx cap 24 ->w2n o+(cap+1)*8<=w2n hp ->YdQ s tab k' n' o' pos' 20 24 cap' ->Ydj s tab(n2w 0)nx' cap' 24 ->w2n o'+(cap'+1)*8<=w2n hp ->k=k' /\n=n' /\o=o' /\cap=cap'.
Proof.
intros(_&_&_&_&_&_&_&K&N0&_&O)H B(_&_&_&_&_&_&_&K' &N' &_&O')H' B'.
refine(conj(Yeru _ _ _ _ _ K K')(conj(Yeru _ _ _ _ _ N0 N')(conj(Yeru _ _ _ _ _ O O')_))).
pose proof(w2n_lt hp);apply Yerv;[lia|lia|].
exact(Yeru s tab 80 _ _(H 80 _(or_intror(or_intror(or_introl eq_refl)))) (H' 80 _(or_intror(or_intror(or_introl eq_refl))))).
Qed.
Lemma YhZK {F}(s:state 64 F)hp tab a b(r t:word 64->Prop):Yov s hp tab 20 24 a(fun _ ad=>r ad) ->Yov s hp tab 20 24 b(fun _ ad=>t ad) ->Yov s hp tab 20 24(joined_parts a b)(fun _ ad=>YhZG r t ad).
Proof.
intros[(k&n&o&h&L&H&R&J&K&N0&O&B&S)| ((k&n&o&h&pos&nx&S& ((L&H) &U) &D&E&J&K&N0&O&B) &T)] [(q&m&w&i&L' &H' &R' &J' &Q&M&W&B' &S')| ((q&m&w&i&pos' &nx' &S' & ((L' &H') &U') &D' &E' &J' &Q&M&W&B') &T')];destruct(YhZJ s hp tab _ _ _ _ _ _ _ _ _ _ _ _ L H B L' H' B')as(Ek&En&Eo&Ec);subst q m w.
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
pose proof(Yeru _ _ _ _ _ A A')as Eq;subst ns'.
pose proof(Yeru _ _ _ _ _ C C')as Eq;subst next'.
exists ns,next;split;[exact A|split;[exact C|]].
intros j v Valid Link Value u Agree;split.
*apply(Values j v Valid Link Value u);intros b0 len x P;apply Agree;now left.
*apply(Values' j v Valid Link Value u);intros b0 len x P;apply Agree;now right.
Qed.
Lemma YhZL {F}(s:state 64 F)hp tab a b r t z y:YcW s hp tab a r z ->YcW s hp tab b t y ->YcW s hp tab(joined_parts a b)(YhZG r t)(YhZC z y).
Proof.
intros(H&N0&L&B&I&C)(_&_&_&B' &I' &C').
refine(conj H(conj N0(conj L(conj _(conj(YhZK s hp tab a b r t I I') (YhZH s hp a b r t z y C C')))))).
intros p n[A|A];[exact(B p n A)|exact(B' p n A)].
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
Import Ast.
Import lemmas.
Import Qc8o Qc8p QdB QCV Qlt Qae QeN Qat.
Open Scope N_scope.
  Lemma YhZM {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X(extra:word 64->N->Prop):YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X s dir packet) ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ ps rs zs=>forall p l,extra p l ->YcL ps rs zs p l) ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun h ps rs zs=>Ymz X s dir packet h ps rs zs/\ forall p l,extra p l ->YcL ps rs zs p l).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&D&B&Y&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Warm) & (origin&registry&regions&Inv&Ac&Private) &ix&Ix&Size&Rd&Prot) &IX) (_&h&b&t&y&_&_&_&H&Dir&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&More) &_).
assert(h=hp)by(unfold Yn in A,H;rewrite A in H;now injection H);subst h.
pose proof(YhZL s hp dir parts b records t zones y D Dir)as Joint.
pose proof(YhZI parts b records t zones y)as Both.
assert(Ret:forall p l,YcL parts records zones p l ->YcL(joined_parts parts b)(YhZG records t)(YhZC zones y)p l).
{ intros p l P;apply Both;now left. }
split;[exact T|exists hp,(joined_parts parts b),(YhZG records t),(YhZC zones y),old,fresh,index].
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
End Qc8q.
Module Qc8r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qzh Qas QbU QCV Qlt Qat Qau.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qc8q QOG QeP QPu QtF QIN QCz.
  Lemma YhZN {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item len0 segs:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YjZ b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 segs ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ymz X s dir packet) ->YOG s dir buf ->w2n buf+64<=w2n tx -> (forall p k,YdL msg item p k ->segs p k) -> (forall p k,segs p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) -> (forall p k,YdL msg item p k ->forall q l,Yde sources q l ->YU q l p k) ->Yh47 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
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
+exact(Yey s bs tx msg fence first _ _ Runtime(fun p k H=>or_intror(Incl p k H))).
+apply(YhZM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
destruct Slab as(T&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat&Protect) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;destruct(Inside p k(Incl p k High))as(Low&Upper).
exact(Yemz _ _ _ _ _ _ _ Protect Low Upper).
Qed.
End Qc8r.
Module QNH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QqT Qzh Qas QbU QCV Qlt Qau.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QOG QPu QCz.
Import Qc8n Qc8r QbpN Qbpk QAG.
Definition YTm {F}(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\ YhB s ws bs pl msg X item/\ Yh47 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Lemma YhZO {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item len0 segs ws seed:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YjZ b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 segs ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ymz X s dir packet) ->YOG s dir buf ->w2n buf+64<=w2n tx -> (forall p k,YdL msg item p k ->segs p k) -> (forall p k,segs p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->YhZA b bs pl msg sources ->88<=w2n pl ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YhB b ws bs pl msg seed item ->(forall p l,seed p l ->X p l) ->memaddrs s=memaddrs b ->be s=be b ->Ym3 b s tx(Yh2P pl bs) ->YTm s s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Src Reg Span Hi Incl Inside Peer Low W W' Data Ext Dom Byte(_&Keep).
split;[exact Low|exists ws,item;split;[exact W'|split]].
- pose proof Data as(_&_&_&_&_&_&_&InX).
refine(YwY s ws bs pl msg(YdL msg item)X item _(fun p l J _=>Ext p l(InX p l J))).
refine(Yh2O b s ws bs pl msg _ item Low Dom Byte _(fun a A E=>Keep a(conj A E))(YwY b ws bs pl msg seed _ item Data(fun p l J _=>J))).
intros p k a J;exact(proj1(proj2(proj2 Src))p k a(Incl p k J)).
- exact(YhZN b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item len0 segs Src Reg Span Hi Incl Inside(Peer ws item seed W Data)).
Qed.
End QNH.
Module QsH.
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
Import QdB Qel Qln Qau Qa8.
Open Scope N_scope.
  Definition Yt6 {F}(s:state 64 F)hp tab(v:word 64):=forall ps rs zs,YcW s hp tab ps rs zs ->rs v.
Lemma YMM {F}(s:state 64 F)hp tab parts records zones:YcW s hp tab parts records zones ->YcW s hp tab parts(Yt6 s hp tab)zones.
Proof.
intros D;pose proof D as(H&N0&L&B&Index&Lists).
assert(Sub:forall v,Yt6 s hp tab v ->records v)by(intros v R;exact(R _ _ _ D)).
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
Lemma YH0 {F}(s:state 64 F)hp tab a b t z y p n:YcW s hp tab b t y ->YeK s hp tab a(Yt6 s hp tab)z p n ->YeK s hp tab b t y p n.
Proof.
intros D[Piece|[(R&E)|(ad&k&R&Slot&E)]].
- exact(YwP s s hp hp tab b a t y D ltac:(intros;reflexivity)p n(or_introl Piece)).
- right;left;exact(conj(R _ _ _ D)E).
- right;right;exists ad,k;exact(conj(R _ _ _ D)(conj Slot E)).
Qed.
End QsH.
Module QxT.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qln Qel QdB Qau Qat Qa8 Qb2 Qcy QcA.
Import QqE QBR Qgi QZ Qaa.
Open Scope N_scope.
  Definition YhZP {F}(s:state 64 F)(records:word 64->Prop)(region:word 64->N->Prop):=forall ad,records ad ->forall k,YL9 s region ad(Yvg k)(Yuu k).
Lemma YhZQ {F}(s t:state 64 F)hp tab parts records zones area:YhZP s records area -> (forall b len,YeK s hp tab parts records zones b len ->forall a,YC b len a ->memory t a=memory s a) ->YhZP t records area.
Proof.
intros Lists Same;intros ad A k;destruct(Lists ad A k)as(l&d&n&cap&Slot&Words&Used&Cap&Width&Order&Before&Span&Head&Buf).
assert(Field:Yl t ad(Yvg k)=Word l).
{ unfold Yl;rewrite(Same ad 40(or_intror(or_introl(conj A eq_refl))));[exact Slot|unfold YC].
assert(O:Yvg k<=32)by(destruct k;cbn;lia);rewrite Yo by(pose proof(w2n_lt l);lia);lia. }
assert(Header:forall off,off<=16 ->Yl t l off=Yl s l off).
{ intros off O;unfold Yl;apply(Same l 24);[right;right;exists ad,k;auto|unfold YC;rewrite Yo by(pose proof(w2n_lt d);lia);lia]. }
exists l,d,n,cap;split;[exact Field|split;[unfold Yfa;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
Qed.
  Definition YhZR {F}(s:state 64 F)hp directory segments records zones(region:word 64->N->Prop) := (forall b len,YeK s hp directory segments records zones b len ->region b len) /\ (forall item,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq item)) ->YaD s hp item ->forall b len,YV item b len ->region b len) /\YhZP s records region.
Lemma YhZS {F}(s t:state 64 F)hp top directory segments more records zones region index:YcW s hp directory segments records zones ->YhZR s hp directory segments records zones region -> (forall b len,YeK s hp directory segments records zones b len ->forall a,YC b len a ->memory t a=memory s a) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaD s hp index ->YaD t top index ->YhZR t top directory more records zones region.
Proof.
intros Dir(Directory&Index&Lists)Keep Global Same Old New;split.
- intros b len Piece;apply Directory.
exact(YwP s t hp top directory segments more records zones Dir Keep b len Piece).
- split;[|exact(YhZQ s t hp directory segments records zones region Lists Keep)].
intros item Name Ready b len Piece.
assert(At:Yq item=Yq index).
{ rewrite Same,Global in Name;now injection Name. }
pose proof(Ya9 t top top item index(YaQ t top item Ready)(YaQ t top index New)At)as ->.
exact(Index index Global Old b len Piece).
Qed.
Import Qe3 Qf5 Qeu QdB QjQ Qas Qab QlT QWZ.
Definition Ypc {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones,YcW s hp directory segments records zones/\ Ymr s hp bs pl rows n bo arr tx log builder segments records zones/\ Yrr s bs pl rows n bo arr tx log builder buf segments records zones/\ Yw3 directory records zones floor/\floor<=w2n hp/\ YTE segments records zones bs tx buf cell/\ YhZR s hp directory segments records zones region.
Lemma YhZT {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:Ypc s bs pl rows n bo arr tx log buf cell directory floor region ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&_).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma YZb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:Yj t=Yj s ->Ypc s bs pl rows n bo arr tx log buf cell directory floor region ->Ypc t bs pl rows n bo arr tx log buf cell directory floor region.
Proof.
intros Same(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segments,records,zones;split.
- exact(YuU s t hp directory segments records zones Same Dir).
- split.
+change(Ymr(Yj t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+split.
*exact(YeBh s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
*split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(YhZR(Yj t)hp directory segments records zones region).
now rewrite Same.
Qed.
End QxT.
Module Q98.
Import QlT.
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
Import QdB QkK Qel Qln QQ Qat Qau Qae Qa8 QsH QxT Qab.
Open Scope N_scope.
  Definition YhZU {F}(s:state 64 F)tab area:=exists hp ps rs zs,YcW s hp tab ps rs zs/\YhZP s rs area.
Definition Y5n {F}(s t:state 64 F)tab:=forall area,YhZU s tab area ->YhZU t tab area.
Lemma YhZV {F}(s t:state 64 F)tab:Yj t=Yj s ->Y5n s t tab.
Proof.
intros E area(hp&ps&rs&zs&Dir&R).
exists hp,ps,rs,zs;split;[exact(YuU s t hp tab ps rs zs E Dir)|].
change(YhZP(Yj t)rs area);now rewrite E.
Qed.
Lemma YhZW {F}(s t:state 64 F)hp top tab ps rs zs:YcW s hp tab ps rs zs ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall p n,YeK s hp tab ps rs zs p n ->forall x,YC p n x ->memory t x=memory s x) ->Y5n s t tab.
Proof.
intros Dir M Dom Byte Ptr Grow Name Same area(h&a&r&z&D&Lists).
pose proof(proj1 D)as H;unfold Yn in H;rewrite(proj1 Dir)in H;injection H as<-.
set(required:=Yt6 s hp tab).
assert(Keep:forall p n,YeK s hp tab ps required zs p n ->forall x,YC p n x ->memory t x=memory s x).
{ intros p n P;exact(Same p n(YH0 s hp tab ps ps rs zs zs p n Dir P)). }
exists top,ps,required,zs;split.
- exact(Yp8 s t hp top tab ps ps required zs(YMM s hp tab ps rs zs Dir)M Dom Byte Ptr Grow(or_introl eq_refl)Name Keep).
- refine(YhZQ s t hp tab ps required zs area _ Keep).
intros ad A k;exact(Lists ad(A _ _ _ D)k).
Qed.
End Q98.
Module Qc8s.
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
Import QDs Qhk Qau Qa8 Qat Qae QcP QbG Qa0 Qdi QbC QaT Qbl QZ QQ QG QJ Qaf Qab Qac QU QT QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qawe QJa Qln Qqv Qe3 QAq QaQ QaK QaC QIo QbU Qawd Qawf QawZ QVW QVa.
Import Q98 Qab.
Theorem YhZX {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->reached QG.entry_call initial union_body s ->Y7 s bs tx msg fence first owns ->YzJ s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaJ]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->Y5n s t directory.
Proof.
intros regular owns M At(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&DirGap&IndexGap)Bin Tin Sizes D S Dst Src Run.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhY s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhY s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YV index b len).
assert(WithIndex:Ydd s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybq s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybq s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
destruct(YeG8 initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy(YCd s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(YhZW s t hp top directory parts records zones Dir(path_mapped _ _ _ _ M At)Dom Byte P(proj1 Span) (eq_trans(proj1(proj2 FinalDir))(eq_sym(proj1(proj2 Dir)))) (fun p n J x C=>ReadCells p n x J C)).
Qed.
Theorem YhZY {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(YPb off)s ->List.In off[24;8;40;16;48] ->Inv s ->evaluate(YPb off,s)=(None,t) ->Y5n s t dir.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeGB off Off)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaJ]))by(apply in_or_app;auto).
destruct(Ybq s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybq s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQ2 s t off bs tx(Yq source)(Yq target)(YJ _ _(proj1 M)_ _ At)Bs Ts DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
pose proof(Y7Y s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yl en bs(record_offset br)=Word(Yq target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yq target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yq source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yq source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
intros area R.
apply(YhZV end_ t dir Exit area).
exact(YhZX initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body area(YhZV s en dir Entry area R)).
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
Import lemmas.
Import Qc8o QdB Qel Qln QkK Qat QQ Qae.
Open Scope N_scope.
  Lemma YhZZ {F}(s:state 64 F)hp tab a b r t z y p n:YcW s hp tab b t y ->YeK s hp tab(joined_parts a b) (YhZG r t) (YhZC z y)p n ->YeK s hp tab b t y p n.
Proof.
intros D[Piece|[([_ R] &E)|(ad&k& [_ R] &Slot&E)]].
- exact(YwP s s hp hp tab b(joined_parts a b)t y D ltac:(intros;reflexivity)p n(or_introl Piece)).
- right;left;exact(conj R E).
- right;right;exists ad,k;auto.
Qed.
Definition YhZa {F}(s:state 64 F)tab limit:=exists hp parts records zones,YcW s hp tab parts records zones/\ forall p n,YeK s hp tab parts records zones p n ->w2n p+n<=limit.
Lemma YhZb {F}(s:state 64 F)hp tab parts records zones:YcW s hp tab parts records zones ->YhZa s tab(w2n hp).
Proof.
intro Dir;exists hp,parts,records,zones;split;[exact Dir|].
intros p n P;exact(proj2(proj2(Yn1 s hp tab parts records zones Dir p n P))).
Qed.
Lemma YhZc {F}(s t:state 64 F)hp top tab limit:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YC p n x ->memory t x=memory s x) ->YhZa s tab limit ->YhZa t tab limit.
Proof.
intros M H Stop Grow Dom Byte Key Keep(h&a&r&z&D&Low).
assert(h=hp)by(destruct D as(P&_);unfold Yn in H,P;rewrite H in P;now injection P);subst h.
assert(Read:forall p n,YeK s hp tab a r z p n ->forall x,YC p n x ->memory t x=memory s x).
{ intros p n P x X;destruct(Yn1 s hp tab a r z D p n P)as(L&N&_).
exact(Keep p n x L N(Low p n P)X). }
exists top,a,r,z;split.
- exact(Yp8 s t hp top tab a a r z D M Dom Byte Stop Grow(or_introl eq_refl)Key Read).
- intros p n P;exact(Low p n(YwP s t hp top tab a a r z D Read p n P)).
Qed.
End Qc8t.
Module Qc8u.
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
Import Qe3 Qau Qbh QbG Qa0 QeN QcP Qat Qfw Qae QaK QaT Qa8 QQ QT QJ QZ QaP Qb2 QkK Qel Qbi Qit QdB Qbl QbC Qdi Qeu Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qit QQ QbG Qab QJ QaK Qat Qae.
Open Scope N_scope.
Import Qbi Qbh Qbl QbC Qdi Qa0 Qa8 Ql5 Qln QIo Qc3u Qc8t Qc8o Qc8p QeN.
Theorem YhZd {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp packet bytes limit:YhZa s dir limit ->mapped s ->Yn s hp ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->YzJ s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->exists parts records zones old fresh index,let members:=old++fresh in let reg:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in YcW s hp dir parts records zones/\ (forall p n,YeK s hp dir parts records zones p n ->w2n p+n<=limit) /\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\List.Forall2(YaV s tx)tx_rows fresh/\ Ydd s hp reg members/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) /\YaD s hp index/\ forall(t:state 64 F)top,Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s -> (forall b len a,YhS9 s hp bs tx dir parts records zones members index b len ->YC b len a ->memory t a=memory s a) ->YzJ t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(h2&b&t0&y&D2&Low2)M Ptr Before TxEnd(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&DirAway&IndexAway).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(h2=hp)by(destruct D2 as(A2&_);unfold Yn in A2;rewrite Ptr in A2;now injection A2);subst h2.
assert(Joined:exists parts records zones,YcW s hp dir parts records zones/\ (forall p n,YeK s hp dir parts records zones p n ->w2n p+n<=limit) /\ (forall r,List.In r(old++fresh) ->YuV parts records zones r) /\ YuV parts records zones index/\Yw3 dir records zones floor/\ YTE parts records zones bs tx buf cell/\ (forall p n,YeK s hp dir parts records zones p n ->YU p n packet bytes)).
{ pose proof(YhZI parts b records t0 zones y)as Both.
assert(Ret:forall p l,YcL parts records zones p l ->YcL(joined_parts parts b)(YhZG records t0)(YhZC zones y)p l).
{ intros p l P;apply Both;now left. }
exists(joined_parts parts b),(YhZG records t0),(YhZC zones y).
split;[exact(YhZL s hp dir parts b records t0 zones y Dir D2)|].
split;[intros p n0 P;exact(Low2 p n0(YhZZ s hp dir parts b records t0 zones y p n0 D2 P))|].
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
*exact(YwP s s hp hp dir parts(joined_parts parts b)records zones Dir ltac:(intros;reflexivity)p n0(or_introl Piece)).
*right;left;exact(conj R E).
*right;right;exists ad,k;auto. }
clear Dir D2 Low2 Sep Safe Floor Regions DirAway parts records zones b t0 y.
destruct Joined as(parts&records&zones&Dir&Ceiling&Sep&Safe&Floor&Regions&DirAway).
set(reg:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
exists parts,records,zones,old,fresh,index;cbn zeta;split;[exact Dir|split;[exact Ceiling|]]. refine((conj B(conj T(conj Group(conj Name(conj Ready _)))))).
intros t top Stop Grow Accounts K Dom Byte Write.
assert(BsRead:forall a,YC bs 80 a ->memory t a=memory s a)by(intros;apply(Write bs 80);[left;auto|assumption]).
assert(TxRead:forall a,YC tx 72 a ->memory t a=memory s a)by(intros;apply(Write tx 72);[right;left;auto|assumption]).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a)by(intros r I b len a Seg W;apply(Write b len);[right;right;left;exists r;auto|exact W]).
assert(Parts:forall b len,YeK s hp dir parts records zones b len ->forall a,YC b len a ->memory t a=memory s a)by(intros b len Part a W;apply(Write b len);[right;right;right;left;exact Part|exact W]).
assert(Ix:YaD t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Wd;apply(Write b len);[right;right;right;right;exact Seg|exact Wd]. }
pose proof(Yp8 s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact BsRead]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact TxRead]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(Yly s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply TxRead;unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(YwP s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
End Qc8u.
Module Qc8v.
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
Import Qau Qbh QbG Qa0 Qat Qfw Qae QaK QaC QaT Qa8 QQ QT QJ QZ QaP Qb2 Qel Qbi Qit QdB Qbl Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT Qaa Qit QQ QbG Qab QJ QaK Qat Qae Qad.
Open Scope N_scope.
Import Qbh Qbl Qa0 Qa8 Qln QVG Qc3x QawZ Qqv Qbi QbU QfQ Qc3y Qc8t Qc8u.
Theorem YhZe {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src limit:let bytes:=w2n stop-w2n packet in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in YhZa s dir limit ->mapped s ->Inv s ->YhSD s bs tx dst src ->exists hp old fresh warm parts records zones ix,let members:=(old++fresh)++warm in let reads:=YhSG s hp owns members dir parts records zones ix in Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\YcW s hp dir parts records zones/\ (forall p n,YeK s hp dir parts records zones p n ->w2n p+n<=limit) /\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\List.Forall2(YaV s tx)tx_rows fresh/\ List.Forall2(YaV s msg)message_access_rows warm/\Ydd s hp owns members/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) /\YaD s hp ix/\ (forall b len,reads b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ forall(t:state 64 F)top,Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b len a,reads b len ->YC b len a ->memory t a=memory s a) -> (Inv t/\YhSD t bs tx dst src) /\forall a,YgA pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv LowDir Map[G C] (Ds&Ss).
pose proof G as(hp&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
destruct(YAr s bs tx msg fence first hp owns G H)as(old&fresh&warm&B&T&Warm&RG&Runtime).
destruct(YhZd s bs pl rows n bo arr tx log buf cell dir floor hp packet bytes limit LowDir Map H ltac:(lia)ltac:(lia)C)as(parts&records&zones&os' &fs' &ix&Dir&Low&CB&CT&CG&Name&Ready&Catalog).
assert(O:os'=old).
{ apply(YhY s hp hp bs _ _ _ CB B);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fs'=fresh).
{ apply(YhY s hp hp tx _ _ _ CT T);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os' fs';exists hp,old,fresh,warm,parts,records,zones,ix;cbn zeta.
refine(conj H(conj A(conj Fit(conj Dir(conj Low(conj B(conj T(conj Warm(conj RG(conj Name(conj Ready(conj _ _)))))))))))).
- intros b len[[Owned|(r&I&Seg)]|[Piece|Ix]].
+exact(Bounds b len Owned).
+destruct(proj1(proj1 RG r I))as(Base&Width&Wide&Live);exact(YcI s hp _ _ _ _ Live Base Wide b len Seg).
+exact(Yn1 s hp dir parts records zones Dir b len Piece).
+destruct Ready as(Base&Width&Wide&Live);exact(YhM _ _ _ _ _ _ Live Base Wide b len Ix).
- intros t top P Al Span Globals Dom Byte Keep.
assert(Out:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Wd;exact(Keep b len a(or_introl(or_introl O))Wd)).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
assert(Next:Inv t).
{ split.
- apply(Runtime t top P Al Span(Globals _ ltac:(cbn;tauto))(Globals(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[B0|[T0|[M0|(r&b&len&I&Seg&Wd)]]].
+exact(Out bs 80 a BO B0).
+exact(Out tx 72 a TO T0).
+apply(Out fence(w2n first-w2n fence)a);[left;right;auto|unfold YC in*;lia].
+exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj I Seg))))Wd).
- apply(Catalog t top P(proj1 Span)(Globals(strlit "bal_accounts")ltac:(cbn;tauto))(Globals(Yag false)ltac:(cbn;tauto))Dom Byte).
intros b len a[(-> & ->)|[(-> & ->)|[(r&I&Seg)|[Piece|Ix]]]]Wd.
+exact(Out bs 80 a BO Wd).
+exact(Out tx 72 a TO Wd).
+exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I))Seg))))Wd).
+exact(Keep b len a(or_intror(or_introl Piece))Wd).
+exact(Keep b len a(or_intror(or_intror Ix))Wd). }
split;[split;[exact Next|split;unfold Yl;[rewrite(Out bs 80 _ BO);[exact Ds|]|rewrite(Out tx 72 _ TO);[exact Ss|]];unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]|].
assert(PO:YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(BB:YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl PO))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl BB)))).
intros a Field;apply(YeFC s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R Wd;exact(Out b len x(or_introl(or_introl(or_introl R)))Wd).
Qed.
End Qc8v.
Module Qc8w.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qau Qd6 QnE Ql0 Qa8 Qat QQ QG QJ Qaf QY Qab Qac QU Qad Qae QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qawc QaK QDN Q0X QacE QayE.
Section Older.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yq src).
Hypothesis Dst:Ya start(strlit "dst")(Yq dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:Yau src=Yau dst.
Hypothesis Unique:forall q,List.In q rows ->Yq dst<>Yq q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
  Definition YhZf(s:state 64 F):=YeG3 start hp owns dst rows s/\ forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yq dst) ->YC b len x ->memory s x=memory start x.
Lemma YhZg s t rv:reached union_body start setter s ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->YhZf(Yj s) ->YhZf(Yj t).
Proof.
intros At Run(Inv&Same);split.
- exact(YeG4 initial start hp owns dst rows src M Root Src Dst Peer Width Unique Bounds s t rv At Run Inv).
- destruct Inv as(h&a&H&A& (Low&Hi) &Origin&Strong&Group&Keep).
apply(YUL(Yj s)s h owns _ eq_refl)in Group.
pose proof(proj1(proj1 Group src(or_intror Peer)))as Ready.
pose proof(YeG2 s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(YblJ initial start s(Yq src)(Yq dst)_(proj1 M)Root Src Dst At Rows)as(key&value&T&K&V&Fit&Query).
intros b len x B L End Cell.
set(r:=YdP dst a)in*.
change(YaD s h r)in Strong.
pose proof Strong as(Base&_&Str&Cont).
pose proof(YhM _ _ _ _ _ _ Cont Base Str(Yq r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Limit).
change(w2n b+len<=w2n(Yq r))in End.
transitivity(memory s x);[|exact(Same b len x B L End Cell)].
refine(Yd7A s t h r key value rv b len Strong(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))H Hi T K V B L ltac:(lia)_ Run x Cell).
intros c n Seg;left;exact(N.le_trans _ _ _ End(ready_segments_above s h r Strong c n Seg)).
Qed.
Theorem YhZh t rv:Yn start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaD start hp dst ->Ydd start hp owns(dst::rows) ->evaluate(union_body,start)=(Some(panSem.Return rv),t) ->forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yq dst) ->YC b len x ->memory t x=memory start x.
Proof.
intros H A Hi Strong G Run.
assert(Seed:YhZf(Yj start)).
{ split;[|intros;reflexivity].
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(YUL start(Yj start)hp owns _ eq_refl G). }
exact(proj2(Ybku start YhZf(YJ _ _(proj1 M)_ _ Root)YhZg t rv Run Seed)).
Qed.
End Older.
End Qc8w.
Module Qc8x.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qau Qd6 QnE Ql0 Qa8 Qat QQ QG QJ Qab QU Qae QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaK QDN Qw1 QOm.
Import Classical.
Import panProps.
Import Qc8w.
Theorem YhZi {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:mapped initial ->reached QG.entry_call initial union_body en ->Yj en=Yj s ->Yj t=Yj fin ->Ya en(strlit "src")(Yq src) ->Ya en(strlit "dst")(Yq dst) ->List.In src(old++o1++o2) ->Yau src=Yau dst ->YaD s hp dst ->YhU s hp owns bs ts arr old(o1++dst::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yq dst) ->YC b len x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaD en hp dst)by(change(YaD(Yj en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:Ydd en hp owns(dst::rows)).
{ apply(YUL s en hp owns _ Fen);exact(YeX3 s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->Yq dst<>Yq q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
intros b len x B L End Cell.
change(memory(Yj t)x=memory(Yj s)x);rewrite Ft,<-Fen.
exact(YhZh initial en hp owns dst rows src M Root Src Dst Peer Width Unique Bounds fin rv Hen Ah Hi ReadyDst GrpE Eu b len x B L End Cell).
Qed.
End Qc8x.
Module Qc8y.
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
Import Qau Qbh Qa0 Qfw Qae QaK QaC QaT Qa8 QU QQ QT Qaf QJ QaP Qb2 Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT QU Qit QQ Qac Qab QJ QaK Qae.
Open Scope N_scope.
Import Qbh Qa0 Qa8 Qln Qc3x QawZ Qqv QbU QfQ Qc8t Qag QJa Q8b QFO.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import Qc8v Qc8x Qw1 Qb9G.
Definition YhZj {F}(s:state 64 F)tx msg(owns:word 64->N->Prop)limit:= (forall b len,owns b len ->w2n b+len<=limit) /\ (forall hp fresh warm,List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm -> (forall r,List.In r(fresh++warm) ->Ybi s hp r) ->forall r,List.In r(fresh++warm) ->forall b len,YV r b len ->w2n b+len<=limit) /\ (forall hp ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b len,YV ix b len ->w2n b+len<=limit).
Theorem YhZk {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit hp regions old o1 dst o2 src rv:let bytes:=w2n stop-w2n packet in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped initial ->reached QG.entry_call initial body s ->Ya s(strlit "src")(Yq src) ->Ya s(strlit "dst")(Yq dst) ->List.In src(old++o1++o2) ->Yau src=Yau dst ->YaD s hp dst ->YhU s hp regions bs tx arr old(o1++dst::o2) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->limit<=w2n(Yq dst) ->YhZj s tx msg owns limit ->YhZa s dir limit ->Inv s ->YhSD s bs tx bw ow -> (Inv t/\YhSD t bs tx bw ow) /\forall a,YgA pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv M At S D Peer Width Ready Top Run Age(Own&Side&Index)OldDir Live Cells.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YhZe s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit OldDir Ms Live Cells)as(h&os&fs&ws&parts&records&zones&ix&H&A&Fit&Dir&Low&B&T&W&Group&Name&Ix&Bounds&Restore).
pose proof Top as(Ptr&_&_&_&_&Bind&_&_&G&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(os=old).
{ apply(YhY s hp hp bs _ _ _ B Bind);intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl I)))). }
subst os.
assert(R:forall r,List.In r(fs++ws) ->Ybi s hp r).
{ intros r I;refine(proj1(proj1 Group r _));rewrite<-List.app_assoc;apply in_or_app;right;exact I. }
pose proof(YhZi initial s s t t hp regions bs tx arr old o1 dst o2 src rv M At eq_refl eq_refl S D Peer Width Ready Top Run)as Older.
destruct(Yf2Z initial s s t t hp regions bs tx arr old o1 dst o2 src rv M At eq_refl eq_refl S D Peer Width Ready Top Run)as(top&a&Grow& (P&Al&Max&_) &_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Restore t top P Al(conj Grow Max)_ Dom Byte _).
- intros k InK;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct InK as[<-|[<-|[<-|[<-|[]]]]].
+exact(YeFx s t rv C Run _(or_introl eq_refl)).
+exact(YeFx s t rv C Run _(or_intror(or_introl eq_refl))).
+exact(Yap _ _(proj1 union_preserves_directory_name)(body,s)C(proj2 union_preserves_directory_name)_ _ Run).
+exact(Yap _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run).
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
End Qc8y.
Module Qc8z.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qbph Q0x Qc8y Qa8 Qat Qau Qb2 Qae.
Open Scope N_scope.
Lemma YhZl {F}(s t:state 64 F)hp top ix:Yn s hp ->Yn t top ->w2n hp<=w2n top ->YaD s hp ix ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len a,YV ix b len ->YC b len a ->memory t a=memory s a) ->YNr s t.
Proof.
intros H P Grow Ready Name Dom Byte Key Keep.
refine(Yh2J s t hp top ix H Ready Name P _(eq_trans Key Name)).
destruct Ready as(Base&Width&Wide&Live).
exact(conj Base(conj Width(conj Wide(Yf8 s t hp top _ _ _(table_lanes ix)_ Live Grow Width eq_refl Dom Byte Keep)))).
Qed.
Lemma YhZm {F}(s t:state 64 F)tx msg owns limit hp top ix:Yn s hp ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->YhZj s tx msg owns limit ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YC p n x ->memory t x=memory s x) ->YNr s t.
Proof.
intros H P Grow Name Ready(_&_&Index)Dom Byte Key Keep.
refine(YhZl s t hp top ix H P Grow Ready Name Dom Byte Key _).
intros b n x B;pose proof Ready as(Base&_&Wide&Live).
destruct(YhM _ _ _ _ _ _ Live Base Wide b n B)as(L&Size&_).
exact(Keep b n x L Size(Index hp ix Name Ready b n B)).
Qed.
End Qc8z.
Module Qc90.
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
Import QDs Qhk Qau Qa8 Qat Qae QcP QbG Qa0 Qdi QbC QaT Qbl QZ QQ QG QJ Qaf Qab QU QT Qag QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qawe QJa Qln Qqv Qe3 QAq QaQ QaK QaC QIo QbU Qawd Qawf QawZ QVW QVa.
Import Qab Qc8z Q0x Qag.
Theorem YhZn {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->reached QG.entry_call initial union_body s ->Y7 s bs tx msg fence first owns ->YzJ s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaJ]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->YNr s t.
Proof.
intros regular owns M At(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&DirGap&IndexGap)Bin Tin Sizes D S Dst Src Run.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhY s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhY s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YV index b len).
assert(WithIndex:Ydd s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybq s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybq s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
destruct(YeG8 initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy(YCd s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhZl s t hp top index H P(proj1 Span)IndexReady IndexName Dom Byte(Yap _ _(proj1 union_preserves_builder_index)(union_body,s)(YJ _ _(proj1 M)_ _ At) (proj2 union_preserves_builder_index)_ _ Run)_).
intros b n0 a Seg Cell;exact(Keep b n0 a(or_introl(or_intror Seg))Cell).
Qed.
Theorem YhZo {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(YPb off)s ->List.In off[24;8;40;16;48] ->Inv s ->evaluate(YPb off,s)=(None,t) ->YNr s t.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeGB off Off)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaJ]))by(apply in_or_app;auto).
destruct(Ybq s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybq s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQ2 s t off bs tx(Yq source)(Yq target)(YJ _ _(proj1 M)_ _ At)Bs Ts DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
pose proof(Y7Y s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yl en bs(record_offset br)=Word(Yq target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yq target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yq source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yq source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
refine(YBA s en t(YEq s en Entry) (YBA en end_ t _(YEq end_ t Exit))).
exact(YhZn initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body).
Qed.
End Qc90.
Module Qfh.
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
Import QdB Qb2 QCh QkK QeN Qo0 Qel Qln Qkx QQ Qat Qau Qae Qa8.
Open Scope N_scope.
  Lemma YhZp {F}(s:state 64 F)hp tab parts records more others:Yov s hp tab 20 24 parts(fun _ v=>records v) ->Yov s hp tab 20 24 more(fun _ v=>others v) ->Yov s hp tab 20 24 parts(fun _ v=>records v/\ others v).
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
Lemma YhZq {F}(s:state 64 F)hp tab parts records zones more others zs:YcW s hp tab parts records zones ->YcW s hp tab more others zs ->YcW s hp tab parts(fun v=>records v/\others v)zones.
Proof.
intros(H&N&L&B&Index&Lists)(_&_&_&_&Alt&_).
refine(conj H(conj N(conj L(conj B(conj(YhZp s hp tab parts records more others Index Alt)_))))).
destruct Lists as[A C D E G I];constructor.
- intros v[R _];exact(A v R).
- intros v[R _];exact(C v R).
- intros v k b len[R _];exact(D v k b len R).
- intros v q k b len[R _][Q _];exact(E v q k b len R Q).
- intros v q k j[R _][Q _];exact(G v q k j R Q).
- intros v k b len[R _];exact(I v k b len R).
Qed.
Lemma YhZr parts records(others:word 64->Prop)zones b len:YcL parts records zones b len ->YcL parts(fun v=>records v/\others v)zones b len.
Proof.
intros(C&A&B);split;[exact C|split].
- intros ad[P _];exact(A ad P).
- intros ad k q n[P _];exact(B ad k q n P).
Qed.
Definition YzS {F}(s:state 64 F)dir ceiling:=exists hp parts records zones,YcW s hp dir parts records zones/\ Y7s s hp dir parts records zones ceiling.
Theorem YhZs {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes lo ceiling:Ym6 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YzS s dir lo ->lo<=ceiling ->YVS s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcL parts records zones packet bytes/\ Y7s s hp dir parts records zones ceiling).
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX) (top&more&others&zs&Alt&Pieces&Idx)Le.
assert(E:top=hp)by(pose proof(proj1 Alt)as A;unfold Yn in A,H;rewrite H in A;now injection A).
subst top.
pose proof(YhZr parts records others zones)as Shrink.
exists hp,parts,(fun v=>records v/\others v),zones,old,fresh,index.
split;[exact H|split;[exact(YhZq s hp dir parts records zones more others zs Dir Alt)|]].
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
apply(YwP s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]].
**now left.
**right;left;auto.
**right;right;exists ad,k;auto.
++intros r A R b len P;exact(N.le_trans _ _ _(Idx r A R b len P)Le).
Qed.
  Definition YrD {F}(s:state 64 F)dir ceiling parts records zones index:=exists hp,YcW s hp dir parts records zones/\ Y7s s hp dir parts records zones ceiling/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) /\ YaD s hp index.
Lemma YhZt {F}(s:state 64 F)dir ceiling parts records zones index:YrD s dir ceiling parts records zones index ->YzS s dir ceiling.
Proof.
intros(hp&D&B&_);exists hp,parts,records,zones;auto.
Qed.
Lemma YOy {F}(s t:state 64 F)dir ceiling parts records zones index hp top:YrD s dir ceiling parts records zones index ->mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len,YeK s hp dir parts records zones b len \/YV index b len ->forall a,YC b len a ->memory t a=memory s a) ->YrD t dir ceiling parts records zones index.
Proof.
intros(h&Dir&Reads&Name&Ready)M H Pt Grow Dom Byte Ac Id Keep.
pose proof(proj1 Dir)as A;unfold Yn in A,H;rewrite H in A;injection A as<-.
assert(New:YaD t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len(or_intror Seg)a Inside). }
exists top;split.
- refine(Yp8 s t hp top dir parts parts records zones Dir M Dom Byte Pt Grow(or_introl eq_refl)Ac _).
intros b len P;exact(Keep b len(or_introl P)).
- split;[|rewrite Id;auto].
refine(YeDS s t hp top dir parts parts records zones ceiling index Dir Reads _ Name Id Ready New).
intros b len P;exact(Keep b len(or_introl P)).
Qed.
End Qfh.
Module QlL.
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
Import QdB Qb2 Qo0 Qel Qln QQ Qat Qau Qae Qa8 Qfh Qe3 Qcc QjO Qc4 QJ QG Qac Qai Qag Qcq Qas Qab QN QT QxT QBR.
Open Scope N_scope.
Definition YdG {F}(s:state 64 F)dir area:=exists hp ps rs zs,YcW s hp dir ps rs zs/\YhZR s hp dir ps rs zs area.
Definition YiB {F}(s:state 64 F)(plan:word 64->word 64->N->Prop):=forall hp dir,Yn s hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->YdG s dir(plan hp).
Definition YRO(hp b:word 64)len:=w2n b+len<=w2n hp.
Lemma YhZu {F}(s:state 64 F)bo arr pl rows n bs cell:YbT s bo arr pl rows n bs cell ->YiB s YRO.
Proof.
intros(_&_&_&h&tab&ps&rs&zs&buf&lo&D&_)hp dir H Name.
destruct D as(P&N&Rest);unfold Yn in H,P;rewrite H in P;injection P as<-.
rewrite Name in N;injection N as<-.
exists hp,ps,rs,zs;split;[exact(conj H(conj Name Rest))|].
destruct(YeDR s hp dir ps rs zs(w2n hp)(conj H(conj Name Rest))(N.le_refl _))as(B&I).
refine(conj B(conj I _)).
destruct Rest as(_&_&_& [Lists _ _ _ _ Limit]).
intros ad A k;exact(YE8 s(zs ad k) (YRO hp)ad _ _(fun p n Z=>Limit ad k p n A Z) (Lists ad A k)).
Qed.
Local Opaque evaluate Yi guestAst.
Lemma history_scan_region {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor area:withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->YdG s dir area ->Ypc s bs pl rows n bo arr tx log buf cell dir floor area.
Proof.
intros(hp&parts&records&zones&Dir& (old&fresh&B&T&Group&Sep) &Ix&Floor&Bound&Regions) (top&more&others&zs&Alt&Pieces&Idx&Lists).
assert(E:top=hp)by(pose proof(proj1 Alt)as A;unfold Yn in A;rewrite(proj1 Dir)in A;now injection A).
subst top.
pose proof(YhZr parts records others zones)as Shrink.
exists hp,parts,(fun v=>records v/\others v),zones.
split;[exact(YhZq s hp dir parts records zones more others zs Dir Alt)|].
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
apply(YwP s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]].
++now left.
++right;left;auto.
++right;right;exists ad,k;auto.
Qed.
Theorem YhZv {F}(start s t:state 64 F)lower bs pl rows n bo arr tx log buf cell dir floor plan:YiB s plan ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YbT s bo arr pl rows n bs cell ->Ya3 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor ->Ypc t bs pl rows n bo arr tx log buf cell dir floor(plan tx).
Proof.
intros SeedArea M B At U P Time Run(_&_&Ix&hp&tab&parts&records&zones&buf0&lo&Dir&_) (top&old&fresh&Pt&_&_&_&Room&_&T&_)Scan.
destruct(Ytx start s t lower M B At U P Time Run)as(base&H&Ts&_&Dom&Byte&Keep).
rewrite T in Ts;injection Ts as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Keys:forall key,List.In key Yhh ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key In;pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C&K).
exact(Yap _ _ C(Qc4.fresh_tx_call,s)(proj1 Ms)K _ _ Run). }
pose proof(Keys(strlit "bal_accounts")ltac:(unfold Yhh;cbn;tauto))as Ac.
pose proof(Keys(Yag false)ltac:(unfold Yhh;cbn;tauto))as Id.
apply(history_scan_region t bs pl rows n bo arr tx log buf cell dir floor _ Scan).
destruct Scan as(_&_&_&_& (_&Name&_) &_).
rewrite Ac,(proj1(proj2 Dir))in Name;injection Name as<-.
destruct Ix as(h&_&_&_&r&Ptr&_&_&_&_&_&_&_&_&_&Index&_&_&Ready&_).
pose proof(proj1 Dir)as A;unfold Yn in A,Ptr;rewrite H in A,Ptr;injection A as<-;injection Ptr as<-.
destruct(SeedArea tx tab H(proj1(proj2 Dir)))as(h0&ps&rs&zs&Alt&Within).
pose proof(proj1 Alt)as A0;unfold Yn in A0;rewrite H in A0;injection A0 as<-.
assert(Seed:YrD s tab(w2n tx)ps rs zs r).
{ exists tx;exact(conj Alt(conj(YeDR _ _ _ _ _ _ _ Alt(N.le_refl _))(conj Index Ready))). }
assert(Frame:forall b len,YeK s tx tab ps rs zs b len \/YV r b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len[Piece|Seg]a Cell;unfold YC in Cell.
- destruct(Yn1 _ _ _ _ _ _ Alt b len Piece)as(L&_&End);apply Keep;lia.
- destruct Ready as(L&_&Wide&Content).
destruct(YhM _ _ _ _ _ _ Content L Wide b len Seg)as(Lb&_&End);apply Keep;lia. }
destruct(YOy s t tab _ ps rs zs r tx top Seed Ms H Pt ltac:(lia)Dom Byte Ac Id Frame)as(final&Done&_&_&New).
exists final,ps,rs,zs;split;[exact Done|].
exact(YhZS s t tx final tab ps ps rs zs _ r Alt Within(fun b len J=>Frame b len(or_introl J))Index Id Ready New).
Qed.
End QlL.
Module Qc91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QdB Qel Qln Qat QQ Qae.
Open Scope N_scope.
  Import Qc8t Q98 Qab.
Definition YhZw {F}(origin s:state 64 F)tab limit:=YhZa s tab limit/\Y5n origin s tab.
Lemma YhZx {F}(s t:state 64 F)hp tab parts records zones:Yj t=Yj s ->YcW t hp tab parts records zones ->YhZw s t tab(w2n hp).
Proof.
intros Same Dir;exact(conj(YhZb _ _ _ _ _ _ Dir)(YhZV s t tab Same)).
Qed.
Lemma YhZy {F}(origin s t:state 64 F)hp top tab limit:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YC p n x ->memory t x=memory s x) ->YhZw origin s tab limit ->YhZw origin t tab limit.
Proof.
intros M H Stop Grow Dom Byte Key Keep(Old&Carry).
split;[exact(YhZc s t hp top tab limit M H Stop Grow Dom Byte Key Keep Old)|].
destruct Old as(h&a&r&z&D&Low).
assert(h=hp)by(destruct D as(P&_);unfold Yn in H,P;rewrite H in P;now injection P);subst h.
assert(Read:forall p n,YeK s hp tab a r z p n ->forall x,YC p n x ->memory t x=memory s x).
{ intros p n P x X;destruct(Yn1 s hp tab a r z D p n P)as(L&N&_).
exact(Keep p n x L N(Low p n P)X). }
intros area R;exact(YhZW s t hp top tab a r z D M Dom Byte Stop Grow Key Read area(Carry area R)).
Qed.
End Qc91.
Module Qc92.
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
Import QcA Qcy Qau Qbh Qa0 Qat Qfw Qae QaK QaC QaT Qa8 QT QJ QaP Qb2 Qbi QaQ Qit QdB QbC Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qit Qab QJ QaK Qat Qae.
Open Scope N_scope.
Import Qbh QbC Qa0 Qa8 QaQ Qln Qqv Qbi QfQ Q8b.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import Qw1 Qc8y QoL QcA Qcy.
Lemma YhZz {F}(s:state 64 F)tx msg(owns:word 64->N->Prop)limit hp fs ws ix: (forall b len,owns b len ->w2n b+len<=limit) ->List.Forall2(YaV s tx)tx_rows fs ->List.Forall2(YaV s msg)message_access_rows ws -> (forall r,List.In r(fs++ws) ->Ybi s hp r) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->Ybi s hp ix -> (forall r,List.In r(ix::fs++ws) ->forall b len,YV r b len ->w2n b+len<=limit) ->YhZj s tx msg owns limit.
Proof.
intros O T W R Name Ready Low;split;[exact O|split].
- intros top f w T' W' R'.
assert(f=fs).
{ apply(YhY s top hp tx _ _ _ T' T);intros q I; [apply R'|apply R];apply in_or_app;now left. }
assert(w=ws).
{ apply(YhY s top hp msg _ _ _ W' W);intros q I; [apply R'|apply R];apply in_or_app;now right. }
subst f w;intros r I;exact(Low r(or_intror I)).
- intros top q N Q;rewrite Name in N;injection N as Eq.
pose proof(Ya9 s hp top ix q Ready(YaQ s top q Q)Eq)as E.
subst q;exact(Low ix(or_introl eq_refl)).
Qed.
Lemma Yha0 {F}(s:state 64 F)bs tx msg fence first owns hp ix:Y7 s bs tx msg fence first owns ->Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->YhZj s tx msg owns(w2n hp).
Proof.
intros(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&_&T&W&G&_&Bounds)Ptr Name Ready.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(R:forall r,List.In r(fs++ws) ->Ybi s hp r).
{ intros r I;refine(proj1(proj1 G r _));rewrite<-List.app_assoc;apply in_or_app;right;exact I. }
pose proof(YaQ s hp ix Ready)as Ix.
apply(YhZz s tx msg owns _ hp fs ws ix(fun b len O=>proj2(proj2(Bounds b len O)))T W R Name Ix).
intros r I b len Seg.
assert(Y:Ybi s hp r)by(destruct I as[<-|I];[exact Ix|exact(R r I)]).
destruct Y as(Base&_&Wide&Live);exact(proj2(proj2(YcI s hp _ _ _ _ Live Base Wide b len Seg))).
Qed.
Lemma Yha1 {F}(s t:state 64 F)bs tx msg fence first owns limit hp ix:Y7 s bs tx msg fence first owns ->Yn s hp ->owns tx 72 ->owns fence(w2n first-w2n fence) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->YhZj s tx msg owns limit ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YC p n x ->memory t x=memory s x) ->YhZj t tx msg owns limit.
Proof.
intros(h&os&fs&ws&H&_&_&_&TF&FM&MF&End&_&_&_&T&W&G&_&Bounds)Ptr TX FN Name Ready(O&S&Idx)Dom Byte Key Keep.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(R:forall r,List.In r(fs++ws) ->Ybi s hp r).
{ intros r I;refine(proj1(proj1 G r _));rewrite<-List.app_assoc;apply in_or_app;right;exact I. }
assert(Low:forall r,List.In r(ix::fs++ws) ->forall b len,YV r b len ->w2n b+len<=limit).
{ intros r[<-|I];[exact(Idx hp ix Name Ready)|exact(S hp fs ws T W R r I)]. }
assert(Post:forall r,List.In r(ix::fs++ws) ->Ybi t hp r).
{ intros r I;assert(Y:Ybi s hp r)by(destruct I as[<-|I];[exact(YaQ s hp ix Ready)|exact(R r I)]).
destruct Y as(Base&Width&Wide&Live);refine(conj Base(conj Width(conj Wide _))).
apply(Yma s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b len x Seg Cell;destruct(YcI s hp _ _ _ _ Live Base Wide b len Seg)as(B&L&_).
exact(Keep b len x B L(Low r I b len Seg)Cell). }
pose proof(w2n_lt hp);destruct(Bounds tx 72 TX)as(B&_).
refine(YhZz t tx msg owns limit hp fs ws ix O _ _(fun r I=>Post r(or_intror I)) (eq_trans Key Name)(Post ix(or_introl eq_refl))Low).
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[exact YDe| |exact T].
split;[exact Dom|intros x Cell;exact(Keep tx 72 x B ltac:(lia)(O tx 72 TX)Cell)].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(lia));[| |exact W].
+intros r[<-|[<-|[]]];cbn;lia.
+split;[exact Dom|intros x Cell].
pose proof(O _ _ FN);exact(Keep msg 176 x ltac:(lia)ltac:(lia)ltac:(lia)Cell).
Qed.
End Qc92.
Module Qc93.
Import Q0x Qc8z Qc91.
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
Import Qau Qat Qfw Qae QaC QaT Qa8 QU QQ QT QJ QaP Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT QU Qit QQ Qac Qab QJ Qat Qae.
Open Scope N_scope.
Import Qa8 Qln Qc3x QawZ QbU QfQ Qag QJa Q8b.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import Qc8x Qw1 Qb9G Qc8y Qc92 Qb9M Qb9L Qor.
Definition Yha2 {F}(origin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(s:state 64 F):=let bytes:=w2n stop-w2n packet in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes s/\ YhSD s bs tx bw ow/\(YhZj s tx msg owns limit/\YNr origin s) /\YhZw origin s dir limit/\ (forall hp,Yn s hp ->limit<=w2n hp) /\ YhN s bw(n2w 20*n2w 8)%w(fun v=>limit<=w2n v) /\ (forall a,YgA pl bo a ->memory s a=memory origin a).
Theorem Yha3 {F}(initial origin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(x s t:state 64 F)hp regions old o1 dst o2 src rv:let More:=Yha2 origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit in mapped initial ->reached QG.entry_call initial body s ->Yj s=Yj x ->Ya s(strlit "src")(Yq src) ->Ya s(strlit "dst")(Yq dst) ->List.In src(old++o1++o2) ->Yau src=Yau dst ->YaD x hp dst ->YhU x hp regions bs tx arr old(o1++dst::o2) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->limit<=w2n(Yq dst) ->More(Yj x) ->More(Yj t).
Proof.
intros More M At Frame S D Peer Width ReadyX TopX Run Age Before.
rewrite<-Frame in Before.
destruct Before as(Live0&Cells& (Side0&Orig0) &OldDir0&Floor&Values&Early).
pose proof(path_mapped _ _ _ _ M At)as MapS.
pose proof TopX as(Hx&_).
assert(Ptr0:Yn s hp)by(change(Yn(Yj s)hp);rewrite Frame;exact Hx).
pose proof(Y7Y(Yj s)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live0)as Live.
pose proof(YhZy origin(Yj s)s hp hp dir limit MapS Ptr0 Ptr0(N.le_refl _)eq_refl eq_refl eq_refl ltac:(intros;reflexivity)OldDir0)as OldDir.
pose proof Live0 as(G0&h0&_&_&_&_&_&ix0&H0&_&_&_&_&_&_&Name0&_&_&Ix0&_).
pose proof(Yha1(Yj s)s bs tx msg fence first _ limit h0 ix0 G0 H0 ltac:(left;left;right;auto)ltac:(left;right;auto)Name0 Ix0 Side0 eq_refl eq_refl eq_refl ltac:(intros;reflexivity))as Side.
change(YhN s bw(n2w 20*n2w 8)%w(fun v=>limit<=w2n v))in Values.
pose proof(Yf39 x s hp regions bs tx arr old(o1++dst::o2)(eq_sym Frame)TopX)as Top.
assert(Ready:YaD s hp dst).
{ change(YaD(Yj s)hp dst);rewrite Frame;exact ReadyX. }
destruct(YhZk initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit hp regions old o1 dst o2 src rv M At S D Peer Width Ready Top Run Age Side(proj1 OldDir)Live Cells)as((LiveT&CellsT) &Same).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Top as(Ptr&_).
pose proof(YhZi initial s s t t hp regions bs tx arr old o1 dst o2 src rv M At eq_refl eq_refl S D Peer Width Ready Top Run)as Older.
assert(Low:forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YC p n x ->memory t x=memory s x).
{ intros p n0 a L N U;exact(Older p n0 a L N(N.le_trans _ _ _ U Age)). }
destruct(Yf2Z initial s s t t hp regions bs tx arr old o1 dst o2 src rv M At eq_refl eq_refl S D Peer Width Ready Top Run)as(top&a&Grow& (P&Al&Max&_) &_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 Ms)as C.
split;[exact(Y7Y t(Yj t)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveT)|split;[exact CellsT|split]].
- destruct Live as(G&h&parts&records&zones&os&fs&ix&H&_&_&_&_&_&_&Name&_&_&Ix&_).
split.
2:{ refine(YBA origin(Yj s) (Yj t)Orig0(YBA(Yj s)s(Yj t) (YEq _ _ eq_refl)_)).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exact(YhZm s(Yj t)tx msg _ limit hp top ix Ptr P Grow Name Ix Side Dom Byte(Yap _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run)Low). }
exact(Yha1 s(Yj t)bs tx msg fence first _ limit h ix G H ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix Side Dom Byte(Yap _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run)Low).
- split;[exact(YhZy origin s(Yj t)hp top dir limit Ms Ptr P Grow Dom Byte(Yap _ _(proj1 union_preserves_directory_name)(body,s)C(proj2 union_preserves_directory_name)_ _ Run)Low OldDir)|].
split;[|split].
+intros q Q;change(Yn t q)in Q;unfold Yn in Q,P;rewrite P in Q;injection Q as<-;exact(N.le_trans _ _ _(Floor hp Ptr)Grow).
+destruct(YX0 s hp regions bs tx arr old(o1++dst::o2)bw Top(proj1 Cells))as(rb&I&Addr&Sz&Rb).
rewrite<-Addr in Values|-*.
apply(Y4e s t hp rb _ _ Rb Values Dom).
intros p len y Seg;exact(Keep p len y(or_intror(ex_intro _ rb(conj(in_or_app _ _ _(or_introl I))Seg)))).
+intros y Y;exact(eq_trans(Same y Y)(Early y Y)).
Qed.
End Qc93.
Module Qc94.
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
Import QdB Qln Qau Qae Qa8 QJ Qas Qab QT QBR.
Open Scope N_scope.
Import QlL QsH Q98 Qc93 Qor QZ.
Definition Yha4 {F}(s:state 64 F)bs dir(bound:word 64):=YdG s dir(YRO bound) /\ exists bw,Yl s bs 32=panSem.Word bw/\ YhN s bw(n2w 20*n2w 8)%w(fun v=>w2n bound<=w2n v).
  Theorem Yha5 {F}(origin s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow bound ps rs zs:YcW origin bound dir ps rs zs ->Yha2 origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n bound)s ->w2n tx+72<=w2n bound/\Yha4 s bs dir bound.
Proof.
intros D(_& (Slot&_) & ((Below&_&Index) &_) & ((top&parts&records&zones&Alt&Read) &Carry) &_&Term&_).
split;[apply Below;left;left;right;auto|].
split;[|exists bw;auto].
assert(Seed:YhZU origin dir(YRO bound)).
{ exists bound,ps,rs,zs;split;[exact D|].
destruct D as(_&_&_&_&_& [Lists _ _ _ _ Limit]).
intros ad A k;exact(YE8 origin(zs ad k) (YRO bound)ad _ _(fun p n Z=>Limit ad k p n A Z) (Lists ad A k)). }
destruct(Carry _ Seed)as(h&more&others&extra&Later&Live).
assert(h=top)by(pose proof(proj1 Alt)as P;pose proof(proj1 Later)as H;unfold Yn in H,P;rewrite H in P;now injection P).
subst h.
exists top,more,(Yt6 s top dir),extra.
split;[exact(YMM _ _ _ _ _ _ Later)|].
split;[intros c l J;exact(Read c l(YH0 _ _ _ _ _ _ _ _ _ _ Alt J))|].
split;[exact(Index top)|].
intros ad A;exact(Live ad(A _ _ _ Later)).
Qed.
End Qc94.
Module Qc95.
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
Import QZ QT QU Q0V QGI Qyr QwA QQ Q5J Qawp Qw1 QbL Qaf QJ Qab Qf9 QN Qau QG Qb9L Qb9K.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Definition Yha6 {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop):=forall u2 v2 r2 flag key src,reached QG.entry_call initial Y0G u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->eval u2 YJw=Some(ValWord(n2w 1)) ->evaluate(Y0G,u2)=(r2,v2) ->YYG r2 ->Yf2q owns bs ts arr o b key src(Yj u2) ->More(Yj u2) ->More(Yj v2).
Theorem Yha7 {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop) (lower:N):mapped initial ->Yha6 initial owns bs ts arr o b More -> (forall x bw,More(Yj x) ->b=ValWord bw ->Yl x bs 32=panSem.Word bw ->YpS x bw(fun v=>lower<=w2n v)) -> (forall x en fin h old o1 q o2 qs rv,reached QG.entry_call initial union_body en ->Yj en=Yj x ->Ya en(strlit "src")(Yq qs) ->Ya en(strlit "dst")(Yq q) ->List.In qs(old++o1++o2) ->Yau qs=Yau q ->YaD x h q ->YhU x h owns bs ts arr old(o1++q::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->lower<=w2n(Yq q) ->More(Yj x) ->More(Yj fin)) ->forall u v r flag key src,reached QG.entry_call initial YGH u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YGH,u)=(r,v) ->YYG r ->Yf2q owns bs ts arr o b key src(Yj u) ->More(Yj u) ->More(Yj v).
Proof.
intros M Miss Floor Hit u v r flag key src R Lo Lb Ls Nf E N Arm Given.
pose proof(YJ _ _(proj1 M)_ _ R)as C.
pose proof R as R0;unfold YGH in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(Yf2w u pc ls sh C Entry)as(-> &bw' &key' &Lbw&Ek&Lt&Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in*.
destruct(evaluate(Yp9,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ Y5G u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(YIh m S1)as(f&val& ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in*.
destruct(evaluate(Y5G,u1))as[r1 z]eqn:Cont;injection E as<- <-.
assert(Ru1:reached QG.entry_call initial Y5G u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:Yj g0=Yj eg)by exact(Ywu eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached QG.entry_call initial Y0G u2)by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))Y0G u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold Y5G in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))))) (Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with Y0G in Cont.
destruct(evaluate(Y0G,u2))as[r2 z2]eqn:Body;injection Cont as<- <-.
change(More(Yj z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite Y1B by congruence;rewrite Y1B by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite Y1B by discriminate;apply Yf30. }
assert(G:eval u2 YJw=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold YJw;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{   assert(Back:Yj u=Yj u2)by(change(Yj u=Yj g0);rewrite Fg;reflexivity).
rewrite Back in Given;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N| |exact Given].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(Yj u=Yj g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold Y0G in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YJw Y3H Y1u,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold Y1u in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1<? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite Yf30;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as<- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached QG.entry_call initial YbmV u3)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=Yi)by exact(YJ _ _(proj1 M)_ _ Ru3).
unfold YbmV in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:QJ.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)by(exists vs2;auto).
destruct(Yf2x u3 pc2 ls2 sh2 C3 Entry2)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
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
set(P:=fun v=>YG1 x0 h others v/\~Src v/\v<>ow)in Own.
destruct(YX0 x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Ov:YpS x0 bw P).
{ pose proof(Yf2n x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:YpS eg bw P)by(apply(Yf2y x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(YLR eg g0 _ Run)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YNR eg g0 bw key' val P C Lt Lk Oven Run)as((q&Iq&Aq&Bq&Rq) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(List.in_split q others Iq)as(o1&o2&Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite<-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite Yf30 in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite Y1B by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:Ya en2(strlit "src")(Yq qs))by(unfold Ya;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:Ya en2(strlit "dst")(Yq q))by(unfold Ya;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
assert(Start:More(Yj x0))by(now rewrite Fx).
pose proof(Yf2y x0 eg bw _ ltac:(rewrite Fx;reflexivity) (Floor x0 bw Start Eb Cb))as Age.
pose proof(YNR eg g0 bw key' val _ C Lt Lk Age Run)as Older.
exact(Hit x0 en2 fin h old o1 q o2 qs rv Ren Fx0 HS HD Peer ltac:(now rewrite Bqs,Bq)Rq T Run2 ltac:(now rewrite Aq)Start).
Qed.
End Qc95.
Module Qc96.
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
Import Qa8 Qau QT QU QN Qhl Qab QaT QJ Qaf.
Import Qeg Qawp.
Import SiteTracker.
Import Permutation.
Import Qaws.
Import lemmas.
Import Qb9H Qb9I Qb9J.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaws Qawp Qf9 QcZ Qab Qw1 Qb9K QlP.
  Theorem Yha8 {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b(P:state 64 F->Prop):code start=Yi -> (forall u v r flag key src,reached root start YGH u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YGH,u)=(r,v) ->YYG r ->Yf2q owns bs ts arr o b key src(Yj u) ->P(Yj u) ->P(Yj v) /\YJE owns bs ts arr o b(Yj v) /\Ycd owns(Yj u)(Yj v)) ->forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YYG r ->YJE owns bs ts arr o b(Yj s) ->P(Yj s) ->P(Yj t) /\YJE owns bs ts arr o b(Yj t) /\Ycd owns(Yj s)(Yj t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv More.
rewrite storage_body_iteration in R,E.
pose proof(YJ _ _ C0 _ _ R)as C.
unfold YRY in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(YeGe s pc ls sh C Entry)as(-> &aw&idx&Ho&Lt&Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(YeGd,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Same:Yj u0=Yj en)by exact(YCb(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9J.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yj u=Yj s)by(change(Yj u0=Yj s);rewrite Same;reflexivity).
assert(Ru:reached root start YeGd u)by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',Yj z'=Yj u ->YJE owns bs ts arr o b(Yj z')).
{ intros z' Fz;apply(Yf2p _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
change(P(Yj z) /\YJE owns bs ts arr o b(Yj z) /\Ycd owns(Yj s)(Yj z)).
destruct(Yf2k u z r' Tail N)as[Fz|(w&r1&z1&G&Nz&Arm1&N1&Fz)]; [refine(conj _(conj(Back z Fz)_));rewrite Fz,Fu;[exact More|unfold Ycd;intros;reflexivity]|].
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf2t x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf2s x0 h owns bs ts arr old others ow Tx Co)as(q&_&Aq&Rq).
destruct(Yf2r x0 h q Rq)as(keys&stride&K&S);rewrite Aq in K,S.
assert(Ien:Y8c en ow Src)by exact(Yf2b x0 en ow Src Dm Mm Iv).
destruct(Yf2m en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)as[->|(key&src& -> &Psrc&Krow)].
- exfalso;apply Nz;cbn[YeGc eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as<-;reflexivity.
- assert(Rg:reached root start YGH u).
{ assert(Hb:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _)) (branch_run _ YGH panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(P(Yj z) /\YJE owns bs ts arr o b(Yj z) /\Ycd owns(Yj s)(Yj z));rewrite Fz,<-Fu.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |exact Qb9J.one_nonzero|exact Arm1|exact N1| |rewrite Fu;exact More].
+cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Yf2t en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf2u en x0 _ _ Dx Mx Krow)].
Qed.
End Qc96.
Module Qc97.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QJ Qaf QQ QY QbY Qab Qiz Qay Qhj QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC Qbl Qay QaT Qau Qhj QJ Qf9 Qeg.
Import alignment.
Import Q0X.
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
Import QN QT QQ QaP Qh5 Qeg QJ Qaf QmM QG Qhl Qgv QY Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj.
Import Qqz QwA QZG QZg QaN3 Qnx Qj7 QpS Qa0 Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw1 Qb9G Qb9I Qb9K Qawp Q0V QwA Qf9 QbL QGI.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Import Qb9L Qb9M.
Import Qb9N.
Import Qb9O Qc5l Qc96.
Theorem Yha9 {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret(P:state 64 F->Prop):mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x YtJ y ->YhU y h owns bs ts arr old others ->YTv y h old others Src bs ts bw ow ->P(Yj y) ->let o:=ValWord ow in let b:=ValWord bw in(forall u v r flag key src,reached QG.entry_call initial YGH u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YGH,u)=(r,v) ->YYG r ->Yf2q owns bs ts arr o b key src(Yj u) ->P(Yj u) ->P(Yj v)) ->evaluate(YtJ,y)=(Some(panSem.Return ret),z) ->P(Yj z).
Proof.
intros M At Ry Ty(Cb&Co&SrcP&Own&Iv&Lnk)Init o0 b0 Arm Run.
pose proof(YJ _ _(proj1 M)_ _ At)as Cx.
destruct storage_declarations as(_&Eo&Eb).
destruct(Yf2i _ x y z(fun o b st=>P st/\YJE owns bs ts arr o b st)ret Cx Ry)as(o&b&Final&_);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite<-Eo;exact Ro))as(ow2& ->).
destruct(load_word y _ b ltac:(rewrite<-Eb;exact Rb))as(bw2& ->).
pose proof Ty as(_&_&_&Gb&Gt&_).
pose proof(Yf2j y _ bs bw2 Gb ltac:(rewrite<-Eb;exact Rb))as Cb2.
pose proof(Yf2j y _ ts ow2 Gt ltac:(rewrite<-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as<-;rewrite Co in Co2;injection Co2 as<-.
split.
+split;[exact Init|]. exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+intros s t r Rs Lo Lb E N(Prior&Inv).
destruct(Yha8 _ x owns bs ts arr(ValWord ow) (ValWord bw)P Cx(fun u v r' flag key src Ru L1 L2 L3 Nf Eval Nr Rg Old=>let Site:=reached_trans _ _ _ _ _ _ At Ru in conj(Arm u v r' flag key src Site L1 L2 L3 Nf Eval Nr Rg Old) (Yf33 initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src Site L1 L2 L3 Nf Eval Nr Rg))s t r Rs Lo Lb E N Inv Prior)as(End&Next&_).
exact(conj End Next).
- exact Final.
Qed.
End Qc97.
Module Qc98.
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
Import QZ QT QU Qyr QIz Qawk Qsj QQ Qc95 Qawm Q5J Qawn Qw1 Qac Qaf QJ Qab Qbi QaK QN Qat Qau QG Qb9L Qb9J Qb9K Qb9M QaT Qae Qor.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Import Permutation.
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Theorem YhaA {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop) (lower:N):mapped initial -> (forall u w en fin h bw ow key rv,mapped u ->More(Yj u) ->b=ValWord bw ->o=ValWord ow ->Yn u h ->Yl u bs 32=panSem.Word bw ->Yl u ts 32=panSem.Word ow ->evaluate(YQj,u)=(None,w) ->Yj en=Yj w ->YiE w ow key ->Ya en(strlit "t")bw ->Ya en(strlit "key")key ->Ya en(strlit "value")h ->evaluate(set_body,en)=(Some(panSem.Return rv),fin) -> (forall Pred:word 64->Prop,YhN u bw(n2w 20*n2w 8)%w Pred ->Pred h ->YhN fin bw(n2w 20*n2w 8)%w Pred) ->lower<=w2n h/\More(Yj fin)) -> (forall x en fin h old o1 q o2 qs rv,reached QG.entry_call initial union_body en ->Yj en=Yj x ->Ya en(strlit "src")(Yq qs) ->Ya en(strlit "dst")(Yq q) ->List.In qs(old++o1++o2) ->Yau qs=Yau q ->YaD x h q ->YhU x h owns bs ts arr old(o1++q::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->lower<=w2n(Yq q) ->More(Yj x) ->More(Yj fin)) ->Yha6 initial owns bs ts arr o b More.
Proof.
intros M Publish Hit u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm Given.
pose proof(YJ _ _(proj1 M)_ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(Qb9J.one_nonzero X)|reflexivity]).
unfold Y0G in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YJw Y3H Y1u,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YQj,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(Yf3A u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(Yf3A w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached QG.entry_call initial(If YJw Y3H Y1u)u2)by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached QG.entry_call initial Y3H u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ Y3H Y1u u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached QG.entry_call initial YQj u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached QG.entry_call initial YeGQ w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached QG.entry_call initial YbmV w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yj x0=Yj u2)by(rewrite Fx;reflexivity).
destruct(Yf2t x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf39 x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
  assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YC c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(YcI x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YC in Cw;lia. }
destruct(YX0 x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yq qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybi x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YC c n a ->memory w1 a=memory x0 a)by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
  pose proof(YI _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YeGQ in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)by(exists vs;auto).
destruct(Yf38 w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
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
set(P:=fun v=>YG1 x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YG1 w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:YhN w1(Yq rb)(n2w 20*n2w 8)%w Q).
{ apply(YVQ w1 _ _ P Q);[|apply(Y4e x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysp x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YiE w1(Yq qt)key)by(apply(YeGN x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YDw w1 rb)by exact(YYB x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf37 w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
  set(w2:=set_locals(locals w1)fs)in*.
assert(Cw2:code w2=Yi)by exact(YJ _ _(proj1 M)_ _ Runion).
unfold YbmV in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:QJ.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)by(exists vs2;auto).
destruct(Yf2x w2 pc2 ls2 sh2 Cw2 Eu)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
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
set(old':=pre++YdP rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:YaD fs stop dst).
{ apply(Ysp w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
assert(Values:forall Pred:word 64->Prop,YhN u2 bw(n2w 20*n2w 8)%w Pred ->Pred h ->YhN fs bw(n2w 20*n2w 8)%w Pred).
{ intros Pred V0 Vh.
assert(Old:YhN x0 bw(n2w 20*n2w 8)%w Pred).
{ change(YhN(Yj x0)bw(n2w 20*n2w 8)%w Pred);rewrite Fx2;exact V0. }
assert(Before:YhN w1(Yq rb)(n2w 20*n2w 8)%w Pred).
{ apply(Y4e x0 w1 h rb _ Pred Rrb);[rewrite Arb;exact Old|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]. }
destruct(Yf37 w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Pred Mw1 eq_refl T1 Lnk1 Before Vh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(_&_&_&_&_&After&_).
rewrite Arb in After;exact After. }
rewrite Aqt in Key1.
destruct(Publish u2 w1 es fs h bw ow key rv M2 Given Eb Eo ltac:(change(Yn(Yj u2)h);rewrite<-Fx2;exact H0)ltac:(change(Yl(Yj u2)bs 32=panSem.Word bw);rewrite<-Fx2;exact Cb)ltac:(change(Yl(Yj u2)ts 32=panSem.Word ow);rewrite<-Fx2;exact Co)Ba eq_refl Key1 Lt Lk Lv Rs Values)as(Age&Next).
exact(Hit fs eu fu stop old' []dst others qs rv2 Ren eq_refl ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru ltac:(now rewrite Adst)Next).
Qed.
End Qc98.
Module Qc99.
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
Import QZ QT QU QpS QIz QwA QQ Qc95 Qawm Qc97 Qc98 Qw1 QJ Qab QN Qau QG Qb9O Qae Qor.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Theorem YhaB {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret(More:state 64 F->Prop) (lower:N):mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x YtJ y ->YhU y h owns bs ts arr old others ->YTv y h old others Src bs ts bw ow ->More(Yj y) ->let o:=ValWord ow in let b:=ValWord bw in(forall x bw,More(Yj x) ->b=ValWord bw ->Yl x bs 32=panSem.Word bw ->YpS x bw(fun v=>lower<=w2n v)) -> (forall u w en fin h bw ow key rv,mapped u ->More(Yj u) ->b=ValWord bw ->o=ValWord ow ->Yn u h ->Yl u bs 32=panSem.Word bw ->Yl u ts 32=panSem.Word ow ->evaluate(YQj,u)=(None,w) ->Yj en=Yj w ->YiE w ow key ->Ya en(strlit "t")bw ->Ya en(strlit "key")key ->Ya en(strlit "value")h ->evaluate(set_body,en)=(Some(panSem.Return rv),fin) -> (forall Pred:word 64->Prop,YhN u bw(n2w 20*n2w 8)%w Pred ->Pred h ->YhN fin bw(n2w 20*n2w 8)%w Pred) ->lower<=w2n h/\More(Yj fin)) -> (forall x en fin h old o1 q o2 qs rv,reached QG.entry_call initial union_body en ->Yj en=Yj x ->Ya en(strlit "src")(Yq qs) ->Ya en(strlit "dst")(Yq q) ->List.In qs(old++o1++o2) ->Yau qs=Yau q ->YaD x h q ->YhU x h owns bs ts arr old(o1++q::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->lower<=w2n(Yq q) ->More(Yj x) ->More(Yj fin)) ->evaluate(YtJ,y)=(Some(panSem.Return ret),z) ->More(Yj z).
Proof.
intros M At Ry Top Seed Init o b Floor Publish Hit Run.
exact(Yha9 initial x y z h owns bs ts arr old others Src bw ow ret More M At Ry Top Seed Init(Yha7 initial owns bs ts arr o b More lower M(YhaA initial owns bs ts arr o b More lower M Publish Hit)Floor Hit)Run).
Qed.
End Qc99.
Module Q9y.
Import Q0x Qc91 Q98.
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
Import Qau QlT Qfw Qae QaC QaT Qa8 QU QQ QT QJ QZ QaP Qit QdB Qbl Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QU Qit QQ Qab QJ Qae.
Open Scope N_scope.
Import Qbl Qa8 Qln QawZ QbU QfQ Q8b.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import Qw1 Qc8y Qc92 Qb9M Qb9L Qor.
Import Qc93 Qc99 Qb9O Qc5i Qb9K Q8o QwA QIz Qawm QpS Qdj.
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Lemma YhaC {F}(origin s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:Yha2 origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit s ->YpS s bw(fun v=>limit<=w2n v).
Proof.
intros((_&h&parts&records&zones&os&fs&ix&H&_&B&_&_&Strong&_) & (Slot&_) &_&_&_&Values&_).
destruct(YeFo s bs _ _(Build_record_table 32 20 24 32)B ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto))as(rb&I& (_&Addr) &Width&_).
change(Yl s bs 32=panSem.Word(Yq rb))in Addr;rewrite Slot in Addr;injection Addr as ->.
change(Yau rb=20)in Width.
apply(Yf2n s h rb);[exact(Strong rb(in_or_app _ _ _(or_introl I))(or_introl I))|].
rewrite Width;exact Values.
Qed.
  Import Qc94 QlT.
Definition YhaD {F}(s:state 64 F)bs(arr:word 64):= (exists bw,Yl s bs 32=panSem.Word bw/\ YhN s bw(n2w 20*n2w 8)%w(fun v=>w2n arr+128<=w2n v)) /\ exists bound dir,Yha4 s bs dir bound/\ forall hp,Yn s hp ->w2n bound<=w2n hp.
Theorem YhaE {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h regions old others Src bw ow ret:let bytes:=w2n stop-w2n packet in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in let More:=Yha2 y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x YtJ y ->YhU y h regions bs tx arr old others ->YTv y h old others Src bs tx bw ow ->Inv y ->Yep y bw -> (forall u w en fin new bw0 ow0 key rv,mapped u ->More(Yj u) ->bw=bw0 ->ow=ow0 ->Yn u new ->Yl u bs 32=panSem.Word bw0 ->Yl u tx 32=panSem.Word ow0 ->evaluate(YQj,u)=(None,w) ->Yj en=Yj w ->YiE w ow0 key ->Ya en(strlit "t")bw0 ->Ya en(strlit "key")key ->Ya en(strlit "value")new ->evaluate(set_body,en)=(Some(panSem.Return rv),fin) -> (forall Pred:word 64->Prop,YhN u bw0(n2w 20*n2w 8)%w Pred ->Pred new ->YhN fin bw0(n2w 20*n2w 8)%w Pred) ->w2n h<=w2n new/\More(Yj fin)) ->evaluate(YtJ,y)=(Some(panSem.Return ret),z) ->Yha4 z bs dir h/\(forall top,Yn z top ->w2n h<=w2n top) /\YhaD z bs arr/\Inv z/\Y5n y z dir/\YNr y z/\forall a,YgA pl bo a ->memory z a=memory y a.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Publish Run.
pose proof Top as(Ptr&_).
pose proof Seed as(Cb&Co&_).
assert(Init:More(Yj y)).
{ pose proof(Y7Y y(Yj y)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as Ly.
destruct(YX0 y h regions bs tx arr old others bw Top Cb)as(rb&I&Addr&Sz&Rb).
split;[exact Ly|split;[exact(conj Cb Co)|]].
destruct Ly as(G&hp&parts&records&zones&os&fs&ix&H&Dir&_&_&_&_&_&Name&_&_&Ix&_).
assert(hp=h)by(change(Yn y hp)in H;unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
split;[exact(conj(Yha0 _ _ _ _ _ _ _ h ix G H Name Ix)(YEq y(Yj y)eq_refl))|].
split;[exact(YhZx y(Yj y)_ _ _ _ _ eq_refl Dir)|split].
- intros q Q;unfold Yn in Q,H;rewrite H in Q;injection Q as<-;lia.
- split;[|intros;reflexivity].
rewrite<-Addr in Empty|-*;exact(proj1(YhUd y h rb _ _ Rb Empty)). }
assert(End:More(Yj z)).
{ refine(YhaB initial x y z h regions bs tx arr old others Src bw ow ret More(w2n h)M At Ry Top Seed Init _ _ _ Run).
- intros w v V E _;injection E as<-.
exact(YhaC y(Yj w)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ V).
- intros u w en fin new b o key rv Mu U B O;injection B as<-;injection O as<-.
exact(Publish u w en fin new bw ow key rv Mu U eq_refl eq_refl).
- intros st en fin hp os o1 dst o2 src rv.
exact(Yha3 initial y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ st en fin hp regions os o1 dst o2 src rv M). }
assert(Front:Yha4 z bs dir h).
{ pose proof Live as(_&hp&parts&records&zones&_&_&_&H&Dir&_).
assert(hp=h)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H).
subst hp;destruct(Yha5 y(Yj z)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow h parts records zones Dir End)as(_& (m&ps&rs&zs&D&Read) &Target).
split;[exists m,ps,rs,zs;exact(conj(YuU(Yj z)z m dir ps rs zs eq_refl D)Read)|exact Target]. }
destruct End as(Final& (Tab&_) & (_&Trace) & (_&Carry) &Limit&Term&Keep).
split;[exact Front|split;[exact Limit|split]].
{ split;[|exists h,dir;exact(conj Front Limit)].
exists bw;split;[exact Tab|].
pose proof Top as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
destruct Term as(nodes&next&N1&N2&Terms).
exists nodes,next;split;[exact N1|split;[exact N2|]].
intros i v It Leaf Link;exact(N.le_trans _ _ _ Bound(Terms i v It Leaf Link)). }
exact(conj(Y7Y(Yj z)z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)(conj(fun area R=>YhZV(Yj z)z dir eq_refl area(Carry area R)) (conj(YBA y(Yj z)z Trace(YEq _ _ eq_refl))Keep))).
Qed.
End Q9y.
Module Qc9A.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat Qau QZ QJ QQ QbY Qab Qiz Qay Qhj QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC Qat Qbl Qay Qaa QaT Qau Qhj QJ Qeg.
Import alignment.
Import Q0X.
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
Import QN QT QQ QaP Qaa Qh5 Qeg QJ QmM QG Qhl Qgv Qdj Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj QZ.
Import QaZ Qqz Qat QwA QZG QZg QaN3 Qnx Qj7 QRi QpS Qa0 Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw1 Qb9G Qb9K Q0V QwA QbL QGI.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Import Qb9L Qb9M.
Import Qb9N.
Import Qb9O Qdj.
Theorem YhaF {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec Src bw ow:mapped initial ->reached QG.entry_call initial(Yyn off)s ->List.In bspec(block_rows++[YaJ]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->YhU s hp owns bs ts arr old others ->YTv s hp old others Src bs ts bw ow ->Yep s bw ->evaluate(Yyn off,s)=(None,t) ->exists h old',w2n hp<=w2n h/\YhU t h owns bs ts arr old' others/\YTv t h old' others Src bs ts bw ow/\Yep t bw.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb&Co&SrcP&Own&Iv&Lnk)Empty Run.
destruct(Yf3C initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)as(h&pre&dst&post&a&Eold&Sdst&G&T2&Keep&Dom&Byte).
pose proof T as(H&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
assert(NDold:List.NoDup(map Yq old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(Yf3E s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32&_& (S32&_)).
assert(A32:Yq r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:Yq dst<>bw).
{ apply(Yf3F s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto)); [rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(YX0 s hp owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,YV q c n ->YC c n x ->memory t x=memory s x)by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &_&_)).
assert(Aqt:Yq qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++YdP dst a::post);split;[exact G|split;[exact T2|split]].
2:{ unfold Yep,Yl in*.
rewrite(KeepOf rb Irbr(Yq rb)88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Rrb as(Base&_&Wide&Live).
pose proof(YhM _ _ _ _ _ _ Live Base Wide(Yq rb)88(or_introl(conj eq_refl eq_refl)))as(_&_&End).
unfold YC;rewrite Arb in*;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite(Yf31 s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(Yf31 s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(YVQ t _ _(fun v=>YG1 s hp others v/\~Src v/\v<>ow)).
- intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(Ysp s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite<-Arb;apply(Y4e s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_&_&_&_&_&_&_&_&Grp2&_).
rewrite<-Aqt;apply(Yf2l s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(YYB s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite<-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(YYB s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.
End Qc9A.
Module Qc9B.
Import Q0x Qbph Qc91 Q98 Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qhk Qau Qa8 Qat Qae Qa0 Qdi QbC QaT Qbl QZ QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Import QjQ QdB QcA QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaQ QaK QIo Q8o Qcy QcA QIz Q8H Qd6.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QYG Qc8y Qc92 Qc8t QacE Qc8p Qc8o Qel Qln QkK.
Theorem YhaG {F}(origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret limit(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->YzJ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaJ]) ->Yl s bs(record_offset br)=Word dst ->Yemg s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (YhZj s tx msg owns limit/\YNr origin s) ->YhZw origin s dir limit ->YzJ t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) -> (YhZj t tx msg owns limit/\YNr origin t) /\YhZw origin t dir limit/\ forall h h',Yn s h ->Yn t h' ->w2n h<=w2n h'.
Proof.
intros BsO TxO FenceO M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&Dir&CatalogB&_&_&Strong&Sep&Name&_&_&IR&IA&_)Bin D Operand ArgD Key Val Run((OldBound&Sides&Idx) &PrevIx) ((h0&b0&t0&z0&Dir0&Low0) &Carry) (_&_&_&_&_&_&_&_& (_&Acc&_) &_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybq s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(YeFo s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya9 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybi s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(Yemh s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(YeGT s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Arg:Ya s(strlit "t")(Yq target))by congruence.
assert(SR:forall r,List.In r(fresh++warm) ->Ybi s hp r).
{ intros r J;refine(proj1(proj1 Gr r _));apply in_or_app;right;right;unfold tail;apply in_or_app;now right. }
split.
- assert(IX:YaD t top index).
{ destruct IR as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros c k x Seg Cell.
destruct(YhM _ _ _ _ _ _ Live L Wide c k Seg)as(CL&CK&CE).
refine(Yd7A s t hp target key value ret c k Rq M Ptr Max Arg Key Val CL CK CE _ Run x Cell).
intros d l J;destruct(IA d l c k(or_intror(or_intror(ex_intro _ target(conj(in_or_app _ _ _(or_introl I))J))))Seg);[now right|now left]. }
split.
2:{ refine(YBA origin s t PrevIx(Yh2J s t hp top index Ptr IR Name P IX _)).
rewrite(YDk s t ret M Run)by(cbn;tauto);exact Name. }
refine(YhZz t tx msg owns limit top fresh warm index OldBound _ _ _ _(YaQ t top index IX)_).
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row J;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;reflexivity|| (vm_compute;discriminate).
+apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold YC;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
+intros r J;refine(proj1(proj1 Group r _));apply in_or_app;right;right;unfold tail;apply in_or_app;now right.
+rewrite(YDk s t ret M Run)by(cbn;tauto);exact Name.
+intros r[<-|J];[exact(Idx hp index Name IR)|exact(Sides hp fresh warm Tx Warm SR r J)].
- split.
2:{ intros u v U V;unfold Yn in U,V,P;rewrite Ptr in U;rewrite P in V;injection U as<-;injection V as<-;exact(proj1 Span). }
assert(h0=hp)by(destruct Dir0 as(A0&_);unfold Yn in A0;rewrite Ptr in A0;now injection A0);subst h0.
pose proof(YhZL s hp dir parts b0 records t0 zones z0 Dir Dir0)as Both.
set(ps:=joined_parts parts b0)in*;set(rs:=YhZG records t0)in*;set(zs:=YhZC zones z0)in*.
assert(Read:forall c k,YeK s hp dir ps rs zs c k ->forall x,YC c k x ->memory t x=memory s x).
{ intros c k J x Cell;destruct(Yn1 s hp dir ps rs zs Both c k J)as(CL&CK&CE).
refine(Yd7A s t hp target key value ret c k Rq M Ptr Max Arg Key Val CL CK CE _ Run x Cell).
intros d l Seg.
destruct(YhZI parts b0 records t0 zones z0 d l(or_introl(Sep target(in_or_app _ _ _(or_introl I))d l Seg)))as(Cover&Rows&Lists).
destruct Both as(_&_&_&_&_&Cat).
exact(YCT s hp dir ps rs zs d l Cat Cover Rows Lists c k J). }
split.
2:{ intros area StartArea;exact(YhZW s t hp top dir ps rs zs Both M Dom Byte P(proj1 Span) (eq_trans Acc(eq_sym(proj1(proj2 Dir))))Read area(Carry area StartArea)). }
exists top,ps,rs,zs;split.
+exact(Yp8 s t hp top dir ps ps rs zs Both M Dom Byte P(proj1 Span) (or_introl eq_refl)(eq_trans Acc(eq_sym(proj1(proj2 Dir))))Read).
+intros c k J;apply Low0;apply(YhZZ s hp dir parts b0 records t0 zones z0 c k Dir0).
exact(YwP s t hp top dir ps ps rs zs Both Read c k J).
Qed.
End Qc9B.
Module Qc9C.
Import Q0x Qc8z Qc91 Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat Qae Qa0 Qdi QaT Qbl QQ QJ Qab QT QN Qag QpS.
Open Scope N_scope.
Import Q8b QjQ QdB Qb2 QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaC QbU Qawd Qawf QawZ QVW QVa QfQ Qbi QaEf Qce QawY Qag Qab Qawi Qc8y Qc92 Qc93 Qc3x Qbk Qawm Qawl.
Theorem YhaH {F}(origin u w en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:let bytes:=w2n stop-w2n packet in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped u ->w2n msg+176<=w2n packet ->Yha2 origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(Yj u) ->evaluate(YQj,u)=(None,w) ->Yj en=Yj w ->mapped en/\Inv en/\YhSD en bs tx bw ow/\(YhZj en tx msg owns limit/\YNr origin en) /\YhZw origin en dir limit/\ (forall top,Yn en top ->limit<=w2n top) /\ (forall a,YgA pl bo a ->memory en a=memory origin a).
Proof.
intros bytes owns Inv Mu Gap(Live&Cells& (Side&Orig) &Old&Floor&_&Early)Alloc Fr.
destruct(Ydi u w(Some(strlit "binner"))_ _ Alloc)as(body&ls&rt&rv&t& (vs&Args&Lookup&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 Mu)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeGO _ _ _ _ _ _ D Lookup)as(-> &K&C).
set(s:=set_locals ls(dec_clock u))in*.
assert(M:mapped s)by exact Mu.
assert(I:Inv s)by exact(Y7Y(Yj u)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live).
destruct(YeGI s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M Gap I K C Run)as(Final&Same).
pose proof(YhSF s t bs tx msg fence first owns bw ow rv M(proj1 I)Cells Run)as Rec.
pose proof(proj1 I)as Groups.
pose proof Groups as(hp&old&fresh&warm&H&A&Hi&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeFr s bs tx msg fence first owns Groups)as(h&r&d&ac&sc&H' &_&_&_& (Base&Width&Wide&Rep) &_).
unfold Yn in H,H';rewrite H in H';injection H' as<-.
destruct(YcI s hp _ _ _ _ Rep Base Wide(Yq r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
destruct(Y4J s t hp 32 32 4 rv M H ltac:(lia)Hi A ltac:(vm_compute;reflexivity)K C Run)as(_&top&End&Al&Size&New).
pose proof(Ybnd s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key InK;pose proof((proj1(forallb_forall _ _))YeGH key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(Yap key _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(E:Yj en=Yj t)by(now rewrite Fr).
assert(Grow:w2n hp<=w2n top)by lia.
assert(Stop:Yn en top)by(change(Yn(Yj en)top);rewrite E;exact End).
assert(De:memaddrs en=memaddrs u)by exact(eq_trans(f_equal(@memaddrs 64 F)E)Dom).
assert(Be:be en=be u)by exact(eq_trans(f_equal(@be 64 F)E)Byte).
assert(Keys:globals en=globals t)by exact(f_equal(@globals 64 F)E).
assert(Low:forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YC p n x ->memory en x=memory u x).
{ intros p l x _ _ L Wd;rewrite(f_equal(fun st=>memory st x)E:memory en x=memory t x).
apply Keep;unfold YC in Wd;pose proof(Floor hp H);lia. }
split;[change(mapped(Yj en));rewrite E;exact(YI _ _ _ _ Run M)|].
split;[exact(Y7Y t en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Final)|].
split;[change(YhSD(Yj en)bs tx bw ow);rewrite E;exact Rec|].
split.
- destruct Live as(G&h0&_&_&_&_&_&ix&P&_&_&_&_&_&_&Name&_&_&Ix&_).
split.
2:{ refine(YBA origin(Yj u)en Orig _).
assert(h0=hp)by(change(Yn s h0)in P;unfold Yn in P,H;rewrite H in P;now injection P);subst h0.
exact(YhZm(Yj u)en tx msg owns limit hp top ix H Stop Grow Name Ix Side De Be ltac:(rewrite Keys;exact(Names(Yag false)ltac:(cbn;tauto)))Low). }
exact(Yha1(Yj u)en bs tx msg fence first owns limit h0 ix G P ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix Side De Be ltac:(rewrite Keys;exact(Names(Yag false)ltac:(cbn;tauto)))Low).
- split;[exact(YhZy origin(Yj u)en hp top dir limit Mu H Stop Grow De Be ltac:(rewrite Keys;exact(Names(strlit "bal_accounts")ltac:(cbn;tauto)))Low Old)|split].
+intros q Q;unfold Yn in Stop,Q;rewrite Stop in Q;injection Q as<-;exact(N.le_trans _ _ _(Floor hp H)Grow).
+intros x X;exact(eq_trans(f_equal(fun st=>memory st x)E)(eq_trans(Same x X)(Early x X))).
Qed.
End Qc9C.
Module Qc9D.
Import Q0x Qc94 Qc91 Q98.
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
Import Qau Qa0 Qfw Qae QaC QaT Qa8 QQ QT QJ QaP Qit QdB Qbl Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qit QQ Qab QJ Qae.
Open Scope N_scope.
Import Qbl Qa0 Qa8 Qln Qc3x QawZ QbU QfQ Q8b.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import Qw1 Qc8y Qc92 Qb9M.
Import Qc93 Qc99 Qb9O QIz QpS Qdj.
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import Q9y Qc9B Qc9C Qc3w.
Theorem YhaI {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h regions old others Src bw ow ret:let bytes:=w2n stop-w2n packet in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in let More:=Yha2 y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x YtJ y ->YhU y h regions bs tx arr old others ->YTv y h old others Src bs tx bw ow ->Inv y ->Yep y bw ->w2n msg+176<=w2n packet ->evaluate(YtJ,y)=(Some(panSem.Return ret),z) ->Yha4 z bs dir h/\(forall top,Yn z top ->w2n h<=w2n top) /\YhaD z bs arr/\Inv z/\Y5n y z dir/\YNr y z/\forall a,YgA pl bo a ->memory z a=memory y a.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Gap Run.
refine(YhaE initial x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h regions old others Src bw ow ret M At Ry Top Seed Live Empty _ Run).
intros u w en fin new bw0 ow0 key rv Mu Start<- <- Hp B T Alloc Frame Row Tab K V StoreRun Values.
destruct(YhaH y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)Mu Gap Start Alloc Frame)as(Me&Before&Cells&Side&Old&Limit&Early).
assert(Key:YiE en ow key).
{ change(YiE(Yj en)ow key);rewrite Frame;exact Row. }
destruct(YhSC en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv Me Before(proj1 Cells)(proj2 Cells)Key Tab K V StoreRun)as(After&Same).
pose proof(YhSE en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv Me Before Cells Key Tab K V StoreRun)as Rec.
destruct(YhaG y en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Build_record_table 32 20 24 32)bw key new rv(w2n h)owns ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])Tab K V StoreRun Side Old(proj2 After))as((SideT&TraceT) &OldT&Grow).
destruct Start as(_&_&_&_&Floor&Term&_).
pose proof(Floor new Hp)as Age.
pose proof After as(G&hp&_&_&_&_&_&ix&H&_&_&_&_&_&_&Name&_&_&Ix&_).
split;[exact Age|].
split;[exact(Y7Y fin(Yj fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl After)|split;[exact Rec|split]].
- split;[|exact(YBA y fin(Yj fin)TraceT(YEq _ _ eq_refl))].
exact(Yha1 fin(Yj fin)bs tx msg fence first owns(w2n h)hp ix G H ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix SideT eq_refl eq_refl eq_refl ltac:(intros;reflexivity)).
- split;[exact(YhZy y fin(Yj fin)hp hp dir(w2n h) (YI _ _ _ _ StoreRun Me)H H(N.le_refl _)eq_refl eq_refl eq_refl ltac:(intros;reflexivity)OldT)|].
split;[|split].
+destruct(proj1 Before)as(h0&_&_&_&Ptr&_).
intros q Q;exact(N.le_trans _ _ _(Limit h0 Ptr)(Grow h0 q Ptr Q)).
+exact(Values _ Term Age).
+intros a A;exact(eq_trans(Same a A)(Early a A)).
Qed.
End Qc9D.
Module Qc9E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QFO Qbl QZ QT QU Qaa Qg2 QIz QQ Q8H Qd6 Qcy Q8o QaK QaQ Qat QIo Qau Qhk Qb9O QaT Qae QbC Qa0 Qfk QcN QcA.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QYG.
Theorem YhaJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->YzJ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaJ]) ->Yl s bs(record_offset br)=Word dst ->Yemg s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->record_offset br<>72 ->YcO s bs ->YcO t bs.
Proof.
intros BsO TxO FenceO M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin D Operand ArgD Key Val Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybq s bs _ _ br Block Bin)as(pre&target&post&Old& ((Ddom&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
assert(NDold:List.NoDup(map Yq old)).
{ rewrite List.map_app in ND;apply List.NoDup_app_remove_r in ND.
rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND). }
rewrite Eq in Gr,ND.
destruct(YeFo s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya9 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybi s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(Yemh s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(YeGT s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
intros Off(h0&item&Entry&Slot&R&Size).
unfold Yn in Entry;rewrite Ptr in Entry;injection Entry as<-.
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ _ Block In)as(xs&r&ys&E&Sq&_).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Ir:List.In r(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;auto).
assert(Id:item=r).
{ apply(Ya9 s hp hp item r(proj1 R)(proj1(proj1 Gr r Ir))).
pose proof(proj2 Sq)as Qs;pose proof(proj2 Slot)as V;cbn[YaJ record_offset]in Qs;congruence. }
subst item.
assert(Ne:Yq target<>Yq r).
{ refine(Yf3F s bs _ old Block NDold br YaJ _ _ Bin In Off _ Sq).
split;[exact Ddom|congruence]. }
assert(Peers:List.In r(pre++tail)).
{ apply in_app_or in Ir as[I0|[I0|I0]];[apply in_or_app;auto|congruence|apply in_or_app;auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:YaS t hp r).
{ apply(YeU s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;auto|exact C]. }
assert(J:List.In r(pre++YdP target arrays::tail)).
{ apply in_app_or in Peers;apply in_or_app;cbn[List.In];tauto. }
exists top,r;split;[exact P|split;[|exact(conj(conj(proj1(proj1 Group r J))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yl;rewrite(W bs 80 _ BsO);[exact(proj2 Slot)|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc9E.
Module Qc9F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbl QZ QT QU Qaa Qg2 Qb9G QQ Qw1 QJ Qab Qcy QN Qat Qau QG QaT Qae QbC Qfk QcN QcA.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import extra.
Import asm.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
  Theorem YhaK {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:mapped initial ->reached QG.entry_call initial union_body en ->Yj en=Yj s ->Yj t=Yj fin ->Ya en(strlit "src")(Yq src) ->Ya en(strlit "dst")(Yq dst) ->List.In src(old++o1++o2) ->Yau src=Yau dst ->YaD s hp dst ->YhU s hp owns bs ts arr old(o1++dst::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->YcO s bs ->YcO t bs.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD Top Run(h&item&Entry&Slot&R&Size).
destruct(Yf2Z initial s en fin t hp owns bs ts arr old o1 dst o2 src rv M Root Fen Ft Src Dst Peer Width ReadyD Top Run)as(top&a&Grow& (P&_&_&_&_&_&_&Post&_) &_&Keep).
destruct Top as(Ptr&_&_&_&_&Block&_&_&Gr&_&_&Bounds&_&_&_&O&_).
unfold Yn in Entry,Ptr;rewrite Ptr in Entry;injection Entry as<-.
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ _ Block In)as(xs&r&ys&E&Sq&_).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Id:item=r).
{ apply(Ya9 s hp hp item r(proj1 R)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl Member))))).
pose proof(proj2 Sq)as Q;pose proof(proj2 Slot)as V;cbn[YaJ record_offset]in Q;congruence. }
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(D0&_&B0&_).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yj t)=memaddrs(Yj s));rewrite Ft,<-Fen;exact D0).
assert(Byte:be t=be s)by(change(be(Yj t)=be(Yj s));rewrite Ft,<-Fen;exact B0).
assert(L:YaS t hp r).
{ apply(YeU s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;split;[apply in_or_app;auto|exact Seg]|exact C]. }
exists top,r;split;[exact P|split;[|exact(conj(conj(YaQ t top r(Post r Member))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yl;rewrite(Keep bs 80 _(or_introl O));[exact(proj2 Slot)|].
pose proof(Bounds bs 80 O);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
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
Import QaC Qas QZ Qlc QT QaEf QbU Qaa Qawi QawZ Qg2 QQ Qawl Qawm Qc93 Qc3x Qab Qce Qbk QawY Qbi QN Qat Qau Qae Qfk.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Theorem YhaL {F}(origin u w en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:let bytes:=w2n stop-w2n packet in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=@YOw F bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped u ->w2n msg+176<=w2n packet ->Yha2 origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(Yj u) ->evaluate(YQj,u)=(None,w) ->Yj en=Yj w ->YcO u bs ->YcO en bs.
Proof.
intros bytes owns Inv Mu Gap(Live&Cells&Side&Old&Floor&_&Early)Alloc Fr.
destruct(Ydi u w(Some(strlit "binner"))_ _ Alloc)as(body&ls&rt&rv&t& (vs&Args&Lookup&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 Mu)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeGO _ _ _ _ _ _ D Lookup)as(-> &K&C).
set(s:=set_locals ls(dec_clock u))in*.
assert(M:mapped s)by exact Mu.
assert(I:Inv s)by exact(Y7Y(Yj u)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live).
destruct(YeGI s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M Gap I K C Run)as(Final&Same).
pose proof(YhSF s t bs tx msg fence first owns bw ow rv M(proj1 I)Cells Run)as Rec.
pose proof(proj1 I)as Groups.
pose proof Groups as(hp&old&fresh&warm&H&A&Hi&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeFr s bs tx msg fence first owns Groups)as(h&r&d&ac&sc&H' &_&_&_& (Base&Width&Wide&Rep) &_).
unfold Yn in H,H';rewrite H in H';injection H' as<-.
destruct(YcI s hp _ _ _ _ Rep Base Wide(Yq r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
destruct(Y4J s t hp 32 32 4 rv M H ltac:(lia)Hi A ltac:(vm_compute;reflexivity)K C Run)as(_&top&End&Al&Size&New).
pose proof(Ybnd s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
intro Link.
apply(Yoa t en bs ltac:(now rewrite Fr)).
destruct(Yoa u s bs eq_refl Link)as(h0&item&P0&Slot&R&W).
unfold Yn in P0;rewrite H in P0;injection P0 as<-.
exists top,item;split;[exact End|split].
- split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yl;rewrite Keep;[exact(proj2 Slot)|].
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact W].
apply(Yrw t hp top item ltac:(lia)).
apply(YeU s t hp item R Dom Byte).
intros b len x Seg Cx.
destruct(proj1 R)as(Bi&_&Si&Ri).
pose proof(YcI s hp _ _ _ _ Ri Bi Si b len Seg).
apply Keep;unfold YC in Cx;lia.
Qed.
End Qc9G.
Module Qc9H.
Import Q0x Qc91.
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
Import QaC Qbl Qc9E Qas QT QpS Qdj QbU QawZ Qg2 QIz Qc9F QQ Qc9G Qc99 Qc9C Qc93 Q9y Qc9B Qc92 Qc3x Qw1 QJ Qab QG Qc5i Qb9L Qc3w Qb9O QaT Qae Qa0.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Theorem YhaM {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h regions old others Src bw ow ret:let bytes:=w2n stop-w2n packet in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in let More:=Yha2 y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x YtJ y ->YhU y h regions bs tx arr old others ->YTv y h old others Src bs tx bw ow ->Inv y ->Yep y bw ->w2n msg+176<=w2n packet ->evaluate(YtJ,y)=(Some(panSem.Return ret),z) ->YcO y bs ->YcO z bs.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Gap Run Link.
pose proof Top as(Ptr&_).
pose proof Seed as(Cb&Co&_).
assert(Init:More(Yj y)).
{ pose proof(Y7Y y(Yj y)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as Ly.
destruct(YX0 y h regions bs tx arr old others bw Top Cb)as(rb&I&Addr&Sz&Rb).
split;[exact Ly|split;[exact(conj Cb Co)|]].
destruct Ly as(G&hp&parts&records&zones&os&fs&ix&H&Dir&_&_&_&_&_&Name&_&_&Ix&_).
assert(hp=h)by(change(Yn y hp)in H;unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
split;[exact(conj(Yha0 _ _ _ _ _ _ _ h ix G H Name Ix)(YEq y(Yj y)eq_refl))|].
split;[exact(YhZx y(Yj y)_ _ _ _ _ eq_refl Dir)|split].
- intros q Q;unfold Yn in Q,H;rewrite H in Q;injection Q as<-;lia.
- split;[|intros;reflexivity].
rewrite<-Addr in Empty|-*;exact(proj1(YhUd y h rb _ _ Rb Empty)). }
clear Ptr. set(J:=fun st=>More st/\YcO st bs).
assert(End:J(Yj z)).
{ refine(YhaB initial x y z h regions bs tx arr old others Src bw ow ret J(w2n h)M At Ry Top Seed(conj Init(Yoa y(Yj y)bs eq_refl Link))_ _ _ Run).
- intros w v(V&_)E _;injection E as<-.
exact(YhaC y(Yj w)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ V).
- intros u w en fin new b o key rv Mu(Start&Li)B0 O0;injection B0 as<-;injection O0 as<-.
intros Hp B T Alloc Frame Row Tab K V StoreRun Values.
destruct(YhaH y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)Mu Gap Start Alloc Frame)as(Me&Before&Cells&Side&Old&Limit&Early).
assert(Key:YiE en ow key).
{ change(YiE(Yj en)ow key);rewrite Frame;exact Row. }
assert(ReadIx:YcO(Yj fin)bs).
{ apply(Yoa fin(Yj fin)bs eq_refl).
refine(YhaJ en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Build_record_table 32 20 24 32)bw key new rv owns ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])Tab K V StoreRun ltac:(discriminate)_).
exact(YhaL y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)Mu Gap Start Alloc Frame(Yoa(Yj u)u bs eq_refl Li)). }
assert(Step:w2n h<=w2n new/\More(Yj fin)).
{
destruct(YhSC en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv Me Before(proj1 Cells)(proj2 Cells)Key Tab K V StoreRun)as(After&Same).
pose proof(YhSE en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv Me Before Cells Key Tab K V StoreRun)as Rec.
destruct(YhaG y en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Build_record_table 32 20 24 32)bw key new rv(w2n h)owns ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])Tab K V StoreRun Side Old(proj2 After))as((SideT&TraceT) &OldT&Grow).
destruct Start as(_&_&_&_&Floor&Term&_).
pose proof(Floor new Hp)as Age.
pose proof After as(G&hp&_&_&_&_&_&ix&H&_&_&_&_&_&_&Name&_&_&Ix&_).
split;[exact Age|].
split;[exact(Y7Y fin(Yj fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl After)|split;[exact Rec|split]].
- split;[|exact(YBA y fin(Yj fin)TraceT(YEq _ _ eq_refl))].
exact(Yha1 fin(Yj fin)bs tx msg fence first owns(w2n h)hp ix G H ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix SideT eq_refl eq_refl eq_refl ltac:(intros;reflexivity)).
- split;[exact(YhZy y fin(Yj fin)hp hp dir(w2n h) (YI _ _ _ _ StoreRun Me)H H(N.le_refl _)eq_refl eq_refl eq_refl ltac:(intros;reflexivity)OldT)|].
split;[|split].
+destruct(proj1 Before)as(h0&_&_&_&Ptr&_).
intros q Q;exact(N.le_trans _ _ _(Limit h0 Ptr)(Grow h0 q Ptr Q)).
+exact(Values _ Term Age).
+intros a A;exact(eq_trans(Same a A)(Early a A)).
}
exact(conj(proj1 Step)(conj(proj2 Step)ReadIx)).
- intros st en fin hp os o1 dst o2 src rv Site Frame S D Peer Width Ready Tx Body Age(A&I).
split;[exact(Yha3 initial y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ st en fin hp regions os o1 dst o2 src rv M Site Frame S D Peer Width Ready Tx Body Age A)|].
exact(YhaK initial st en fin(Yj fin)hp regions bs tx arr os o1 dst o2 src rv M Site Frame eq_refl S D Peer Width Ready Tx Body(Yoa(Yj st)st bs eq_refl I)). }
exact(Yoa(Yj z)z bs eq_refl(proj2 End)).
Qed.
End Qc9H.
Module Qc9I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qbl Qas QZ QT QU QbU Qaa Qg2 QQ QAq QJ Qcy Q8o QaQ Qat QIo Qau QG Qb9O QaT Qae QbC Qa0 Qfk QcN QcA.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Theorem YhaN {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src ret:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->reached QG.entry_call initial union_body s ->Y7 s bs tx msg fence first owns ->YzJ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaJ]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->record_offset br<>72 ->YcO s bs ->YcO t bs.
Proof.
intros owns M At(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin Tin Width D S ArgD ArgS Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybq s bs _ _ br Block Bin)as(pre&target&post&Old& ((Ddom&Dptr) &Dw&_)).
destruct(Ybq s tx _ _ tr Tx Tin)as(before&source&after&Fresh& ((_&Sptr) &Sw&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
assert(NDold:List.NoDup(map Yq old)).
{ rewrite List.map_app in ND;apply List.NoDup_app_remove_r in ND.
rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND). }
rewrite Eq in Gr,ND.
destruct(YeFo s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya9 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
destruct(YeG6 initial s t hp owns pre target tail source ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)ND Bounds Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
intros Off(h0&item&Entry&Slot&R&Size).
unfold Yn in Entry;rewrite Ptr in Entry;injection Entry as<-.
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ _ Block In)as(xs&r&ys&E&Sq&_).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Ir:List.In r(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;auto).
assert(Id:item=r).
{ apply(Ya9 s hp hp item r(proj1 R)(proj1(proj1 Gr r Ir))).
pose proof(proj2 Sq)as Q;pose proof(proj2 Slot)as V;cbn[YaJ record_offset]in Q;congruence. }
subst item.
assert(Ne:Yq target<>Yq r).
{ refine(Yf3F s bs _ old Block NDold br YaJ _ _ Bin In Off _ Sq).
split;[exact Ddom|congruence]. }
assert(Peers:List.In r(pre++tail)).
{ apply in_app_or in Ir as[I0|[I0|I0]];[apply in_or_app;auto|congruence|apply in_or_app;auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:YaS t hp r).
{ apply(YeU s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;auto|exact C]. }
assert(J:List.In r(pre++YdP target arrays::tail)).
{ apply in_app_or in Peers;apply in_or_app;cbn[List.In];tauto. }
exists top,r;split;[exact P|split;[|exact(conj(conj(proj1(proj1 Group r J))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yl;rewrite(W bs 80 _ ltac:(left;left;left;left;auto));[exact(proj2 Slot)|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc9I.
Module Qc9J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QVW Qbl Qc9I Qas QZ QT QpS QbU QawZ Qg2 QQ Qaf QJ Qab Qau QG QaT QbC QVa.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Theorem YhaO {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(YPb off)s ->List.In off[24;8;40;16;48] ->Inv s ->evaluate(YPb off,s)=(None,t) ->YcO s bs ->YcO t bs.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeGB off Off)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaJ]))by(apply in_or_app;auto).
destruct(Ybq s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybq s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQ2 s t off bs tx(Yq source)(Yq target)(YJ _ _(proj1 M)_ _ At)Bs Ts DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
pose proof(Y7Y s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yl en bs(record_offset br)=Word(Yq target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yq target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yq source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yq source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
intro Link.
assert(Ne:record_offset br<>72).
{ rewrite Bo;cbn[List.In]in Off;repeat destruct Off as[<-|Off];[discriminate|discriminate|discriminate|discriminate|discriminate|contradiction]. }
apply(Yoa end_ t bs Exit).
exact(YhaN initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body Ne(Yoa s en bs Entry Link)).
Qed.
End Qc9J.
Module Qc9K.
Import Q0x Qc90 Qae Qc94 Q9y Q98 Qc8s Qbx QbU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qae Qln QfQ QY Qab QQ QG QT QN QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import panLang.
Import QawZ.
Import QpS QaX Qawg QaC Qas.
  Import QaT Qc9A Qc9D Qb9O Qw1 Qdj Qc9H Qc9J Qg2.
Theorem YhaP {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route YewW(Yh guestFn_merge_tx_into_block)x YtJ y ->evaluate(YtJ,y)=(Some(panSem.Return ret),z) ->w2n msg+176<=w2n packet ->Inv x ->YhU x hp regions bs tx arr old others ->YTv x hp old others Src bs tx bw ow ->Yep x bw -> (YcO x bs ->YcO z bs) /\ (exists bound,w2n hp<=w2n bound/\Yha4 z bs dir bound/\forall top,Yn z top ->w2n bound<=w2n top) /\ YhaD z bs arr/\Inv z/\Y5n x z dir/\YNr x z/\forall a,YgA pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G0 T0 F0 Empty0.
pose proof At as At0;pose proof(YdH _ _ _ _ _ Route)as Ry.
pose proof(reached_trans _ _ _ _ _ _ At(YdH _ _ _ _ _ Route))as Site.
rewrite installed_union_order in At,Route;cbn[fold_right YSF]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YNg initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(YeGD initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24 M A1 ltac:(cbn[List.In];tauto)G0 R1)as(G1&K1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YNg initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(YeGD initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8 M A2 ltac:(cbn[List.In];tauto)G1 R2)as(G2&K2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YNg initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(YeGD initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40 M A3 ltac:(cbn[List.In];tauto)G2 R3)as(G3&K3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YNg initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(YeGD initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16 M A4 ltac:(cbn[List.In];tauto)G3 R4)as(G4&K4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YNg initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(YeGD initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48 M A5 ltac:(cbn[List.In];tauto)G4 R5)as(G5&K5).
destruct(YhaF initial x u1 hp regions bs tx arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)Src bw ow M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 Empty0 R1)as(h1&o1&L1&T1&F1&Empty1).
destruct(YhaF initial u1 u2 h1 regions bs tx arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)Src bw ow M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 Empty1 R2)as(h2&o2&L2&T2&F2&Empty2).
destruct(YhaF initial u2 u3 h2 regions bs tx arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)Src bw ow M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 Empty2 R3)as(h3&o3&L3&T3&F3&Empty3).
destruct(YhaF initial u3 u4 h3 regions bs tx arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)Src bw ow M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 Empty3 R4)as(h4&o4&L4&T4&F4&Empty4).
destruct(YhaF initial u4 u5 h4 regions bs tx arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)Src bw ow M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 Empty4 R5)as(h5&o5&L5&T5&F5&Empty5).
split.
{ intro Index0.
pose proof(YhaO initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24 M A1 ltac:(cbn[List.In];tauto)G0 R1 Index0)as Index1.
pose proof(YhaO initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8 M A2 ltac:(cbn[List.In];tauto)G1 R2 Index1)as Index2.
pose proof(YhaO initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40 M A3 ltac:(cbn[List.In];tauto)G2 R3 Index2)as Index3.
pose proof(YhaO initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16 M A4 ltac:(cbn[List.In];tauto)G3 R4 Index3)as Index4.
pose proof(YhaO initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48 M A5 ltac:(cbn[List.In];tauto)G4 R5 Index4)as Index5.
exact(YhaM initial x u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h5 regions o5 others Src bw ow ret M At0 Ry T5 F5 G5 Empty5 Room Run Index5). }
destruct(YhaI initial x u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h5 regions o5 others Src bw ow ret M At0 Ry T5 F5 G5 Empty5 Room Run)as(Frontier&FinalBound&Band&Final&Carry&Trace&K).
split;[exists h5;split;[lia|exact(conj Frontier FinalBound)]|].
split;[exact Band|].
split;[exact Final|split].
{ intros area Areas0.
pose proof(YhZY initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24 M A1 ltac:(cbn[List.In];tauto)G0 R1 area Areas0)as Areas1.
pose proof(YhZY initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8 M A2 ltac:(cbn[List.In];tauto)G1 R2 area Areas1)as Areas2.
pose proof(YhZY initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40 M A3 ltac:(cbn[List.In];tauto)G2 R3 area Areas2)as Areas3.
pose proof(YhZY initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16 M A4 ltac:(cbn[List.In];tauto)G3 R4 area Areas3)as Areas4.
pose proof(YhZY initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48 M A5 ltac:(cbn[List.In];tauto)G4 R5 area Areas4)as Areas5.
exact(Carry area Areas5). }
split.
{
pose proof(YhZo initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24 M A1 ltac:(cbn[List.In];tauto)G0 R1)as O1.
pose proof(YhZo initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8 M A2 ltac:(cbn[List.In];tauto)G1 R2)as O2.
pose proof(YhZo initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40 M A3 ltac:(cbn[List.In];tauto)G2 R3)as O3.
pose proof(YhZo initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16 M A4 ltac:(cbn[List.In];tauto)G3 R4)as O4.
pose proof(YhZo initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48 M A5 ltac:(cbn[List.In];tauto)G4 R5)as O5.
exact(YBA x u1 z O1(YBA u1 u2 z O2(YBA u2 u3 z O3(YBA u3 u4 z O4(YBA u4 u5 z O5 Trace))))). }
intros a W;now rewrite(K a W),(K5 a W),(K4 a W),(K3 a W),(K2 a W),(K1 a W).
Qed.
Theorem YhaQ {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route YewW(Yh guestFn_merge_tx_into_block)x YtJ y ->evaluate(YtJ,y)=(Some(panSem.Return ret),z) ->w2n msg+176<=w2n packet ->Inv x ->YhU x hp regions bs tx arr old others ->YTv x hp old others Src bs tx bw ow ->Yep x bw -> (YcO x bs ->YcO z bs) /\ Inv z/\Y5n x z dir/\YNr x z/\forall a,YgA pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G T Seed Empty.
destruct(YhaP initial x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow M At Route Run Room G T Seed Empty)as(Index&_&_&Rest).
exact(conj Index Rest).
Qed.
End Qc9K.
Module Qc9L.
Import Q0x Q98 Qc8s.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ Qae QJ QQ QbY Qab Qiz Qay Qhj QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC QuB QcA Qcy Qbl Qay QaT Qau Qhj QJ Qeg.
Import alignment.
Import Q0X QaK QuB.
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
Import QN QT QQ QaP Qh5 Qeg QJ QmM QG Qhl Qgv Qdj Qae Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj QZ.
Import Qqz QZG QZg QaN3 Qnx Qj7 QRi QpS Qa0 Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qw1 QdJ QQw Qhj Qay.
Import Qxr QtF Qc5h QuB.
Import QMQ Qb9O Qc5i QvH Qdj.
Import Qc5j Qc5k QaQ QKh QAd Qlt QoL Qae.
Definition merge_records(bs tx b:word 64)(n:N):=(b=bs/\n=80) \/ (b=tx/\n=72).
Import Qc5T QCK Qxk QCV Qbos Qcy Qa8 Qc5l Qc5n QlP Qfr Qc9K QawZ QaC QbU Qas QfQ Qlt Qg2 QeP.
Definition merge_protected(bs tx:word 64)(extra:word 64->N->Prop) (b:word 64)k:=merge_records bs tx b k \/ (b=n2w 88/\k=w2n bs+80-88) \/extra b k.
Import QIo.
Theorem YhaR {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X s dir packet) ->Ydg s bs tx buf arr msg owns X ->YXC s bs tx sources ->YlX s bs bo buf(Yde sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye7 s bs arr ->Yb8 s tx ->Yh5 s tx hp0 outer sources ->YhG s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yav(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->Yep s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Y7 s bs tx msg fence first extra -> (forall r,List.In r sources ->Yau r=32 ->Yav extra r) -> (forall p k,extra p k ->w2n msg+176<=w2n p ->YzJ s bs pl rows n bo arr tx log buf cell dir floor p k ->YzJ z bs pl rows n bo arr tx log buf cell dir floor p k) /\ (exists region:word 64->N->Prop,(forall b k,merge_protected bs tx extra b k ->region b k) /\ Ycd region s z/\YhUm z region bs tx arr) /\ Ye7 z bs arr/\Ycd(YDy bs arr)s z/\ (YcO s bs ->YcO z bs) /\ YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)z/\ Y5n s z dir/\YNr s z/\forall a,YgA pl bo a ->memory z a=memory s a.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep.
destruct(YW7 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&_).
pose proof(Y0v s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yed s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
pose proof(YId s bs tx msg fence first owns(fun _ _=>False)extra(Yey s bs tx msg fence first(fun b k=>owns b k \/False)owns(proj1 Reg)ltac:(intros b k[J|J];[exact J|contradiction]))Extra)as Combined.
destruct Reg as(_&top&parts&records&zones&os&fs&ix&Pt&_&Os&_&Gr&Strong&_).
pose proof Combined as(hp&old&fresh&warm&H&A&Max&BL&_&_&_&_&Bs&Ts&Old&Fresh&_&Group&ND&Bounds).
assert(Eh:hpt=hp)by(unfold Yn in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yn in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(YtE s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->YaD s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
set(Rgn:=merge_protected bs tx extra).
assert(Inc:forall b k,Rgn b k ->owns b k \/False \/extra b k).
{ intros b k[[(-> & ->)|(-> & ->)]|[(-> & ->)|J]];[now left|now left| |now right;right].
left;left;left;left;right;right;right;right;right;split;reflexivity. }
assert(Avoid:forall r,List.In r(old++fresh) ->Yav(Yde sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1&o2&B1&B2& ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(Ya9 s hp hp r' row(proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(YaQ s hp row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl s bs 72=panSem.Word(Yq r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->Ybi s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(YhUC s bs tx sources hp o1 fresh St B1 Fresh R1)as Gap.
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:Ydd s hp(fun b k=>Rgn b k \/Yde sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G&Apart).
split;[exact G|intros b k c l[O|S];[exact(Apart b k c l(Inc b k O))|exact(Avoid r I b k c l S)]].
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map Yq(old++fresh))).
{ rewrite map_app in ND;exact(proj1(YOH _ _ ND)). }
assert(Src:forall r,List.In r sources ->Yau r=32 ->Ybi s hp r/\w2n tx+72<=w2n(Yq r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B&Key&Str&Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min&Ak&An&Ao&_&Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Away:forall r,List.In r sources ->Yau r=32 ->Yav Rgn r).
{ intros r I W b k c l J Seg.
destruct(Src r I W)as(Ready&Lo).
pose proof(Yuo s hp r c l Ready Seg).
destruct J as[[(-> & ->)|(-> & ->)]|[(-> & ->)|E]].
- left;lia.
- left;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Sep r I W b k c l E Seg). }
destruct(YhUb s hp Rgn bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U(fun b k O=>Bounds b k(Inc b k O))K L T(or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl)))Rows Fields Src Pair Away)as(others&Top&Cover).
destruct(YhUg s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw&Seed).
destruct(YhUh s z ret Run)as(y&Route&Tail).
destruct(YhUo initial s y hp _ bs tx arr old others _ bw _ M At Route(YhUi s hp _ bs tx arr old others Top)Seed z ret Tail)as(EndRows&Words&Final&Zero).
  split.
{ intros p k J LowP GapP.
pose proof(Bounds p k(or_intror(or_intror J)))as(_&_&Below).
set(last:=n2w(w2n p+k):word 64).
assert(Len:w2n last-w2n p=k)by(unfold last;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt hp);lia);lia).
assert(Tables:Y7 s bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)p last)).
{ refine(Yey s bs tx msg fence first _ _ Combined _).
intros a l[Q|[-> ->]];[left;now left|rewrite Len;right;now right]. }
rewrite<-Len in GapP|-*.
exact(proj2(proj1(proj2(YhaQ initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first p last ret hp Rgn old others(Ygu sources)bw(Yq outer)M At Route Tail LowP(conj Tables GapP)Top Seed(Empty bw(proj1 Seed)))))). }
split;[exists(fun b k=>Rgn b k \/YDy bs arr b k);exact(conj(fun b k J=>or_introl J)(conj Words Final))|].
split;[exact EndRows|split;[intros b k a G C;exact(Words b k a(or_intror G)C)|]].
exact(YhaQ initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp Rgn old others(Ygu sources)bw(Yq outer)M At Route Tail Room Begin Top Seed(Empty bw(proj1 Seed))).
Qed.
End Qc9L.
Module Qnq.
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
Import QdB QcD Qb2 Qel Qln Qcy Qab QlT QN Qat Qau QcA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqT QNH Qeu QbO.
Definition YLF(s:S)dir:=exists hp parts records zones index,YcW s hp dir parts records zones/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) /\ YaD s hp index/\ forall ws item,Yaz s ws item ->forall b len,YeK s hp dir parts records zones b len \/YV index b len ->forall c k,YV item c k ->YU b len c k.
  Lemma YhaS(s:S)ws bs pl msg X item:FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YhB s ws bs pl msg X item ->forall w q,Yaz s w q ->q=item.
Proof.
intros Name(_&_& (_&Slot) &_&_& (h&Ready) &_)w q(hp&_&_&_&_&W& (_&Ptr) &_&_&R).
rewrite Name in W;injection W as<-.
refine(Ya9 s hp h q item(YaQ _ _ _ R) (YaQ _ _ _ Ready)_).
rewrite Slot in Ptr;now injection Ptr.
Qed.
Theorem YhaT(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YTm mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YLF s dir.
Proof.
intros(_&ws&item&W&Data&Peer&_&_&hp&parts&records&zones&old&fresh&index&H&Dir&_&_&_&_&_&Name&_&Start&Ready&_&_&_&Floor&_&_& (_&_&Protect) &_)Keys Low Above.
pose proof Dir as(_&_&_&_&_&Lists).
exists hp,parts,records,zones,index;refine(conj Dir(conj Name(conj Ready _))).
intros w q Live b len Read c k Seg.
pose proof(YhaS s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High].
- right;destruct Read as[P|I].
+pose proof(Yvw s hp dir _ _ _ floor Lists Floor b len P);lia.
+pose proof(Ydo s hp index b len Ready I);lia.
- destruct Read as[P|I].
+destruct(Protect c k(conj Seg High))as(Cover&Rows&Zones).
exact(YCT s hp dir parts records zones c k Lists Cover Rows Zones b len P).
+exact(proj2(Peer c k(conj Seg High))hp index H Name Ready b len I).
Qed.
Lemma layout_same(s t:S)dir:Yj t=Yj s ->YLF s dir ->YLF t dir.
Proof.
intros E(h&ps&rs&zs&ix&Dir&N&R&Gap).
exists h,ps,rs,zs,ix;split;[exact(YuU s t h dir ps rs zs E Dir)|].
change(FLOOKUP(globals(Yj t))(Yag false)=Some(ValWord(Yq ix)) /\ YaD(Yj t)h ix/\ forall ws item,Yaz(Yj t)ws item ->forall b len,YeK(Yj t)h dir ps rs zs b len \/YV ix b len ->forall c k,YV item c k ->YU b len c k).
rewrite E;exact(conj N(conj R Gap)).
Qed.
End Qnq.
Module Q4g.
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
Import QcD QNH Qb2 Qab Qnq QN Qat Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YhaU(s:S) (bs:word 64) :=exists hp ix,Yn s hp/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) /\ YaD s hp ix/\ forall w q,Yaz s w q ->forall b len c k,YV ix b len ->YV q c k ->w2n bs<w2n c+k ->YU b len c k.
Theorem YhaV(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YTm mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->YhaU s bs.
Proof.
intros(_&ws&item&W&Data&Peer&_&_&hp&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (_&ix&Key&_&Ready&_) &_) &_)Keys.
exists hp,ix;split;[exact H|split;[exact Key|split;[exact Ready|]]].
intros w q Live b len c k I Seg Above.
pose proof(YhaS s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High];[lia|].
apply(proj1(Peer c k(conj Seg High))b len);right.
exists hp,ix;auto.
Qed.
Lemma YhaW(s t:S)bs:Yj t=Yj s ->YhaU s bs ->YhaU t bs.
Proof.
intro Frame;change(YhaU(Yj s)bs ->YhaU(Yj t)bs).
now rewrite Frame.
Qed.
End Q4g.
Module Q3P.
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
Import QcD Qfg QHd Qb2 QZ Qab Qcy Q4g QaQ QN Qat Qau QAd Qae Qa8 QcA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YFT(s:S) (bs:word 64) :=exists ix,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) /\ YC6 s(Yq ix)=ix/\ forall w q,Yaz s w q ->forall b len c k,YV ix b len ->YV q c k ->w2n bs<w2n c+k ->YU b len c k.
Lemma YhaX(s t:S)bs:Yj t=Yj s ->YFT s bs ->YFT t bs.
Proof.
intro Frame;change(YFT(Yj s)bs ->YFT(Yj t)bs).
now rewrite Frame.
Qed.
Lemma YhaY(s:S)bs:YhaU s bs ->YFT s bs.
Proof.
intros(h&ix&H&Name&Ready&Apart).
exists ix;exact(conj Name(conj(Yrq s h ix(YaQ s h ix Ready))Apart)).
Qed.
Lemma YhaZ(s t:S)bs ws item:YFT s bs ->Yaz s ws item ->Yaz t ws item ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) -> (forall tab,FLOOKUP(globals s)(Yag true)=Some(ValWord tab) ->forall i,i<=80 ->Yl t tab i=Yl s tab i) ->YFT t bs.
Proof.
intros(ix&Name&Read&Apart)Before After Key Keep.
exists ix;split;[now rewrite Key|split].
- rewrite<-Read at 2;unfold YC6,YP0.
now rewrite !Keep by(first[exact Name|lia]).
- intros w q Q;destruct(live_cache_unique t ws item w q After Q)as(-> & ->).
exact(Apart ws item Before).
Qed.
Lemma Yhaa(s:S)bs tx msg fence first owns buf arr hp ix:Y7 s bs tx msg fence first owns ->YjK s bs tx buf arr ->Ymp s msg ->Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) ->YaD s hp ix ->Y7 s bs tx msg fence first(YV ix).
Proof.
intros(h&old&fresh&warm&H&Al&Cap&B&T&F&M&End&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)Protected Headers Ptr Key Ready.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Protected hp old fresh ix Ptr Bl Tr(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))Key Ready)as(_&Lower&_).
destruct(Headers hp ix Ptr Key Ready)as(_&_&Upper).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;pose proof(proj1(proj1 Group r I))as R;split;[exact R|].
apply YCO;apply in_app_or in I as[L|U].
+intros b len c k Seg;apply(Lower b len c k);right;right;exists r;auto.
+exact(Upper warm r W U R).
- destruct Ready as(Base&Width&Stride&Contents).
exact(YhM _ _ _ _ _ _ Contents Base Stride).
Qed.
End Q3P.
Module QWh.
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
Import QZ QT Qxr Qsj QQ Qc9L Qc5k QMQ Qw1 Qc5n QJ Qab Qj1 Qb8c QN Qor Qau QG Qc5i QlP QvH Qb9K Qb9O QaT Qa8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
  Definition Yt8 {F}(s:state 64 F)hp bs(tx:word 64)old others:=forall bw,Yl s bs 32=panSem.Word bw ->YhN s bw(n2w 20*n2w 8)%w(fun v=>YG1 s hp others v/\w2n v<w2n tx) /\ (forall r,List.In r old ->Yq r=bw ->YDw s r).
Theorem Yhab {F}(s:state 64 F)hp owns bs tx arr old others hp0 outer sources:YhU s hp owns bs tx arr old others ->Yh5 s tx hp0 outer sources -> (forall v,Ygu sources v ->Y3L others v) ->Yt8 s hp bs tx old others -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) ->w2n tx<=w2n(Yq outer) ->exists bw,YTv s hp old others(Ygu sources)bs tx bw(Yq outer).
Proof.
intros(_&_&_&_&_&Old&Fresh&Ready&_&ND&_) (_& (_&Slot) &R&Terminals)Members Prior Floor Bound.
destruct(YAv _ _ _ Old(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&InB& (_&B) &_).
change(Yl s bs 32=panSem.Word(Yq br))in B.
destruct(Fresh(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(tr&InT& (_&T) &Width&_).
change(Yl s tx 32=panSem.Word(Yq tr))in T.
change(Yau tr=20)in Width.
rewrite Slot in T;injection T as E.
exists(Yq br);split;[exact B|split;[exact Slot|split]].
- intros v V;pose proof(Members v V)as M;split;[exact M|].
destruct M as(q&I&Addr&W);intro Eq.
assert(Same:q=tr)by(exact(Yf0Y _ q tr ND(in_or_app _ _ _(or_intror I)) (in_or_app _ _ _(or_intror InT))(eq_trans Addr(eq_trans Eq E)))).
subst q;lia.
- destruct(Prior _ B)as(Entries&Links).
split.
+refine(YeHa s _ _ _ _ _ Entries).
intros v(Here&Early);split;[exact Here|split;[|intro Eq;rewrite Eq in Early;lia]].
intros(q&I&Addr&_);specialize(Floor q I);rewrite Addr in Floor;lia.
+split;[|exact Links].
exact(Yf3H s hp0 outer sources(proj1 R) (YeHD s hp0 outer sources R Terminals)).
Qed.
Theorem Yhac {F}(initial s z:state 64 F)ret hp owns bs tx arr old others hp0 outer sources:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YhU s hp owns bs tx arr old others ->Yh5 s tx hp0 outer sources -> (forall v,Ygu sources v ->Y3L others v) ->Yt8 s hp bs tx old others -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) ->w2n tx<=w2n(Yq outer) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Ycd owns s z/\YhUm z owns bs tx arr.
Proof.
intros M At Top Directory Members Prior Floor Bound Run.
destruct(Yhab s hp owns bs tx arr old others hp0 outer sources Top Directory Members Prior Floor Bound)as(bw&Seed).
destruct(YhUh s z ret Run)as(y&Route&Tail).
destruct(YhUo initial s y hp owns bs tx arr old others _ bw _ M At Route Top Seed z ret Tail)as(_&Words&Final&_).
exact(conj Words Final).
Qed.
  Theorem Yhad {F}(initial s z:state 64 F)ret hp owns bs tx arr old others Src bw ow:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YhU s hp owns bs tx arr old others ->YTv s hp old others Src bs tx bw ow ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists h rows peers,YhU z h owns bs tx arr rows peers/\ forall later:word 64,w2n h<=w2n later ->Yt8 z h bs later rows peers.
Proof.
intros M At Top Seed Run.
destruct(YhUh s z ret Run)as(y&Route&Tail).
destruct(YhUf initial s y hp owns bs tx arr old others Src bw ow M At Route Top Seed z ret Tail)as(h&rows&peers&src&b&o&Final&Slot&Entries&Links).
exists h,rows,peers;split;[exact Final|].
intros later Limit tab Name;rewrite Slot in Name;injection Name as<-.
split;[|exact Links].
refine(YeHa z _ _ _ _ _ Entries).
intros v(Here&_);split;[exact Here|].
destruct Here as(r&I&Addr&Width&Base&Key&Stride&Contents).
destruct(YhM z h(Yq r) (Yau r) (table_stride r) (table_arrays_at r)Contents Base Stride(Yq r)88(or_introl(conj eq_refl eq_refl)))as(_&_&End).
rewrite Addr in End;lia.
Qed.
End QWh.
Module Q6R.
Import Qor.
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
Import QZ Qa8 Qb9L Qau Qj1 QlP QT.
Open Scope N_scope.
Import Qc94 Qw1 QaT QMQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yhae(sys:S)bs(low:word 64):=exists bw,Yl sys bs 32=panSem.Word bw/\ YhN sys bw(n2w 20*n2w 8)%w(fun v=>w2n low<=w2n v).
  Lemma Yhaf(z sys:S)h oldOwn bs oldTx arr previous prior dir bound low:YhU z h oldOwn bs oldTx arr previous prior ->Yha4 z bs dir bound ->w2n low<=w2n bound ->Yl sys bs 32=Yl z bs 32 ->memaddrs sys=memaddrs z -> (forall r,List.In r previous ->Yl z bs 32=panSem.Word(Yq r) ->Ycd(YV r)z sys) ->Yhae sys bs low.
Proof.
intros(_&_&_&_&_&Rows&_&Good&_) (_&bw&Slot&Terms)Age Eq Dom Keep.
destruct(YAv _ _ _ Rows(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&Ib& (_&Field) &_).
change(Yl z bs 32=panSem.Word(Yq br))in Field.
rewrite Field in Slot;injection Slot as<-.
exists(Yq br);split;[exact(eq_trans Eq Field)|].
refine(YeHa sys _ _ _ _ _(Y4e z sys h br _ _(Good br Ib)Terms Dom(Keep br Ib Field))).
intros v Above;exact(N.le_trans _ _ _ Age Above).
Qed.
End Q6R.
Module Q3y.
Import QDA.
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
Import Qas QT QJ Q3P Q4g QN Qau Qxk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6R QqT Qru Quj QBY QzW Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yhag(sys:S)bs pl(arr:word 64)buf item registry regions:=exists(last:S)origin hp packet X ws msg,Yfl X origin last hp registry regions packet/\ YhB last ws bs pl msg X item/\ X(n2w 88)(w2n arr+128-88) /\X buf 64/\ named_storage_index_covered last X/\YrI last sys/\ Yhae sys bs hp/\ (forall top,Yn sys top ->w2n hp<=w2n top).
Theorem Yhah(last sys:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item:YkN last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Ydg last bs tx buf arr msg owns X ->YhB last ws bs pl msg X item ->YrI last sys -> (forall h,Yn last h ->Yhae sys bs h) -> (forall h top,Yn last h ->Yn sys top ->w2n h<=w2n top) ->exists registry regions hp,Yn last hp/\YjL last hp dir registry regions X/\ Yhag sys bs pl arr buf item registry regions.
Proof.
intros((Runtime&hp&parts&records&zones&old&fresh&index&A&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (origin&registry&regions&Group&Accounts&Private) &Named) &IX) &Covered&_) (_&Buffer&Prefix&_)Data Back Floor Grow.
exists registry,regions,hp;split;[exact A|split;[exact Accounts|]].
exists last,origin,hp,packet,X,ws,msg.
exact(conj Group(conj Data(conj Prefix(conj Buffer(conj Covered(conj Back(conj(Floor hp A) (fun top=>Grow hp top A)))))))).
Qed.
End Q3y.
Module Qc9M.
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
Import QaC QbO QcD QHd Qb2 QeD Qas QCK QZ QT Qag Qdj QbU Qaa Qbos QQ Qc9L Qaf QJ Q3P Q4g QCV Qlt QN Qat Qau QG Qc5T Qay Qxk QAd QvH QtF QuB QaCr QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example storage_header_checks:forallb(Qag.entry_ok(Yag true)YhP)(functions guestAst)=true/\ keeps_key(Yag true)YhP(Yh guestFn_merge_tx_into_block)=true/\ keeps_key(Yag true)YhP YoK=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QBY Qcy QcA.
  Definition Yhai(s t:state 64 HostMemory.HostMemory):=FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\ forall tab,FLOOKUP(globals s)(Yag true)=Some(ValWord tab) ->forall i,i<=80 ->Yl t tab i=Yl s tab i.
Lemma Yhaj(s t:state 64 HostMemory.HostMemory)bs:YhaU s bs ->Yhai s t ->YrI s t.
Proof.
intros(h&ix&Ptr&Name&Live&_) (Key&Keep)top q _ Named Ready.
rewrite Key,Name in Named;injection Named as Eq.
assert(Read:YC6 t(Yq ix)=ix).
{ rewrite<-(Yrq s h ix(YaQ s h ix Live))at 2.
unfold YC6,YP0.
now rewrite !Keep by(first[exact Name|lia]). }
rewrite Eq,(Yrq t top q(YaQ t top q Ready))in Read.
subst q;exists h;auto.
Qed.
Lemma Yhak(s t u:state 64 HostMemory.HostMemory):Yhai s t ->Yhai t u ->Yhai s u.
Proof.
intros(A&B)(C&D);split;[exact(eq_trans C A)|].
intros tab Name i L;exact(eq_trans(D tab(eq_trans A Name)i L)(B tab Name i L)).
Qed.
Theorem Yhal(initial s z:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X s dir packet) ->Ydg s bs tx buf arr msg owns X ->YXC s bs tx sources ->YlX s bs bo buf(Yde sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye7 s bs arr ->Yb8 s tx ->Yh5 s tx hp0 outer sources ->YhG s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yav(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->Yep s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->YjK s bs tx buf arr ->Ymp s msg ->Yhai s z.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers.
destruct(YW7 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&Apart).
pose proof(Yhaa s bs tx msg fence first owns buf arr hpt st(proj1 Reg)Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->Yau r=32 ->Yav(YV st)r).
{ intros r I Width;apply YCO;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(YhaR initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YV st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)as(_& (region&Inc&Keep&_) &_).
destruct storage_header_checks as(Closed&Check&_).
split;[exact(Yap _ _ Closed(Yh guestFn_merge_tx_into_block,s)(YJ _ _(proj1 M)_ _ At)Check _ z Run)|].
intros tab Named i I;rewrite Name in Named;injection Named as<-.
unfold Yl;apply(Keep(Yq st)88 _(Inc _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))).
pose proof(Ydo s hpt st _ _ Live(or_introl(conj eq_refl eq_refl)))as(_&Bound).
unfold YC;rewrite Yo by(pose proof(w2n_lt hpt);lia);lia.
Qed.
Import QU Qae Qc2n Qeb Qai Qcy QcA.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem Yham(initial s z:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X s dir packet) ->Ydg s bs tx buf arr msg owns X ->YXC s bs tx sources ->YlX s bs bo buf(Yde sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye7 s bs arr ->Yb8 s tx ->Yh5 s tx hp0 outer sources ->YhG s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yav(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->Yep s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->YjK s bs tx buf arr ->Ymp s msg ->YhaU s bs ->forall ws item,Yaz s ws item ->Yaz z ws item ->YFT z bs.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Seed ws item LiveS LiveZ.
destruct(Yhal initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers)as(Key&Keep).
exact(YhaZ s z bs ws item(YhaY s bs Seed)LiveS LiveZ Key Keep).
Qed.
Theorem Yhan(start s t:S)lower packet hp rv:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YoK s ->Ya s(strlit "out")packet ->Yn s hp ->Yus hp ->evaluate(YoK,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n packet+96<=w2n hp -> (forall tab,FLOOKUP(globals t)(Yag true)=Some(ValWord tab) ->w2n tab+88<=w2n packet) ->Yhai s t.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Fit Early.
destruct(YhPz start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut)as(_&_&_&_&_&_&_&Write).
destruct storage_header_checks as(Closed&_&Check).
pose proof(Yap _ _ Closed(YoK,s)(YJ _ _(proj1 M)_ _ Site)Check _ t Run)as Eq.
split;[exact Eq|].
intros tab Named i I;specialize(Early tab(eq_trans Eq Named)).
unfold Yl;apply Write.
- rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros Bad;apply(f_equal w2n)in Bad;rewrite !Yo in Bad by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yhao(start s t:S)lower packet hp rv bs ws item:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YoK s ->Ya s(strlit "out")packet ->Yn s hp ->Yus hp ->evaluate(YoK,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n packet+96<=w2n hp ->YFT s bs ->Yaz s ws item ->Yaz t ws item -> (forall tab,FLOOKUP(globals t)(Yag true)=Some(ValWord tab) ->w2n tab+88<=w2n packet) ->YFT t bs.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Fit Seed Old New Early.
destruct(Yhan start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut Fit Early)as(Key&Keep).
exact(YhaZ s t bs ws item Seed Old New Key Keep).
Qed.
Lemma Yhap(s:S)bs(buf:word 64):YFT s bs ->w2n bs<=w2n buf ->forall v prev,Yaz s v prev ->forall h ix,Yn s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) ->YaD s h ix ->forall b len c k,YV ix b len ->YV prev c k ->w2n buf+64<=w2n c ->YU b len c k.
Proof.
intros(q&Name&Read&Apart)Low v prev Live h ix Ptr Key I b len c k Seg Cache High.
rewrite Name in Key;injection Key as Same.
rewrite Same,(Yrq s h ix(YaQ s h ix I))in Read.
subst ix;exact(Apart v prev Live b len c k Seg Cache ltac:(lia)).
Qed.
End Qc9M.
Module Q3z.
Import QHd Q0x Qab.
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
Import QaC QbO QcD QHd Qb2 QeD Qas QCK QZ QT Qdj QbU Qaa QQ QJ Q3P Q4g QN Qat Qau QG Qc5T Qay Qxk QAd QvH QtF QuB QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6R Qc94 QqT Quj QBY QzW Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q3y Qc9M Qw1 Qa8 Q4g.
Lemma Yhaq(s t:S):Yj t=Yj s ->Yhai s t.
Proof.
intros Frame;split.
- now change(FLOOKUP(globals(Yj t))(Yag true)=FLOOKUP(globals(Yj s))(Yag true));rewrite Frame.
- intros tab Name i L;exact(f_equal(fun x=>Yl x tab i)Frame).
Qed.
  Theorem Yhar(last en z mark sys:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item h oldOwn previous prior:YkN last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Ydg last bs tx buf arr msg owns X ->YhB last ws bs pl msg X item ->YhaU last bs ->Yj en=Yj last ->Yhai en z ->Yj mark=Yj z ->Yhai mark sys ->YhU z h oldOwn bs tx arr previous prior ->oldOwn packet 96 ->w2n bs+80<=w2n packet -> (exists bound,Yha4 z bs dir bound/\w2n bound<=w2n h/\ forall start,Yn en start ->w2n start<=w2n bound) -> (forall top,Yn sys top ->w2n h<=w2n top) ->memaddrs sys=memaddrs z -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) -> (forall p,Yn last p ->Yhae sys bs p) /\ exists registry regions hp,Yn last hp/\YjL last hp dir registry regions X/\ Yhag sys bs pl arr buf item registry regions.
Proof.
intros Loop Work Data Layout E Merge Exit Mark Top Packet Low(bound&Front&LimitH&Age)End Dom Write.
pose proof(Yhak last en sys(Yhaq last en E) (Yhak en z sys Merge(Yhak z mark sys(Yhaq z mark Exit)Mark)))as Identity.
assert(Entry:forall p,Yn last p ->Yn en p).
{ intros p P;change(Yn(Yj en)p);now rewrite E. }
enough(forall p,Yn last p ->Yhae sys bs p)as Floors.
{ split;[exact Floors|].
refine(Yhah last sys bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item Loop Work Data(Yhaj last sys bs Layout Identity)Floors(fun p t P T=>N.le_trans _ _ _(N.le_trans _ _ _(Age p(Entry p P))LimitH)(End t T))). }
intros p P.
pose proof Top as(_&_&_&_&_&_&_&Ready& (Group&_) &_&_&Bounds&_).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h)as Cap.
refine(Yhaf z sys h oldOwn bs tx arr previous prior dir bound p Top Front(Age p(Entry p P))_ Dom _).
- unfold Yl;apply Write.
+rewrite Yo by lia;lia.
+intros Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
- intros r I Slot b len a Seg Cell.
pose proof(proj2(Ydo z h r b len(Ready r I)Seg))as Fit.
pose proof(proj2(Group r(in_or_app _ _ _(or_introl I)))packet 96 b len Packet Seg)as Away.
unfold YC in Cell;unfold YU in Away.
apply Write;[lia|]. intros ->;rewrite Yo in Cell by lia;lia.
Qed.
Import QbU.
  Definition Yhas(sys:S)bs arr buf item:=exists(initial last en z finish:S)ret pl rows n bo tx log cell dir floor packet stop msg fence first hp0 outer sources X ws h,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial/\reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)en/\ Yj en=Yj last/\evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) /\ YkN last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ Ydg last bs tx buf arr msg owns X/\YhB last ws bs pl msg X item/\ YhG last hp0 sources X/\Yh5 last tx hp0 outer sources/\ YXC last bs tx sources/\YlX last bs bo buf(Yde sources) /\ YjK last bs tx buf arr/\Ye7 last bs arr/\Yb8 en tx/\ w2n msg+176<=w2n packet/\96<=w2n stop-w2n packet/\w2n bs<=w2n arr+128/\w2n arr+128<=floor/\ 88<=w2n bs/\w2n bs+80<=w2n bo/\w2n bo+72<=dimword 64/\ 88<=w2n(YD bs) /\w2n(YD bs)+24<=w2n arr+128/\w2n arr+128<=w2n tx/\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yav(YV r)q) /\ (forall r,List.In r sources ->Yau r=32 ->w2n packet+96<=w2n(Yq r)) /\ (forall bw,Yl last bs 32=panSem.Word bw ->Yep last bw) /\ Yj sys=Yj finish/\Yn z h/\YNr last finish/\ YhaU last bs/\Ymp last msg/\Yhai last finish/\ FLOOKUP(globals finish)(strlit "bal_accounts")=Some(ValWord dir) /\ (forall p,Yn last p ->Yhae finish bs p/\ w2n p<=w2n h) /\ (forall top,Yn finish top ->w2n h<=w2n top) /\ memaddrs finish=memaddrs z/\be finish=be z/\ (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a).
  Definition Yhat(mark:S)bs arr(packet:word 64)buf:=forall sys h,Yn mark h ->Yhai mark sys ->YNr mark sys ->FLOOKUP(globals sys)(strlit "bal_accounts")=FLOOKUP(globals mark)(strlit "bal_accounts") -> (forall top,Yn sys top ->w2n h<=w2n top) ->memaddrs sys=memaddrs mark ->be sys=be mark -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory mark a) ->forall ws item,Yaz mark ws item -> (exists pl registry regions,Yhag sys bs pl arr buf item registry regions) /\ Yhas sys bs arr buf item.
Definition Yhau(sys:S)bs arr buf:=forall ws item,Yaz sys ws item -> (exists pl registry regions,Yhag sys bs pl arr buf item registry regions) /\ Yhas sys bs arr buf item.
Definition Yhav(keys sys:S)bs arr:=YFT sys bs/\ forall buf,FLOOKUP(globals keys)Ybw=Some(ValWord buf) ->Yhau sys bs arr buf.
Lemma Yhaw(s t:S)bs arr buf:Yj t=Yj s ->Yhau s bs arr buf ->Yhau t bs arr buf.
Proof.
intros Frame Old ws item Live.
assert(L:Yaz s ws item)by(change(Yaz(Yj t)ws item)in Live;now rewrite Frame in Live).
destruct(Old ws item L)as(Weak&Trace).
split.
2:{ destruct Trace as(initial&last&en&z&finish&ret&pl0&rows&n&bo&tx&log&cell&dir&floor&packet&stop&msg&fence&first&hp0&outer&sources&X&world&h&Facts).
exists initial,last,en,z,finish,ret,pl0,rows,n,bo,tx,log,cell,dir,floor,packet,stop,msg,fence,first,hp0,outer,sources,X,world,h.
cbv zeta in Facts|- *.
now rewrite Frame. }
destruct Weak as(pl&registry&regions&last&origin&hp&packet&X&w&msg&Group&Data&Prefix&Buffer&Covered&Back&Floor&Grow).
exists pl,registry,regions,last,origin,hp,packet,X,w,msg.
refine(conj Group(conj Data(conj Prefix(conj Buffer(conj Covered(conj(YFV last s t Back(YDI s t Frame))(conj _ _))))))).
- change(Yhae(Yj t)bs hp);now rewrite Frame.
- intros h H;apply Grow;change(Yn(Yj t)h)in H;now rewrite Frame in H.
Qed.
Lemma Yhax(s t u v:S)bs arr:Yj t=Yj s ->FLOOKUP(globals v)Ybw=FLOOKUP(globals u)Ybw ->Yhav u s bs arr ->Yhav v t bs arr.
Proof.
intros F K(Header&A);split;[exact(YhaX s t bs F Header)|].
intros buf Name;rewrite K in Name;exact(Yhaw s t bs arr buf F(A buf Name)).
Qed.
End Q3z.
Module Qc9N.
Import Q9y.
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
Import QT Qw1 QJ Qab QWh QN Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yhay(s:S) (bs arr packet:word 64) (extra:word 64->N->Prop) :=exists z h rows peers oldOwn oldTx,Yj s=Yj z/\ YhU z h oldOwn bs oldTx arr rows peers/\ oldOwn(n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96/\ (forall b k,extra b k ->oldOwn b k) /\ YhaD z bs arr/\(forall later:word 64,w2n h<=w2n later ->Yt8 z h bs later rows peers).
End Qc9N.
Module Qu8.
Import Q9y.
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
Import QcD Qzh QbOH Qw1 QJ Qab QWh Qc9N QN Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YxG(bs:word 64)item b len:=YV item b len/\w2n bs<w2n b+len.
Definition Yhaz(s:S)bs arr packet:=exists ws item,Yaz s ws item/\Yhay s bs arr packet(YxG bs item).
Lemma Yhb0(s z:S)h rows peers oldOwn oldTx ws item bs pl arr msg packet:Yj s=Yj z ->Yaz s ws item ->Ylc pl bs msg item ->YhU z h oldOwn bs oldTx arr rows peers ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->oldOwn packet 96 -> (forall b k,YdL msg item b k ->oldOwn b k) -> (YhaD z bs arr/\(forall later:word 64,w2n h<=w2n later ->Yt8 z h bs later rows peers)) ->Yhaz s bs arr packet.
Proof.
intros Frame Live Loc Top Prefix Packet More Prior.
exists ws,item;split;[exact Live|].
exists z,h,rows,peers,oldOwn,oldTx.
refine(conj Frame(conj Top(conj Prefix(conj Packet(conj _ Prior))))).
intros b k(Seg&High);apply More;split;[exact Seg|].
destruct(Loc b k Seg)as[(_&Small)|L];[lia|exact L].
Qed.
End Qu8.
Module QOo.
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
Import Qau QeN Qat Qfw Qae QaT Qa8 QN QT QJ QZ QaP Qel Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qit Qab QJ QN Qat Qae Qad.
Import Qa8 Qln QBR QVS Qx9 Qgl QdN QCh Qhl QjC QqE Qgi QsH Qel Qnq QcD.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yhb1 {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)b len: (forall p n,YVm s hp tab size stride parts p n ->YU p n b len) ->Yov s hp tab size stride parts(fun _ p=>records p) ->Yov s hp tab size stride(YeYk parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdQ s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yl s tab 80=Word(n2w cap) ->Ywl parts tab stride ks ns ord cap ->Ywl(YeYk parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
assert(Sep:forall c k,Ytg tab ks ns ord cap stride c k ->YU b len c k).
{ intros c k S;destruct(Ceiling c k(ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap(conj Layout(conj End(conj Min(conj Installed(conj Apart S)))))))))))as[L|R];[now right|now left]. }
unfold YoM;repeat split;apply Sep;unfold Ytg;auto 6. }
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
  Definition Yhb2(zones:YzW)p len:YzW:=fun ad k b n=>YxO(zones ad k)b n/\YU b n p len.
Definition Yhb3 {F}(s:state 64 F)hp dir p len:=forall ad k l data count cap,Yt6 s hp dir ad ->Yl s ad(Yvg k)=Word l ->Yfa s l data count cap ->w2n data+cap*Yuu k<=w2n Yy ->YU data(cap*Yuu k)p len.
Lemma Yhb4(s:state 64 HostMemory.HostMemory)hp dir parts records zones p len ws item:YcW s hp dir parts records zones ->YLF s dir ->Yaz s ws item ->YV item p len ->Yhb3 s hp dir p len ->88<=w2n p ->24<=len ->w2n p+len<=w2n hp ->let more:=YeYk parts p len in let rs:=Yt6 s hp dir in let zs:=Yhb2 zones p len in YcW s hp dir more rs zs/\YcL more rs zs p len/\ forall c k,YcL parts records zones c k ->YcL more rs zs c k.
Proof.
intros D(top&ps&vs&us&ix&Dir&_&_&Gap)Live Seg Buff Low Size End more rs zs.
assert(top=hp)by(pose proof(proj1 D)as H;pose proof(proj1 Dir)as T;unfold Yn in H,T;rewrite H in T;now injection T).
subst top.
assert(Away:forall c k,YeK s hp dir parts rs zones c k ->YU c k p len).
{ intros c k J;exact(Gap ws item Live c k(or_introl(YH0 _ _ _ _ _ _ _ _ _ _ Dir J))p len Seg). }
destruct(YMM _ _ _ _ _ _ D)as(H&Name&Base&Bounds&Index&Lists).
split.
- refine(conj H(conj Name(conj Base(conj _(conj _ _))))).
+intros c k[J|(-> & ->)];[exact(Bounds c k J)|lia].
+exact(Yhb1 s hp dir 20 24 parts rs p len(fun c k J=>Away c k(or_introl J))Index).
+destruct Lists as[At Rc Cov Sep Pair Fit];constructor.
*intros ad A k;destruct(At ad A k)as(l&data&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&Hd&Buf).
exists l,data,n,cap;do 8(split;[assumption|]);split.
-- exists l,24;split;[split;[exact Hd|apply Away;right;right;exists ad,k;auto]|lia].
-- exists data,(cap*Yuu k);split;[split;[exact Buf|exact(Buff ad k l data n cap A Slot W Span)]|lia].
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
End QOo.
Module QG4.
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
Import QdB Qel Qat Qae QOo QsH QkK QQ Qad QBR QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YSU {F}(s:state 64 F)dir p len:=exists hp ps rs zs,YcW s hp dir ps rs zs/\ forall ad k b n,rs ad ->zs ad k b n ->YU b n p len.
Lemma Yhb5 {F}(s t:state 64 F)dir p len hp top parts records zones:YSU s dir p len ->YcW s hp dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b n,YeK s hp dir parts records zones b n ->forall a,YC b n a ->memory t a=memory s a) ->YSU t dir p len.
Proof.
intros(h&ps&rs&zs&D&Gap)Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold Yn in P,Q;rewrite Q in P;injection P as<-.
exists top,ps,(Yt6 s hp dir),zs;split.
- refine(Yp8 s t hp top dir ps ps _ zs(YMM s hp dir ps rs zs D)M Dom Byte H G(or_introl eq_refl)Tab _).
intros b n R;exact(Keep b n(YH0 s hp dir ps parts records zs zones b n Dir R)).
- intros ad k b n A;exact(Gap ad k b n(A _ _ _ D)).
Qed.
Lemma Yhb6 {F}(s:state 64 F)dir p len:YSU s dir p len ->forall h,Yn s h ->Yhb3 s h dir p len.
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
End QG4.
Module QJE.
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
Import QdB QcD Qel Qln Qab QlT QN Qat Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QNH.
Import Qnq QG4 QOo QsH QkK QQ Qfg.
  Definition Yhb7(s:S)dir:=exists hp ps rs zs,YcW s hp dir ps rs zs/\ forall w q,Yaz s w q ->forall c k,YV q c k ->forall ad j b n,rs ad ->zs ad j b n ->YU b n c k.
Lemma Yhb8(s:S)dir ws item:Yhb7 s dir ->Yaz s ws item ->forall p k,YV item p k ->forall h,Yn s h ->Yhb3 s h dir p k.
Proof.
intros(hp&ps&rs&zs&D&Gap)Live p k Seg.
apply Yhb6;exists hp,ps,rs,zs;exact(conj D(Gap ws item Live p k Seg)).
Qed.
Theorem Yhb9(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YTm mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->Yhb7 s dir.
Proof.
intros(_&ws&item&W&Data&Peer&_&_&hp&parts&records&zones&old&fresh&index&H&Dir&_&_&_&_&_&Name&_&Start&Ready&_&_&_&Floor&_&_& (_&_&Protect) &_)Keys Low Above.
exists hp,parts,records,zones;split;[exact Dir|].
intros w q Live c k Seg ad j b bytes R Z.
pose proof(YhaS s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High].
- right;pose proof(proj2(proj2 Floor)ad j b bytes R Z);lia.
- exact(proj2(proj2(Protect c k(conj Seg High)))ad j b bytes R Z).
Qed.
Lemma YhbA(s t:S)dir:Yj t=Yj s ->Yhb7 s dir ->Yhb7 t dir.
Proof.
intros E(h&ps&rs&zs&Dir&Gap).
exists h,ps,rs,zs;split;[exact(YuU s t h dir ps rs zs E Dir)|].
intros w q Live;apply(Gap w q);change(Yaz(Yj s)w q);now rewrite<-E.
Qed.
Lemma YhbB(s t:S)dir hp top parts records zones ws item:Yhb7 s dir ->Yaz s ws item ->Yaz t ws item ->YcW s hp dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b n,YeK s hp dir parts records zones b n ->forall a,YC b n a ->memory t a=memory s a) ->Yhb7 t dir.
Proof.
intros(h&ps&rs&zs&D&Gap)Before After Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold Yn in P,Q;rewrite Q in P;injection P as<-.
exists top,ps,(Yt6 s hp dir),zs;split.
- refine(Yp8 s t hp top dir ps ps _ zs(YMM s hp dir ps rs zs D)M Dom Byte H G(or_introl eq_refl)Tab _).
intros b n R;exact(Keep b n(YH0 s hp dir ps parts records zs zones b n Dir R)).
- intros w q Live c k Seg ad j b n A.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(Gap ws item Before c k Seg ad j b n(A _ _ _ D)).
Qed.
End QJE.
Module QqU.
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
Import QdB Qln Qab QN Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqT.
Import Qnq.
Import QJE Qab.
Definition YlC(s:S)dir:=YLF s dir/\Yhb7 s dir.
Lemma YhbC(s t:S)dir:Yj t=Yj s ->YlC s dir ->YlC t dir.
Proof.
intros E(L&Z);exact(conj(layout_same s t dir E L)(YhbA s t dir E Z)).
Qed.
Definition Yiv(bs buf:word 64)item:=forall p k,YV item p k ->w2n p+k<=w2n bs \/w2n buf+64<=w2n p.
Lemma YhbD(s:S)ws bs pl msg X item buf:w2n buf+64<=w2n msg+176 ->YhB s ws bs pl msg X item ->Yiv bs buf item.
Proof.
intros Low(_&_&_&_&_&_&Loc&_)p k Seg.
destruct(Loc p k Seg)as[(_&Small)|High];[now left|right;lia].
Qed.
End QqU.
Module Qc9O.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaX QaH Qas Qbs Qb2 Qab QJ.
Open Scope N_scope.
Import Qae Qbi QlT QaK Qau Qb2 QwM Qlt Qru Quj QCV QNH Qzh QqT QKR Qbou QeN.
Lemma YhbE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X(extra:word 64->N->Prop):Yj t=Yj s ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun h a b c=>Ymz X s dir packet h a b c/\forall p k,extra p k ->YcL a b c p k) ->YdZ t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun h a b c=>Ymz X t dir packet h a b c/\forall p k,extra p k ->YcL a b c p k).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) & ((origin&registry&regions&Before&Accounts&Private) &ix&Named&Width60&Live&Guard) &Protected) &IX)].
assert(Move:forall h reg rs,Ydd s h reg rs ->Ydd t h reg rs).
{ intros h reg rs G;eapply Yly;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
assert(After:Ymz X t dir packet hp parts records zones).
{ split.
- exists origin,registry,regions;split;[exact(Ypy X origin s t hp registry regions packet Frame Before)|split;[change(YjL(Yj t)hp dir registry regions X);rewrite Frame;exact Accounts|exact Private]].
- exists ix;split;[change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yq ix)));rewrite Frame;exact Named|split;[exact Width60|split;[change(YaD(Yj t)hp ix);rewrite Frame;exact Live|exact Guard]]]. }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YBY _ _ _ _ _ _) /\ _=>split;[|exact(conj After Protected)]end.
all:try match goal with|- _/\ YBY _ _ _ _ _ _=>split;[exact Packet|eapply YeZ5;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(YuU s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
Qed.
Lemma protected_frame {F}(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:Yj t=Yj s ->YTm mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->YTm mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros E(L&w&item&W&Data&Peer&Rt&Reg).
split;[exact L|exists w,item;split;[exact W|split;[exact(YQ8 s t w bs pl msg X item L E Data)|]]].
split.
- intros p k High;destruct(Peer p k High)as(A&B);split.
+intros q l J;apply(A q l);change(YvH(Yj t)sources q l)in J;rewrite E in J;exact J.
+intros h ix Pt Name R.
change(Yn(Yj t)h)in Pt.
change(FLOOKUP(globals(Yj t))(Yag false)=Some(ValWord(Yq ix)))in Name.
change(YaD(Yj t)h ix)in R;rewrite E in Pt,Name,R.
exact(B h ix Pt Name R).
- split;[exact(YvG s t bs tx msg fence first _ E Rt)|].
exact(YhbE s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X(YdL msg item)E Reg).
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
Import QaC Qsx Qcw Qb2 Qas Qfy QeN Qiy QZ QT Qag QU QbU Qg8 QAG QDA QIz Qc4l Qc4m QQ Qac Qd6 QJ Qb6X QCV Qlt Qb6u QayT QY QNh Qat Qau QG Qb77 Qc4g Qc4k QaT Qae QbC QayB Qad.
Import alignment.
Import panLang.
Open Scope N_scope.
  Local Abbreviation Yx7:= (Yh guestFn_add_storage_write).
Local Abbreviation YXm:= (Yh guestFn_remove_storage_write).
Theorem YhbF {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X(extra:word 64->N->Prop) (wanted:word 64->Prop):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>YdZ u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>Ymz X u dir packet h a b c/\ forall p l,extra p l ->YcL a b c p l)in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yx7 s -> (forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Tables s ->named_storage_index_covered s X ->YbI s msg ->Yj5 s bs tx msg owns X -> (forall h ix,Yn s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s h ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YC b n a) ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->Yca 20 X key ->Yca 32 X slot -> (exists outer,Yl s tx 32=Word outer/\YiE s outer key) ->evaluate(Yx7,s)=(Some(panSem.Return ret),t) -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) /\ (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\ (Tables t/\YbI t msg) /\Ym3 s t tx wanted.
Proof.
intros owns Tables M Base At Bound EntryTables Coverage Stable Cover Ic Wc Ad Sl Id V Shape(Fit&Q) (_&Qs)KeyOwned Run.
pose proof(Yed s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_&hp&parts0&records0&zones0&old0&fresh0&index0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_) &_) &_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeLy X origin s t hp src R packet dir key slot idx nv ret Before AI Ms Ad Sl Id V Shape Q Fit Qs Run)as(top&rows' &R' &Grow&_&_&After&_).
assert(Words:forall b n a,X b n ->YC b n a ->memory t a=memory s a)by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_&_&_&_&_&H&_);pose proof(proj2 After)as(_&_&_&_&_&P&Al&Lim).
assert(Span:w2n hp<=w2n top<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof ProofBatch0112.Qc4l.add_keys as All;apply List.forallb_forall with(x:=k)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Yx7,s)(proj1 Ms)AtKey _ _ Run). }
destruct ProofBatch0112.Qc4l.storage_add_keeps_true_index as(Checked&AtTrue).
assert(TrueName:=Yap _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split.
{ intros a b A B;unfold Yn in A,B,H,P;rewrite H in A;rewrite P in B.
injection A as<-;injection B as<-;lia. }
split;[intros[];[exact TrueName|apply Names;cbn;tauto]|].
split;[split|split].
- refine(Yex6 s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh(((other&registry&regions&Before2&AI2&Sites) &st&Named&Width60&CI) &Protect)Dir B T Group Sep.
destruct KeyOwned as(outer&SlotField&Indexed).
set(spec:=Build_record_table 32 20 24 8).
destruct(Ybq s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs&peer&ys&Eq& (_&Field) &Width&Stride).
change(Yl s tx 32=Word(Yq peer))in Field;rewrite SlotField in Field;injection Field as ->.
assert(Member:List.In peer fresh)by(rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group peer(in_or_app _ _ _(or_intror Member))))as Ready.
destruct(YeGL s hp peer key Ready Indexed)as(_&Read).
change(Yau peer=20)in Width;rewrite Width in Read.
assert(Qc:forall a,YcM key 20 a ->exists b n,parts b n/\YC b n a).
{ intros a A;destruct(Read a A)as(b&k&Seg&Cell);destruct(Sep peer(in_or_app _ _ _(or_intror Member))b k Seg)as((p&len&Known&Low&High) &_).
exists p,len;split;[exact Known|unfold YC in*;lia]. }
destruct(YexQ X initial other s t hp registry regions packet dir key slot idx nv ret parts records zones M Base At Before2 AI2 Dir Ad Sl Id V Shape Fit Q Qc Qs Sites Run)as(h&more&rs&zs&reg' &owners' &Le&Step&End&Sep' &Live&Owner).
pose proof(proj1 End)as Ph;unfold Yn in Ph,P;rewrite P in Ph;injection Ph as<-.
exists more,rs,zs;split;[exact Step|split;[exact End|split;[split;[exists other,owners',reg';auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(YhTA s t hp top parts records zones more rs zs st X CI(Coverage hp st H Named(proj1 CI))Step(proj1 Span)D Byte Words)]]]|]]].
intros p l J;exact(YZt _ _ _ _ _ _ _ _ _(Protect p l J)(Bound hp H p l J)Step).
- exact(Yewm s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(Yewl s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
Theorem YhbG {F}(initial scan s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X(extra:word 64->N->Prop) (wanted:word 64->Prop):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>YdZ u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>Ymz X u dir packet h a b c/\ forall p l,extra p l ->YcL a b c p l)in mapped initial ->reached QG.entry_call initial YbB scan ->reached YbB scan YXm s -> (forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Tables s ->named_storage_index_covered s X ->YbI s msg ->Yj5 s bs tx msg owns X -> (forall h ix,Yn s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s h ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YC b n a) ->evaluate(YXm,s)=(Some(panSem.Return ret),t) -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) /\ (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\ (Tables t/\YbI t msg) /\Ym3 s t tx wanted.
Proof.
intros owns Tables M Root At Bound EntryTables Coverage Stable Cover Ic Wc Run.
destruct(YeNA initial scan s(proj1 M)Root At)as(caller&key&slot&idx&_&_&_&Ad&Sl&Id&_).
pose proof(Yed s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_&hp&parts0&records0&zones0&old0&fresh0&index0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_) &_) &_).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Ms.
destruct(YeLp X origin s t hp src R packet dir key slot idx ret Before AI Ms Ad Sl Id Run)as(After&_).
assert(Words:forall b n a,X b n ->YC b n a ->memory t a=memory s a)by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_&_&_&_&_&H&_);pose proof(proj2 After)as(_&_&_&_&_&P&Al&Lim).
assert(Span:w2n hp<=w2n hp<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof ProofBatch0112.Qc4m.removal_keys as All;apply List.forallb_forall with(x:=k)in All;[|cbn[List.In]in In|- *;clear -In;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(YXm,s)(proj1 Ms)AtKey _ _ Run). }
destruct ProofBatch0112.Qc4m.storage_remove_keeps_true_index as(Checked&AtTrue).
assert(TrueName:=Yap _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split.
{ intros a b A B;unfold Yn in A,B,H,P;rewrite H in A;rewrite P in B.
injection A as<-;injection B as<-;lia. }
split;[intros[];[exact TrueName|apply Names;cbn;tauto]|].
split;[split|split].
- refine(Yex6 s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh(((other&registry&regions&Before2&AI2&Sites) &st&Named&Width60&CI) &Protect)Dir B T Group Sep.
destruct(YhT8 X other s t hp registry regions packet dir parts records zones key slot idx ret Before2 AI2 Sites Dir Ms Ad Sl Id(Names(strlit "bal_accounts")ltac:(cbn;tauto))Run)as(End&Live&Owner).
exists parts,records,zones;split;[apply Y5w|split;[exact End|split;[split;[exists other,registry,regions;auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(YhTA s t hp hp parts records zones parts records zones st X CI(Coverage hp st H Named(proj1 CI)) (Y5w _ _ _ _) (N.le_refl _)D Byte Words)]]]|exact Protect]]].
- exact(Yewm s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(Yewl s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
End Qc9P.
Module Qc9Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QqT Qzh Qb2 Qas QeN QbU QzW QCV Qlt QaQ Qau Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QNH QeP QVG Q0d QcA Qxk QlP QaK.
Lemma YhbH {F}(s t:state 64 F)bs tx msg fence first buf arr owns X extra:Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns ->Y7 s bs tx msg fence first extra ->Ydg s bs tx buf arr msg owns X -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t ->Y7 t bs tx msg fence first extra.
Proof.
intros R T Ex(_&_&_&_&Cover)Grow D B Keep.
pose proof R as(h&_&_&_&H&_&_&_&_&_&_&_&Bs&Ts&_).
destruct T as(p&_&_&_&P&A&Cap&_&_&_&_&_&Bt&Tt&_).
pose proof(YId s bs tx msg fence first owns(fun _ _=>False)extra(Yey s bs tx msg fence first(fun p k=>owns p k \/False)_ R ltac:(intros u k[J|[]];exact J))Ex)as Joint.
destruct(YAr s bs tx msg fence first h _ Joint H)as(os&fs&ws&Bl&Tr&Warm&Gr&Recover).
refine(Yey t bs tx msg fence first extra _(Recover t p P A(conj(Grow _ _ H P)Cap) (eq_trans Bt(eq_sym Bs))(eq_trans Tt(eq_sym Ts))D B _) (fun _ _ J=>or_intror(or_intror J))).
intros a C.
assert(G:Ydd s h owns(List.app(List.app os fs)ws)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Rd&Sep).
split;[exact Rd|intros u k b n J;exact(Sep u k b n(or_introl J))]. }
destruct(Cover h os fs ws H Bl Tr Warm G a C)as(b&l&J&Within);exact(Keep b l a J Within).
Qed.
Lemma YhbI {F}(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u extra=>YdZ u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in YTm mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->YkN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydg s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) -> (forall extra:word 64->N->Prop,(forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s(fun h a b c=>Ymz X s dir packet h a b c/\ forall p k,extra p k ->YcL a b c p k) ->Reg t(fun h a b c=>Ymz X t dir packet h a b c/\ forall p k,extra p k ->YcL a b c p k)) ->YTm mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Reg(L&w&item&W&Data&Peer&Rt&C) (Initial&Cov&_)Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,Yn s h ->forall p l,YdL msg item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yn in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
split;[exact L|exists w,item;split;[exact W|split]].
- exact(Yh1j s t w bs pl msg tx buf arr owns X item Order L D B Keep Work Data).
- split;[|exact(conj(YhbH s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)Rt Work Grow D B Keep)Next)].
destruct Initial as(_&hp&parts&records&zones&old&fresh&ix&H&_&_&_&_&_&_&Nm&_&_&Ready&_&_&_&_&_&_& (_&_&st&Nx&_&Rst&_) &_).
intros p k High;destruct(Peer p k High)as(Away&Accounts);split.
+intros q l[I|(top&r&P&N0&R&S)];[exact(Away q l(or_introl I))|].
rewrite Name,Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YG8 s t hp top st r(YaQ s hp st Rst)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;apply Away;right;exists hp,st;auto.
+intros top r P N0 R;rewrite Name,Nm in N0;injection N0 as Eq.
destruct Work as(_&_&_&Index&_).
assert(r=ix)by(apply(YG8 s t hp top ix r(YaQ s hp ix Ready)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(Accounts hp ix H Nm Ready).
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
Import panLang.
Import QaC Qzh QNH Qc9Q Qb2 Qas QeN QbU QzW QCV Qlt Qxk QlP Qae.
Open Scope N_scope.
Definition YhbJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=forall mid sources,YTm mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->YTm mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Lemma YhbK {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u(extra:word 64->N->Prop)=>YdZ u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>Ymz X u dir packet h a b c/\ forall p k,extra p k ->YcL a b c p k)in YkN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydg s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t -> (forall extra:word 64->N->Prop,(forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s extra -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) /\ (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\ Reg t extra) ->YhbJ s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources Payload.
pose proof Payload as(_&ws&item&_&_&_&Rt&C).
assert(Bounds:forall h,Yn s h ->forall p l,YdL msg item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yn in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow&Name&_).
exact(YhbI mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources Payload Loop Work Order Grow D B Kept Name(fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End Qc9R.
Module Qc9S.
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
Import QaC Qc9P Qc9R Qb2 Qas Qkn Qay8 Qfy QZ QT Qag QU QbU Qg8 QAG Qb6W QIz Qc4l Qc4m Qc4n QzW QboU QQ Qd6 Qaf QJ Qab QeX QayT QY QN QG Qxk Qay9 QayN QlP Qc4o Qbpx Qc4q Qc4p Qxc Qc4r QiD.
Import alignment.
Import panLang.
Open Scope N_scope.
Theorem YhbL {F}(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydg u bs tx buf arr msg owns X/\Carry X u) /\YbI u msg) /\Ym3 baseline u tx wanted/\Ykb scan u tx in(forall X u v,Yj v=Yj u ->Carry X u ->Carry X v) -> (forall X u v,memaddrs v=memaddrs u ->be v=be u ->Ycd X u v ->Tables X u ->Tables X v ->Ydg u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->YhbJ u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbB scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yfh owns lo bs arr buf a) -> (forall inner x s X key slot,reached YbB scan YgE inner ->Inv inner ->reached YgE inner Yhj x ->Inv x ->reached Yhj x(Yh guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Ydg s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Yca 32 X slot) -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbB scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->YnK s tx a) ->Inv t) ->evaluate(YbB,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(Y5N u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yx6 u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YnT u v msg E Sep).
- exact(conj(Yvc baseline u v tx wanted Obs(YFb u v tx wanted E))(YEJ scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yj(Yj u)=Yj u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached YbB scan YgE inner ->Inv(Yj inner) ->YGQ YgE inner Inv YgE).
{ intros inner Inner StartInner.
destruct(Frames(Yj inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh2v initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(YhTK inner Inv(YJ _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yj s)s(eq_sym(Id s))Pin)as Live.
unfold YuJ,YeLq in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh2u scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct QayN.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhTH initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qay9.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YeN4 initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhTI initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhTF s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yl s tx 32=Word outer/\YiE s outer key)by(exists outer;auto).
destruct(YhTD initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc4l.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YhbJ s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YhbK s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(YhbF initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(reached_trans _ _ _ _ _ _ Root R)Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvc baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YJB scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhTE initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc4m.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YhbJ s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YhbK s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(YhbG initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvc baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YJB scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yj last)last(eq_sym(Id last))).
exact(YhTG initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.
End Qc9S.
Module Qc9T.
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
Import Qbl Qas Qfy QZ Qaa Qg2 QeG QJ Qcy QNh QaQ Qat Qau QlP QaT Qae QbC Qfk QcN.
Open Scope N_scope.
Import alignment.
Import panLang.
Lemma YhbM {F}(s t:state 64 F)bs tx msg fence first owns X:Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns ->Yj5 s bs tx msg owns X ->Ycd X s t ->memaddrs t=memaddrs s ->be t=be s ->YcO s bs ->YcO t bs.
Proof.
intros(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&Block&Tx&Warm&Group&_) (top&os2&fs2&ws2&Top&_&_&_&_&_&_&_&_&_&Block2&_&_&Group2&_)Cover Keep Dom Byte R.
assert(Frame:forall a,YiJ bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Tx Warm Group a C)as(p&k&A&S);exact(Keep p k a A S). }
destruct R as(h&item&P0& (D&Cell) &R&W).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ _ Block In)as(pre&q&post&ListEq&Sq&_).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready&Apart).
assert(E:item=q).
{ apply(Ya9 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaJ record_offset]in Q;congruence. }
subst item.
assert(Slot:Yl t bs 72=Word(Yq q)).
{ unfold Yl;rewrite Frame;[exact Cell|left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(Rt:YaS t hp q).
{ apply(YeU s t hp q R Dom Byte).
intros b len x Seg C;apply Frame;right;right;right;exists q,b,len;auto. }
destruct(Ybq t bs _ _ _ Block2 In)as(xs&q2&ys&Eq& (_&V) &_).
assert(J:List.In q2((os2++fs2)++ws2))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group2 q2 J))as Ready2.
assert(q=q2)by(apply(Ya9 t hp top q q2(proj1 Rt)Ready2);cbn[YaJ record_offset]in V;congruence).
subst q2;exists top,q;split;[exact Top|split;[split;[now rewrite Dom|exact Slot]|exact(conj(conj Ready2(proj2 Rt))W)]].
Qed.
End Qc9T.
Module Qc9U.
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
Import QaC QUy QHd Qc9O QNH Qc9S Qc4a Qas QCK Qfy QT QU QbU Qaa QKb Qg8 QAG Qc4b QzW QboU QQ QnO Qc57 QJ Qlt QN Qat QG Qc5T Qay Qxk Qc4t QAd QvH QtF Qxc Qc5A QuB.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Qc9T Qg2.
Theorem YhbN(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N):let Carry:=fun X u=>YhG u hp sources X/\YlX u bs bo buf(Yde sources) /\YXC u bs tx sources/\(YbG scan msg ->Ymp u msg) /\YTm scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcO bentry bs ->YcO u bs) /\(Yow bentry bs bo arr tx buf wlo u/\(forall a,YC tx 72 a ->memory u a=memory bentry a))in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydg u bs tx buf arr msg owns X/\Carry X u) /\YbI u msg) /\Ym3 baseline u tx wanted/\Ykb scan u tx in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbB scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yfh owns lo bs arr buf a) ->Yh5 scan tx hp outer sources ->88<=w2n(YD bs) ->w2n bo+88<=w2n arr -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbB scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->YnK s tx a) ->Inv t) ->evaluate(YbB,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(YhbL initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R&P&St&Hdr&Payload&Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YUX u v hp sources X E R)|split;[exact(YX1 u v bs bo buf _ E P)|split;[exact(YhUF u v bs tx sources E St)|]]].
split;[intro Seed;exact(Yh4E u v msg E(Hdr Seed))|split;[exact(protected_frame scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources E Payload)|split;[intro I;exact(Yoa u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YN4 u v bs tx buf arr E Q)|split;[exact(YqJ u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P&St&Hdr&Payload&Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgHb u v hp sources X R D B W)|split].
+refine(YhT3 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+split;[exact(YhUE u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)|].
split;[intro Seed;exact(Yh4H u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(Effect scan sources Payload)|]].
split;[intro I;exact(YhbM u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhTf u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yed u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yezl u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhTe u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yed u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YC in G.
rewrite(W _ _ y Prefix ltac:(unfold YC;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YC;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YC;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhTO initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
End Qc9U.
Module Qc9V.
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
Import QaC Qbl Qb2 QzR QeD Qas QZ QT QU Qboa QbU Qan Qaa Qg2 Qg8 Qbos Qbou QboU QKV QasG Qai QbG QJ Qcy QCV Qfr Qlt QY QNh QaQ QQF Qat Qau QG Qxk QlP Qbon QaT Qae QbC.
Open Scope N_scope.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
  Theorem YhbO input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X scope:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YdZ en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ymz X en dir packet) ->Ydg en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybw=Some(ValWord buf) ->YbI en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YC b n a) -> (forall h,Yn en h ->w2n bo+72<=w2n h) -> (forall hp st,Yn en hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yq st)) ->YaD en hp st ->w2n bs<=w2n(Yq st)) ->Ys4 en bs -> (forall h st,Yn en h ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yq st)) ->YaD en h st ->forall b len,YV st b len ->X b len) -> (forall addr,Ya en(strlit "addr")addr ->YnK en tx addr) ->YUQ start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Y7 t bs tx msg fence first owns ->YcO en bs ->YcO t bs.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Sites Run Cut End Index.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YW7 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,YGm bs r b n ->YU b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(Yed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybq en bs _ _ YaJ Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yl en bs 72=Word(Yq q))in Field.
assert(q=r)by(apply(Ya9 en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold YbC;cbn[builder_base YqX];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YU in*;lia. }
pose proof(Yed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Index as(h0&old&Ph& (_&Field) &Link&_).
unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
assert(old=r)by(apply(Ya9 en hp hp old r(proj1 Link)(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence).
subst old.
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en(YTS true)g ->Ya g(strlit "addr")addr ->Tables g ->YbI g msg ->YnK g tx addr ->evaluate(YTS true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(Yh02 input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Suffix u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(Yh1 true)pre ->Tables pre ->Yn pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YU b n buf 64) /\YBn pre h buf Z/\Y7 pre bs tx msg fence first owns/\Yj5 pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z&B&Diff0&LiveZ&C&Rest);exists Z;exact(conj B(conj Diff0(conj LiveZ(conj(proj1 Tb)C)))). }
specialize(Room hp H).
destruct(Yh0R input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret D Sys At U Pair Ret Link RowLow Room ltac:(lia)H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia)SepBuf CacheSites ltac:(lia)ltac:(lia)ltac:(lia)Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)as(h&q&P&_&_&Eq&Loc&Lq&Rq&Choice).
pose proof(proj1(proj2 Rq))as Slot.
exists h,q;split;[exact P|split;[exact Slot|split;[exact Lq|]]].
destruct End as(h2&os2&fs2&ws2&H2&_&_&_&_&_&_&_&_&_&Block&_&_&GroupT&_).
destruct(Ybq t bs _ _ YaJ Block ltac:(apply in_or_app;right;left;reflexivity))as(xs&q2&ys&E& (_&V) &Width&_).
assert(J:List.In q2((os2++fs2)++ws2))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=q2)by(apply(Ya9 t h h2 q q2(proj1 Lq)(proj1(proj1 GroupT q2 J)));pose proof(proj2 Slot);cbn[YaJ record_offset]in V;congruence).
subst q2;exact Width.
Qed.
End Qc9V.
Module Qc9W.
Import Qb7X QU QHd QUy QnO Qas2 QboU QCK Qxc Qt8 Qah QeD Qaw Qai QzW.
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
Import Qay QZ Qan.
Open Scope N_scope.
Import alignment.
Import QcA Qcy Qau Qbh QbG Qat Qfw Qae QaK QaC QaT Qa8 QU QY QQ QN QT Qaf QJ QZ QaP Qb2 Qit QdB Qbl Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QU Qaa Qit QQ QbG Qab QJ QaK QN Qat Qae.
Open Scope N_scope.
Import Qbh Qbl Qa8 QlP QG.
Import QbU QaC ProtectedGlobal Qaa QAG Qg8.
Import panLang.
Import QaP QG Qlt QAG Qg8 Qfy Qas Qxk Qbou QaV Qb7X.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QtF QvH Qlt.
  Import Qc56 Qc58 Qc5A Qc59 QKb QuB Qay QlP Qbot QAd QayE Qbos Qhj Qqv Qboq.
  Import Qc5T Qc5U Qc9U QNH Qc9V Qg2.
Theorem YhbP input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YbB scan ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydg u bs tx buf arr msg owns X/\YhG u hp0 sources X/\YlX u bs bo buf(Yde sources) /\YXC u bs tx sources/\(YbG scan msg ->Ymp u msg) /\YTm scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcO bentry bs ->YcO u bs) /\(Yow bentry bs bo arr tx buf wlo u/\(forall a,YC tx 72 a ->memory u a=memory bentry a))) /\YbI u msg) /\Ym3 baseline u tx wanted/\Ykb scan u tx in FLOOKUP(globals sys)Ybw=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfh owns lo bs arr buf a) ->Yh5 scan tx hp0 outer sources ->88<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YD bs) -> (forall s X,reached YbB scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Ydg s bs tx buf arr msg owns X ->YTm scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybw=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnK s tx addr) ->YUQ start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvH s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(Yg3 s t X)t ->Ydg t bs tx buf arr msg owns(Yg3 s t X) ->YhG t hp0 sources(Yg3 s t X) ->YTm scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Yg3 s t X)sources) ->evaluate(YbB,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(YhbN start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G&St&Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)Ybw=Some(ValWord buf))by(rewrite(YSj sys s _(YJ _ _(proj1 M)_ _ Sys)(reached_trans _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yn s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(Yed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbC;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold YbC;cbn[builder_base YqX];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh0e s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YD bs/\len=Ydl(YD bs)arr).
set(extra:=fun b len=>(Yde sources b len \/YSh bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaV s bs)(block_rows++[YaJ])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybi s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaD s hu r).
{ pose proof(proj2(Yed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yn in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(YhY s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yn s hp ->Ypr s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) ->Yau ix=60 ->YaD s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yav extra r/\Yav extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yn in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya9 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yl s bs 72=Word(Yq r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Ydl;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Ydl;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(ready_segments_above s hu ix Ready c w Sg)as Up;left;unfold Ydl;lia. }
destruct(Yh0g input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YvH s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgHc s t hp0 sources X(Yg3 s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh0V t bs bo buf extra(Yde sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh0c s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YD bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YC,Ydl;lia. }
assert(WyT:forall y:word 64,YC(YD bs)(w2n bo-w2n(YD bs))y ->wlo<=w2n y ->w2n(YD bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YC in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YC;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YC tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Ycd(YSh bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YW7 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yg3 s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaV t bs)block_rows os0).
{ apply(Y6z s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh0a);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybi t hpt r).
{ intros r I;apply(Yh0b s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:Ye7 t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YtE t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya9 t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl t bs 72=Word(Yq r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(StT:YXC t bs tx sources).
{ refine(YhUD s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:YbG scan msg ->Ymp t msg).
{ intro Seed.
refine(Yh1Y s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh4G s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcO bentry bs ->YcO t bs).
{ intro InitialIndex.
pose proof(YhbO input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YvH s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(Yg3 s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj StT(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(Yvc baseline s t tx wanted Obs Observed)(YJB scan s t _ _ tx Snap E Outer))).
Qed.
End Qc9W.
