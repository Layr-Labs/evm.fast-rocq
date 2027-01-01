From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0037 ProofBatch0003 ProofBatch0002 ProofBatch0006 ProofBatch0010 ProofBatch0023 ProofBatch0007 ProofBatch0022 ProofBatch0045 ProofBatch0032 ProofBatch0012 ProofBatch0001 ProofBatch0046 ProofBatch0018 ProofBatch0055 ProofBatch0021 ProofBatch0014 ProofBatch0036 ProofBatch0025 ProofBatch0013 ProofBatch0054 ProofBatch0024 ProofBatch0043 ProofBatch0011 ProofBatch0057 ProofBatch0058 ProofBatch0047 ProofBatch0084 ProofBatch0062 ProofBatch0063 ProofBatch0077 ProofBatch0056 ProofBatch0082 ProofBatch0066 ProofBatch0081 ProofBatch0067 ProofBatch0078 ProofBatch0029 ProofBatch0035 ProofBatch0008 ProofBatch0026 ProofBatch0039 ProofBatch0034 ProofBatch0061 ProofBatch0040 ProofBatch0005 ProofBatch0009 ProofBatch0073 ProofBatch0041 ProofBatch0038 ProofBatch0074 ProofBatch0079 ProofBatch0044 ProofBatch0051 ProofBatch0083 ProofBatch0076 ProofBatch0059 ProofBatch0064 ProofBatch0080 ProofBatch0028 ProofBatch0070 ProofBatch0053 ProofBatch0049 ProofBatch0052 ProofBatch0042 ProofBatch0050 ProofBatch0020 ProofBatch0071 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0065 ProofBatch0072 ProofBatch0060 ProofBatch0069 ProofBatch0027 ProofBatch0068 ProofBatch0019 ProofBatch0075.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.
From Galette.cakeml.semantics Require ast.
Module QbFQ.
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
Import QT QN Qam QaY QU QQ QZ Qap Qa2 Qpy Qa7 QaZ Qm9 Qa1 QaA QJ Qlk Qtj QaM Qaj QmC Qbr Qbb Qak.
Import alignment.
Import Qaf Qac QY Qar Qbv Qco Qah Qaa Qg5 QjY QbQ QG QbP QJ.
Import SourceSemantics Parameters.
Import Quk.
Import Qa4 Qc8 Qlr Qct Qbk Qag ProtectedGlobal Qat Qa9.
Import QbD QUA QiX Qq8 Qab Qaj QbE9 Qey Qbu Qco Qqk Qap Qg5 Quw Qbb.
Open Scope N_scope.
  Import QaY Qpy QaZ Qm9 Qa1 QaA Qlk Qtj QaM QmC Qbv Qco QjY Qq8 QiX QwM Qey Qbb Quw Qg5.
Import QT QN QU Qcf Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ Qag ProtectedGlobal QY.
Import Qam QZ Qaa Qak QbK Qaq Qbk QaV Qac QbQ Qes QbP QdX Qcu Qct QEJ Qbr QuV Qa7 QEx Qwd Qhh Qvj Qb1 QwK Qkz Qa2 Qbu Qea QPT Qgp Qj5 Qai Qbp QG Qaf QaP Qah Qar Qa3 QDP QCG QbJ QkN QSx Qkj Qnk Q0R QGD Qc8 Qk1 QRZ Qk0 QcS Qqa QmR Qav QnH Qaj Qeh QdI.
Local Opaque Yi guestAst evaluate dispatcher.
Local Example child_start_cap_k:excludes_site YFp neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\YrL(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YfXd {F}(start s t:state 64 F)ev rec tail root stack ret:mapped s ->YaE s ev rec ->nested_frames root stack((ev,rec)::tail) ->spill_chain s ev rec((ev,rec)::tail) ->launch_chain start s root rec stack ->parked_banks(memory s)tail=true -> (forall a,YeuJ ev a \/YPS ev rec a ->forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->memory z a=memory en a) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yeu s t ev rec/\YaE t ev rec/\spill_chain t ev rec((ev,rec)::tail) /\ launch_chain start t root rec stack/\parked_banks(memory t)tail=true.
Proof.
intros M(Head&Bank&Record)Nest Spill Launch Banks Protect Run.
pose proof Head as(E&Cur&Empty&Placed);unfold YF in E.
destruct(YaK _ _ _ Nest)as((Fr&Gap&Rest) &_).
assert(Keep:forall a,YeuJ ev a \/YPS ev rec a ->memory t a=memory s a).
{ intros a A;assert(Away:Yfq ev rec a).
{ destruct A as[Field|(Watched&Done)];[exact(proj1(YeuK ev rec a Fr Gap Field))|].
split;[|exact Done];intros i I;apply YWr;[exact(YdzQ ev rec a Gap Watched)| |].
- destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;intuition lia. }
exact(proj2(Y4x s t ev rec a ret M Empty E Cur Fr Gap Away(Protect a A)Run)). }
assert(Obs:Yeu s t ev rec)by(intros a O;exact(Keep a(or_intror O))).
assert(Fields:YfA5 s t ev)by(intros a O;exact(Keep a(or_introl O))).
pose proof Placed as(base&height&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&_).
destruct Bank as(b&n&old&B&Cap&Old&Bound&Side);rewrite Top in Old;injection Old as<-.
destruct child_start_cap_k as(Ex&Live&CapSafe).
assert(Init:YeK(w2n rec)(globals s))by(exists fp,top;auto).
destruct(Y2Q _ s t _ _(proj1 M)Ex Live CapSafe Init Run Logic.I)as(f&sp&Fptr&Sp&Range).
pose proof Fptr as Fpost;change(FLOOKUP(globals t)Y1x=Some(ValWord f))in Fptr;rewrite(Yb6h(Yh guestFn_frame_start)s t _(proj1 M)eq_refl Run)in Fptr;unfold Y1x in Fptr;rewrite Fp in Fptr;injection Fptr as<-.
assert(Next:Ya9 t ev rec).
{ split;[unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yh guestFn_frame_start,s)(proj1 M)eq_refl _ _ Run);exact E|split].
- rewrite(Yao _ _(proj2 active_writer_table)(Yh guestFn_frame_start,s)(proj1 M)eq_refl _ _ Run);exact Cur.
- split;[exact(Yuv _ s t _ _ Empty Run)|].
apply(YfA2 s t ev Placed Fields);exists fp,sp;intuition lia. }
assert(NewBank:Yv8 t ev rec).
{ exists b,n,sp;assert(W:forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i)by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia. }
destruct(YZa start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Obs)as(S&L).
assert(R:Y5l t).
{ destruct Record as(c&r&A&C&_&Low&_&Valid).
unfold YF in A;rewrite E in A;injection A as<-;rewrite Cur in C;injection C as<-.
exists ev,rec;split;[exact(proj1 Next)|split;[exact(proj1(proj2 Next))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Cell:forall i,i<64 ->i<>32 ->Yl t rec i=Yl s rec i).
{ intros i Small Skip;apply Obs,(Y9t ev rec rec i Gap(or_introl eq_refl)Small Skip). }
destruct Valid as[Tag|Safe];[left;now rewrite Cell by lia|right].
change(Y2n(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !Cell by lia. }
split;[exact Obs|split;[exact(conj Next(conj NewBank R))|split;[exact S|split;[exact L|]]]].
rewrite(YfEb s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia.
Qed.
Import QT QN QU Qcf Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ Qag ProtectedGlobal QY.
Import Qam QZ Qaa Qak QbK Qaq Qbk QaV Qac QbQ Qaj Qes QbP QdX Qcu Qct QEJ Qbr QuV Qa7 QEx Qwd Qhh Qvj Qb1 QwK Qkz Qa2 Qbu Qea QPT Qgp Qj5 Qai Qbp QG Qaf QaP Qah Qar Qa3 QDP QCG QbJ QkN QSx Qkj Qnk Q0R QGD Qc8 QbBo QSl Qhw QaI QbF.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YfXe {F}(start s entry:state 64 F)lower root stack child rec parent prev tail kind msg:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower<=clock entry<=clock s ->kind<>n2w 0 ->Ya9 s child rec ->Yv8 s child rec ->nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) ->spill_chain s parent prev((parent,prev)::tail) ->launch_chain start s root prev stack ->parked_banks(memory s)((parent,prev)::tail)=true ->globals entry=globals s ->Yju entry rec parent prev kind msg ->YbMV start entry rec -> (forall a,~YIJ rec a ->memory entry a=memory s a) ->YaE entry child rec/\nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) /\ spill_chain entry child rec((child,rec)::(parent,prev)::tail) /\launch_chain start entry root rec(rec::stack) /\ parked_banks(memory entry)((parent,prev)::tail)=true.
Proof.
intros M Addr U P(Cut&Time)NZ(Ev&R&Empty&Placed)Bank Nest Parent Past Park G Link New Keep.
inversion Nest as[|? ? ? ? ? ? ? Older Fr Below Gap];subst.
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory s a).
{ intros a A;apply Keep;intros(i&I& ->);rewrite Yq in A by(pose proof(w2n_lt child);lia);lia. }
assert(Fields:forall i,List.In i[8;16;232] ->Yl entry child i=Yl s child i).
{ intros i I;apply Above;exact(proj2(YeuK child rec _ Fr Gap(ex_intro _ i(conj I eq_refl)))). }
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
assert(Stack:Yhs entry child).
{ exists b,h,c,fp,top;rewrite !Fields by(cbn;auto);rewrite G;auto 12. }
destruct Bank as(base&cap&top' &B' &C' &T&Le&Side).
assert(Bank:Yv8 entry child rec).
{ exists base,cap,top';rewrite !Fields by(cbn;auto);rewrite G;auto. }
assert(Low:scratchStart<=w2n rec)by(rewrite Top in T;injection T as<-;lia).
assert(E:YF entry child)by(unfold YF in*;now rewrite G).
assert(Cur:FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite G).
assert(Live:YaE entry child rec).
{ split;[unfold Ya9,empty_word in*;rewrite G;auto|split;[exact Bank|]].
exists child,rec;split;[exact E|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|right]]]]].
exact(YfEk start entry lower rec M Addr U P Cut New). }
destruct(YaK _ _ _ Older)as((_&Pgap&_) &_).
assert(Obs:Yeu s entry parent prev).
{ intros a([ (i&I& ->) |Hi] &_);apply Above;[rewrite Yq by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(YZa start s entry root stack parent prev tail Older Parent Past Time Obs)as(Chain&Launch).
split;[exact Live|split;[exact Nest|split]].
- exact(spill_child entry child rec parent prev kind msg _ NZ Link Chain).
- split;[destruct Link as(_&Prev&K&_);exact(launch_child start entry root rec prev kind stack Prev K NZ New Launch)|].
rewrite(YfEd s entry root stack parent prev tail(w2n child)Older ltac:(lia)Above);exact Park.
Qed.
Theorem YfXf {F}(start s t:state 64 F)lower root stack child rec parent prev tail kind msg sp fp ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start YnP s ->lower<=clock t ->kind<>n2w 0 ->Ya9 s child rec ->Yv8 s child rec ->nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) ->spill_chain s child rec((child,rec)::(parent,prev)::tail) ->launch_chain start s root prev stack ->parked_banks(memory s)((parent,prev)::tail)=true ->Yju s rec parent prev kind msg ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->Yiz s(strlit "csnap"::YfL) ->YbMR start s sp fp ->evaluate(YnP,s)=(Some(panSem.Return ret),t) ->exists entry final out,reached QG.entry_call start(Yh guestFn_frame_start)entry/\ YF entry child/\clock t<=clock final/\evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final/\(forall a,~YIJ rec a ->memory entry a=memory s a) /\ YaE entry child rec/\nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) /\ spill_chain entry child rec((child,rec)::(parent,prev)::tail) /\launch_chain start entry root rec(rec::stack) /\ parked_banks(memory entry)((parent,prev)::tail)=true.
Proof.
intros M Addr U P Path Cut NZ Stack Bank Nest Spill Past Park Link Smark Fmark Args Pair Run.
pose proof(path_mapped _ _ _ _ M Path)as Ms;pose proof Stack as(Ev&Cur&_).
destruct(YfEm QG.entry_call start s t rec parent prev kind msg sp fp ret Path Ms Cur Link Smark Fmark Args Pair Run)as(en&fin&out&Site&_&After&Time&G&Head&New&Keep&Body&Last).
destruct Link as(Parent&Prev&Kind&_).
assert(Anc:spill_chain s parent prev((parent,prev)::tail)).
{ inversion Spill;subst;unfold Yju in*;repeat match goal with H:_/\ _|- _=>destruct H end;repeat match goal with H: ?x=Word ?a,K:?x=Word ?b|- _=>first[constr_eq a b;fail 1|rewrite H in K;injection K as<-]end;assumption. }
exists en,fin,out;split;[exact Site|split;[unfold YF in*;now rewrite G|split;[exact After|split;[exact Body|split;[exact Last|split;[exact Keep|]]]]]].
exact(YfXe start s en lower root stack child rec parent prev tail kind msg M Addr U P ltac:(lia)NZ Stack Bank Nest Anc Past Park G Head New Keep).
Qed.
Import Qk1 Qvj.
  Import Qbv QCG Qar QcS Qes QuV Qap Qaa QZ Qa2 Qab.
Import QDP Qqk QjY Qg5 Qlr Qo2 Qbu Qct Qa4 Qc8 QaQ QT QQ QN Qa7 QbQ Qkz QEJ Qea Qbr QjK QaG QJ ProtectedGlobal QU Qco QbP.
Local Opaque evaluate Yi.
  Theorem YfXg {F}(start s t:state 64 F)root stack parent prev tail kind msg ret:mapped s ->YZ s ->Ya9 s parent prev ->Yv8 s parent prev ->Yjb s parent ->nested_frames root stack((parent,prev)::tail) ->spill_chain s parent prev((parent,prev)::tail) ->launch_chain start s root prev stack ->parked_banks(memory s)tail=true ->kind<>n2w 0 ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->w2n msg+176<=dimword 64 ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\Ya9 t child rec/\Yv8 t child rec/\ nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) /\ spill_chain t child rec((child,rec)::(parent,prev)::tail) /\launch_chain start t root prev stack/\ parked_banks(memory t)((parent,prev)::tail)=true/\Yju t rec parent prev kind msg/\ (forall a,w2n msg<=w2n a ->memory t a=memory s a) /\Yl t child 112=panSem.Word msg/\w2n child+280<=w2n msg.
Proof.
intros M A(Ev&R&Empty&Placed)Bank Fits Nest Spill Launch Old NZ K Msg Where Room Run.
pose proof Bank as(base&cap&top&_&_&Top&Below&Side).
pose proof A as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
rewrite Sp in Top;injection Top as<-.
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by(rewrite Sp in Where;injection Where as Eq;right;rewrite Eq;lia).
pose proof(YH7 s t parent msg fp sp _ ret M Ev Msg Fp Sp Order Sep Room(Ybx s msg 120)Run)as Len.
set(Cont:=ex_intro _ prev R:Yrz s).
destruct(YVJ s t parent kind msg fp sp _ _ _ ret M Ev Cont K Msg Fp Sp Order Sep Room(Ybx s msg 120)Len(Ybx s msg 40)(Ybx s msg 48)Run)as(child&Keep&Ret&Et&Cut&C112&_);specialize(Keep Empty).
assert(SpM:sp=msg)by(rewrite Sp in Where;injection Where as E0;exact E0).
assert(KeepM:forall a,w2n msg<=w2n a ->memory t a=memory s a)by(intros a Aa;apply Keep;rewrite SpM;exact Aa).
assert(CutM:w2n child+280<=w2n msg)by(rewrite<-SpM;exact Cut).
destruct(YdxX s t root stack parent prev tail kind msg sp ret M A Ev R K Msg Sp Below Nest Run)as(c&rec&Rt&E&Cur&Young);rewrite Ret in Rt;injection Rt as<-.
destruct(YV4 s t parent kind msg fp sp _ ret M Empty Ev Cont K Msg Fp Sp Order Sep Room(Ybx s msg 120)Len Run(YIz s t _ M A Run Logic.I))as(c&r&Rt&_&Ct&Lo&Gap&Stack&_).
rewrite Ret in Rt;injection Rt as<-;rewrite Cur in Ct;injection Ct as<-.
destruct(Ydff s t parent kind msg fp sp _ ret M Empty Ev Cont K Msg Fp Sp Order Sep Room(Ybx s msg 120)Len Run)as(c&r&Rt&Ct&ChildBank);rewrite Ret in Rt;injection Rt as<-;rewrite Cur in Ct;injection Ct as<-.
destruct(Y5o s t parent prev kind msg ret(proj1 M)Ev R K Msg Run)as(c&r&Rt&_&Ct&Link).
rewrite Ret in Rt;injection Rt as<-;rewrite Cur in Ct;injection Ct as<-.
destruct(YaK _ _ _ Nest)as(Geo&Root&Older).
pose proof(YbUa _ _ _ _ Geo Below)as Above.
assert(OldSpill:spill_chain t parent prev((parent,prev)::tail)).
{ refine(Yay4 s t parent prev _ _ Spill _ Keep);intros f I;exact(proj2(Above f I)). }
assert(Past:launch_chain start t root prev stack).
{ apply(YbMj start s t root prev stack Launch(evaluate_clock _ _ _ _ Run)).
assert(Cell:forall r off,YcNL parent prev r ->off<64 ->w2n sp<=w2n(r+n2w off)%w).
{ intros r i[->|(Hi&Fit)]Small;destruct Geo as(_&G&_);rewrite Yq by(pose proof(w2n_lt parent);lia);lia. }
split;[apply Keep,Cell;[exact Root|lia]|intros r I i J;apply Keep,Cell;[exact(Older r I)|cbn[List.In]in J;intuition lia]]. }
assert(Parked:parked_banks(memory t)((parent,prev)::tail)=true).
{ destruct Geo as(_&G&_);rewrite(YfEd s t root stack parent prev tail(w2n sp)Nest ltac:(lia)Keep).
cbn[parked_banks];rewrite(YfEc s root stack parent prev tail Nest Placed Bank Fits),Old;reflexivity. }
exists child,rec;split;[exact Ret|split].
- exact(conj Et(conj Cur(conj(Yuv _ s t _ _ Empty Run)Stack))).
- exact(conj ChildBank(conj Young(conj(spill_child t child rec parent prev kind msg _ NZ Link OldSpill)(conj Past(conj Parked(conj Link(conj KeepM(conj C112 CutM)))))))).
Qed.
Import QT QN QU Qcf Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ Qag ProtectedGlobal QY.
Import Qam QZ Qak QbK Qaq Qbk QaV Qac QbQ Qes QbP QdX Qcu Qct QEJ Qbr QuV Qa7 QEx Qwd Qhh Qvj Qb1 QwK Qkz Qa2 Qbu Qea QPT Qgp Qj5 Qai Qbp QG Qaf QaP Qah Qa3 QDP QCG QbJ QkN QSx Qkj Qnk Q0R QGD Qc8 QbBo QSl Qhw QaI QbF QzN Qgz QCU QdS Qma Qa1 Qaa Qaj Qar QaY QjK QiX QUA.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YfXh {F}(R:state 64 F->word 64->Prop)(start s t:state 64 F)lower parent prev tail root stack kind msg sp fp ret: (forall(x y:state 64 F)m,w2n m+176<=dimword 64 ->memaddrs y=memaddrs x ->(forall a,w2n m<=w2n a ->memory y a=memory x a) ->R x m ->R y m) ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start YeQ s ->lower<=clock t ->kind<>n2w 0 ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")kind ->Yiz s(strlit "csnap"::YfL) ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->YbMR start s sp fp ->YZ s ->Yjb s parent ->YaE s parent prev ->nested_frames root stack((parent,prev)::tail) ->spill_chain s parent prev((parent,prev)::tail) ->launch_chain start s root prev stack ->parked_banks(memory s)tail=true ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->w2n msg+176<=dimword 64 ->R s msg -> (forall entry child cr cm,reached QG.entry_call start(Yh guestFn_frame_start)entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->R entry cm ->forall a,YeuJ child a \/YPS child cr a ->forall en z r,reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->evaluate(prologue,en)=(r,z) ->Yah r ->memory z a=memory en a) ->evaluate(YeQ,s)=(Some(panSem.Return ret),t) ->exists child cr,YaE t child cr/\nested_frames root(cr::stack)((child,cr)::(parent,prev)::tail) /\ spill_chain t child cr((child,cr)::(parent,prev)::tail) /\launch_chain start t root cr(cr::stack) /\ parked_banks(memory t)((parent,prev)::tail)=true/\(forall a,w2n msg<=w2n a ->memory t a=memory s a).
Proof.
intros Rtrans M Addr U P Site Cut NZ Ev R0 Cm K Keys Sp Fp Pair Arena Fits(St&Bank&_)Nest Spill L Park Sep Room Qs Busy Run.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
change(evaluate(Seq(discard "frame_open" Y1O)YnP,s)=(Some(panSem.Return ret),t))in Run.
destruct(YrT _ _ _ _ _ _ Run)as(vs&b&ls&sh&value&opened&Args&Lookup&Open&After).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ Run Args Lookup Open)as Fall.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Fall))as Ready.
pose proof(evaluate_clock _ _ _ _ Fall)as Earlier.
cbn[Y1O extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 Ms),Yae7 in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Open with evaluate(_,?x)=_=>set(entry:=x)in*end.
lazymatch type of After with evaluate(_,?x)=_=>set(ready:=x)in*end.
destruct(YZa start s entry root stack parent prev tail Nest Spill L ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(SpillEn&La).
destruct(YfXg start entry opened root stack parent prev tail kind msg value Ms Arena St Bank Fits Nest SpillEn La Park NZ eq_refl eq_refl Sep Room Open)as(child&rec&Ret&Young&B&N&Ch&Old&Banks&Link&KeepO&C112o&Cut280).
assert(ChReady:spill_chain ready child rec((child,rec)::(parent,prev)::tail)).
{ apply(Yay4 opened ready child rec _(fun _=>True)Ch);[intros f H i J;exact Logic.I|intros;reflexivity]. }
assert(OldReady:launch_chain start ready root prev stack).
{ apply(YbMj start opened ready root prev stack Old);[change(clock opened<=clock opened);lia|split;intros;reflexivity]. }
assert(Marks:YbMR start ready sp fp).
{ destruct Pair as(p&site&args&At&Called&Time&Words);exists p,site,args.
split;[exact At|split;[exact Called|split;[change(clock opened<=clock site);change(clock opened<=clock s)in Earlier;lia|exact Words]]]. }
destruct(YfXf start ready t lower root stack child rec parent prev tail kind msg sp fp ret M Addr U P Ready Cut NZ Young B N ChReady OldReady Banks Link Sp Fp Keys Marks After)as(en&fin&out&At&A&End&Body&Data&Kres&Xs&Nn&Sn&Ln&Pn).
pose proof(path_mapped _ _ _ _ M At)as Men.
pose proof Xs as((Ec&Cc&_) &_).
destruct(YaK _ _ _ Nn)as((Frc&Gapc&_) &_).
pose proof Frc as(_&Rfc&_);change scratchEnd with 2965299200 in Rfc.
pose proof Xs as(_&_& (e' &r' &A' &C' &_&Lr&_)).
unfold YF in A',Ec;rewrite Ec in A';injection A' as<-;rewrite Cc in C';injection C' as<-.
assert(NotRes:forall a,w2n child<=w2n a ->~YIJ rec a).
{ intros a Aa(off&O& ->);rewrite Yq in Aa by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(path_mapped _ _ _ _ M Ready)as Mr.
assert(Dom2:memaddrs en=memaddrs ready)by(rewrite(proj2 Men),(proj2 Mr);reflexivity).
assert(Qo:R opened msg).
{ apply(Rtrans entry opened msg Room);[exact(proj1(evaluate_invariants _ _ _ _ Open))|exact KeepO|exact(Rtrans s entry msg Room eq_refl(fun _ _=>eq_refl)Qs)]. }
assert(Qen:R en msg).
{ apply(Rtrans ready en msg Room Dom2);[|exact(Rtrans opened ready msg Room eq_refl(fun _ _=>eq_refl)Qo)].
intros a Aa;apply Kres,NotRes;lia. }
assert(C112en:Yl en child 112=panSem.Word msg).
{ unfold Yl;rewrite Kres;[exact C112o|apply NotRes;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
destruct(YfXd start en fin child rec((parent,prev)::tail)root(rec::stack)out Men Xs Nn Sn Ln Pn(Busy en child rec msg At Ec Cc Frc Lr Gapc C112en Qen)Body)as(Ob&Xf&Sf&Lf&Pf).
pose proof(f_equal fst Data:memory t=memory fin)as Mem.
destruct(YZa start fin t root(rec::stack)child rec((parent,prev)::tail)Nn Sf Lf End ltac:(intros;now rewrite Mem))as(St' &Lt').
assert(Kmsg:forall a,w2n msg<=w2n a ->memory t a=memory s a).
{ intros a Aa;rewrite Mem.
assert(Ol:YPS child rec a).
{ split;[right;lia|intro E0;subst a;rewrite Yq in Aa by(change(dimword 64)with 18446744073709551616;lia);lia]. }
rewrite(Ob a Ol),Kres by(apply NotRes;lia);exact(KeepO a Aa). }
exists child,rec;split;[exact(YeG fin t child rec Data Xf)|split;[exact Nn|split;[exact St'|split;[exact Lt'|split;[rewrite Mem;exact Pf|exact Kmsg]]]]].
Qed.
Import QT QN QU Qcf Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ Qag ProtectedGlobal QY.
Import Qam QZ Qak QbK Qaq Qbk QaV Qac QbQ Qes QbP QdX Qcu Qct QEJ Qbr QuV Qa7 QEx Qwd Qhh Qvj Qb1 QwK Qkz Qa2 Qbu Qea QPT Qgp Qj5 Qai Qbp QG Qaf QaP Qah Qa3 QDP QCG QbJ QkN QSx Qkj Qnk Q0R QGD Qc8 QbBo QSl Qhw QaI QbF QzN Qgz QCU QdS Qma Qa1 Qaa Qaj Qar QaA QAH QcL.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfXi {F} root(start s t:state 64 F)msg ret:reached root start(Yh guestFn_start_child)s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->Yiz s YfL ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->let u:=set_var(strlit "csnap")(ValWord(n2w 0))s in exists last,reached root start YeQ u/\evaluate(YeQ,u)=(Some(panSem.Return ret),last) /\ clock t=clock last/\Yx t=Yx last/\ Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1) /\Yiz u(strlit "csnap"::YfL).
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
exists last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
intros key[<-|In].
+exists(n2w 0);unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Scalars key In)as(w&Val);exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn[YfL List.map List.In]in In;intuition discriminate|exact Val].
Qed.
Definition YfXj {F}(start s:state 64 F)ev rec tail root stack:=YaE s ev rec/\nested_frames root stack((ev,rec)::tail) /\spill_chain s ev rec((ev,rec)::tail) /\ launch_chain start s root rec stack/\parked_banks(memory s)tail=true.
Lemma YfXk {F}(start s t:state 64 F)ev rec tail root stack:Yx t=Yx s ->clock t<=clock s ->YfXj start s ev rec tail root stack ->YfXj start t ev rec tail root stack.
Proof.
intros D Time(S&N&Ch&L&B).
pose proof(f_equal fst D:memory t=memory s)as Mem.
destruct(YZa start s t root stack ev rec tail N Ch L Time ltac:(intros;now rewrite Mem))as(C&A).
split;[exact(YeG s t ev rec D S)|split;[exact N|split;[exact C|split;[exact A|rewrite Mem;exact B]]]].
Qed.
Lemma YfXl {F}(start s:state 64 F)ev rec tail root stack:YfXj start s ev rec tail root stack ->YWL start s.
Proof. intros(S&N&C&L&B);exists ev,rec,tail,root,stack;auto. Qed.
Definition YfXm {F}(R:state 64 F->word 64->Prop)(start:state 64 F):=forall(entry:state 64 F)child cr cm,reached QG.entry_call start(Yh guestFn_frame_start)entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->R entry cm ->forall a,YeuJ child a \/YPS child cr a ->forall en z r,reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->evaluate(prologue,en)=(r,z) ->Yah r ->memory z a=memory en a.
  Theorem YfXn {F}(R:state 64 F->word 64->Prop)(start s t:state 64 F)lower parent prev tail root stack msg sp fp ret: (forall(x y:state 64 F)m,w2n m+176<=dimword 64 ->memaddrs y=memaddrs x ->(forall a,w2n m<=w2n a ->memory y a=memory x a) ->R x m ->R y m) ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start(Yh guestFn_start_child)s ->lower<=clock t ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->Yiz s YfL ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->YbMR start s sp fp ->YZ s ->Yjb s parent ->YfXj start s parent prev tail root stack ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->w2n msg+176<=dimword 64 ->R s msg ->YfXm R start ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists child cr,YfXj start t child cr((parent,prev)::tail)root(cr::stack) /\(forall a,w2n msg<=w2n a ->memory t a=memory s a).
Proof.
intros Rtrans M Addr U P Site Cut Ev Cur Cm K Keys Sp Fp Pair Arena Fit Bank Sep Room Qs Busy Run.
destruct(YfXi QG.entry_call start s t msg ret Site Cm K Keys Run)as(last&At&Open&Time&Data&Cm' &K' &Keys').
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
pose proof(YfXk start s u parent prev tail root stack eq_refl(N.le_refl _)Bank)as(Xu&Nu&Su&Lu&Pu).
assert(Sp':Ya u(strlit "child_mark")sp/\Ya u(strlit "child_mem_mark")fp).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(conj Sp Fp). }
destruct(YfXh R start u last lower parent prev tail root stack(n2w 1)msg sp fp ret Rtrans M Addr U P At ltac:(lia)ltac:(discriminate)Ev Cur Cm' K' Keys'(proj1 Sp')(proj2 Sp')Pair Arena Fit Xu Nu Su Lu Pu Sep Room(Rtrans s u msg Room eq_refl(fun _ _=>eq_refl)Qs)Busy Open)as(child&cr&X1&X2&X3&X4&X5&Ko).
exists child,cr;split;[exact(YfXk start last t child cr _ root _ Data ltac:(lia)(conj X1(conj X2(conj X3(conj X4 X5)))))|].
intros a A;rewrite(f_equal fst Data:memory t=memory last);exact(Ko a A).
Qed.
Import QT QN QU Qcf Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ Qag ProtectedGlobal QY.
Import Qam QZ Qak QbK Qaq Qbk QaV Qac QbQ Qes QbP QdX Qcu Qct QEJ Qbr QuV Qa7 QEx Qwd Qhh Qvj Qb1 QwK Qkz Qa2 Qbu Qea QPT Qgp Qj5 Qai Qbp QG Qaf QaP Qah Qa3 QDP QCG QbJ QkN QSx Qkj Qnk Q0R QGD Qc8 QbBo QSl Qhw QaI QbF QzN Qgz QCU QdS Qma Qa1 Qaa Qaj Qar.
Import Qtj Qm9 QaY QCu QIs QxP MessageFields.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfXo {F}(s:state 64 F)vs b ls rt msg:code s=Yi ->Ya s(strlit "cm")msg ->extra.OPT_MMAP(eval s)launch_args=Some vs ->lookup_code(code s)(strlit "start_child")vs=Some(b,(ls,rt)) ->Ya(set_locals ls(dec_clock s))(strlit "cm")msg/\Ya(set_locals ls(dec_clock s))(strlit "kind")(n2w 1).
Proof.
intros C Cm Args Lookup.
cbn[launch_args launch_tail local_arg extra.OPT_MMAP eval]in Args.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in Args;rewrite Cm in Args.
repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in Args;[|discriminate Args]end.
injection Args as<-;unfold lookup_code in Lookup;rewrite C,Yb6l in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as _<- _|discriminate].
split;reflexivity.
Qed.
  Theorem YfXp {F}(R:state 64 F->word 64->Prop)(start s t:state 64 F)lower parent prev tail root stack msg ret: (forall(x y:state 64 F)m,w2n m+176<=dimword 64 ->memaddrs y=memaddrs x ->(forall a,w2n m<=w2n a ->memory y a=memory x a) ->R x m ->R y m) ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start launch_tail s ->lower<=clock t ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "cm")msg ->YZ s ->Yjb s parent ->YfXj start s parent prev tail root stack ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->w2n msg+176<=dimword 64 ->R s msg ->YfXm R start ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists child cr,YfXj start t child cr((parent,prev)::tail)root(cr::stack) /\(forall a,w2n msg<=w2n a ->memory t a=memory s a).
Proof.
intros Rtrans M Addr U P At Cut Ev Cur Cm Arena Fits Bank Sep Room Qs Busy Run.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YrT _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&last&Args&Lookup&Body&Exit).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ Run Args Lookup Body)as Normal.
pose proof(Yerq _ _ _ _ _ Normal)as Tick.
assert(Site:reached QG.entry_call start(discard "start_child" launch_args)s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Enter:QJ.entry_call s(strlit "start_child")launch_args b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Enter))as Child.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yb6m _ _ _ _ _ C Lookup)as Keys.
destruct(Yb6u start _ _(proj1 M)Site)as(mode&Checked&Seen).
change(admissible mode(strlit "start_child")launch_args=true)in Checked.
destruct(Yb6v _ _ Checked)as(-> &_).
destruct Seen as(old&sp&fp&_&_&_&_&W&V).
set(en:=set_locals ls(dec_clock s))in*.
assert(Pair:YbMR start en sp fp).
{ exists(discard "start_child" launch_args),s,launch_args;split;[exact Site|split;[split;reflexivity|split;[change(clock s-1<=clock s);lia|auto]]]. }
pose proof(Yb6w s _ _ _ _ _ _ _ _ _ _ _ _ C W V Args Lookup)as(S&Fm).
destruct(YfXo s vs b ls rt msg C Cm Args Lookup)as(CmEn&KindEn).
pose proof(Yal s _ _ _ _ _ _ _ _ C Yb6l Lookup)as Bdy.
rewrite Bdy in Child,Body.
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;injection Exit as _<-.
destruct(YfXn R start en last lower parent prev tail root stack msg sp fp val Rtrans M Addr U P Child Cut Ev Cur CmEn KindEn Keys S Fm Pair Arena Fits(YfXk start s en parent prev tail root stack eq_refl ltac:(change(clock s-1<=clock s);lia)Bank)Sep Room(Rtrans s en msg Room eq_refl(fun _ _=>eq_refl)Qs)Busy Body)as(child&cr&X&Ko).
exists child,cr;split;[exact(YfXk start last(empty_locals(set_locals(locals s)last))child cr _ root _ eq_refl(N.le_refl _)X)|exact Ko].
Qed.
Import QbF QaI QCG Qes Qwd.
  Theorem YfXq {F}(R:state 64 F->word 64->Prop)(start s t:state 64 F)lower ev rec tail root stack empty: (forall(x y:state 64 F)m,w2n m+176<=dimword 64 ->memaddrs y=memaddrs x ->(forall a,w2n m<=w2n a ->memory y a=memory x a) ->R x m ->R y m) ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ybn s ->lower<=clock t ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Ykn ev rec tail ->YZ s ->Yjb s ev ->YfXj start s ev rec tail root stack -> (forall site m,(Ymc s ->YiP site m) ->R site m) ->YfXm R start ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists child cr,YfXj start t child cr((ev,rec)::tail)root(cr::stack) /\ (forall a,w2n rec+104<=w2n a ->(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory t a=memory s a).
Proof.
intros Rtrans M Addr U P Site Cut Empty Ar Geo Ga Fits(X&Nest&Spill&L&Park)Rsite Busy Run.
pose proof X as((E&Cur&Em&Pl) &Bk&Rc).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Ar as Ar0.
destruct(YfR5 s t ev rec tail empty(proj1 Ms)E Empty Ar Geo Run)as(site&last&m&fp&sp&Reach&Rest&Cm&Valid&Sp&Fp&B1&B2&G&_&_&St&Keep&Qt).
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Rsite0.
pose proof(path_mapped _ _ _ _ M Rsite0)as Msite.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Ar0 as(fp2&sp2&Fp2&Sp2&O2);rewrite Fp in Fp2;injection Fp2 as<-;rewrite Sp in Sp2;injection Sp2 as<-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall i,i<64 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:forall a,w2n sp<=w2n a ->(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory site a=memory s a)by(intros a A Na;apply Keep;right;exact(conj A Na)).
assert(Kev:forall i,List.In i[8;16;232] ->memory site(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i I;apply Hi;[rewrite Off by(cbn in I;intuition lia);lia|intros off J Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in I,J;intuition lia);cbn in I,J;intuition lia]. }
assert(Krec:forall i,i<64 ->memory site(rec+n2w i)%w=memory s(rec+n2w i)%w).
{ intros i I;apply Hi;[rewrite Ro by lia;lia|intros off J Eq;apply(f_equal(@w2n 64))in Eq;rewrite Ro,Off in Eq by(cbn in J;intuition lia);cbn in J;intuition lia]. }
assert(Gk:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals site)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
assert(Sm:FLOOKUP(globals site)(strlit "scratch_ptr")=Some(ValWord m)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity]. }
assert(Ev':YF site ev)by(unfold YF in*;rewrite Gk by discriminate;exact E).
assert(Cur':FLOOKUP(globals site)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gk by discriminate;exact Cur).
assert(Xs:YaE site ev rec).
{ split;[split;[exact Ev'|split;[exact Cur'|split;[unfold empty_word in*;rewrite Gk by discriminate;exact Em|]]]|split].
- destruct Pl as(b&h&c&fp' &top&B&H&C&Size&Limit&Floor&Fit&Top&Fpp&Lo&Order&End).
rewrite Fp in Fpp;injection Fpp as<-.
exists b,h,c,fp,m;unfold Yl in*;rewrite !Kev by(cbn;tauto);rewrite(Gk(strlit "frame_mem_ptr"))by discriminate;rewrite Sm.
repeat split;try assumption;try reflexivity;lia.
- destruct Bk as(base&cap&top' &B8&C232&T&TR&Side).
exists base,cap,m;unfold Yl in*;rewrite !Kev by(cbn;tauto);repeat split;try assumption;lia.
- destruct Rc as(e' &r' &A&C&Fe&Lr&Gr&V).
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite Cur in C;injection C as<-.
exists ev,rec;split;[exact Ev'|split;[exact Cur'|split;[exact Fe|split;[exact Lr|split;[exact Gr|]]]]].
destruct V as[V|V];[left;unfold Yl in*;rewrite Krec by lia;exact V|right;unfold load_table in*;rewrite !Krec by lia;exact V]. }
assert(Obs:Yeu s site ev rec).
{ intros a([(i&I& ->)|Hh] &_);apply Hi.
- rewrite Ro by lia;lia.
- intros off J Eq;apply(f_equal(@w2n 64))in Eq;rewrite Ro,Off in Eq by(cbn in J;intuition lia);cbn in J;intuition lia.
- lia.
- intros off J Eq;subst a;rewrite Off in Hh by(cbn in J;intuition lia);cbn in J;intuition lia. }
destruct(YZa start s site root stack ev rec tail Nest Spill L(Yas _ _ _ _ Reach)Obs)as(Ssite&Lsite).
assert(Psite:parked_banks(memory site)tail=true).
{ rewrite(YfEb s site root stack ev rec tail Nest);[exact Park|].
intros a A;apply Hi;[lia|intros off J Eq;subst a;rewrite Off in A by(cbn in J;intuition lia);cbn in J;intuition lia]. }
assert(Fsite:Yjb site ev).
{ unfold Yjb,Ybw in*;unfold Yl in*;rewrite !Kev by(cbn;tauto);exact Fits. }
assert(Gsite:YZ site).
{ destruct Ga as(hp&fp' &sp' & (Hp&Fp' &Sp') &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
assert(Align:aligned 3 m=true)by(apply YJZ;rewrite(proj2 Ms)in Valid;exact Valid).
exists hp,fp,m;split;[unfold YaH;rewrite(Gk(strlit "heap_ptr")),(Gk(strlit "frame_mem_ptr"))by discriminate;exact(conj Hp(conj Fp Sm))|].
destruct Order as(O1&O3&O4&O5&O6&H1&F1&_).
unfold YbD;repeat split;assumption||lia. }
pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Run Rest)as Tl.
destruct(YfXp R start site last lower ev rec tail root stack m _ Rtrans M Addr U P Rsite0 ltac:(lia)Ev' Cur' Cm Gsite Fsite(conj Xs(conj Nest(conj Ssite(conj Lsite Psite))))Sm ltac:(pose proof(w2n_lt sp);lia)(Rsite site m Qt)Busy Rest)as(child&cr&Xl&Kl).
exists child,cr;split;[apply(YfXk start last t child cr _ root _);[|exact Tl|exact Xl]|].
2:{ intros a A Na;rewrite(f_equal(@memory 64 F)St:memory t=memory last),(Kl a ltac:(lia));exact(Hi a ltac:(lia)Na). }
unfold Yx;rewrite(f_equal(@memory 64 F)St:memory t=memory last),(f_equal(@globals 64 F)St:globals t=globals last);reflexivity.
Qed.
Import QaY Qpy QaZ Qm9 Qa1 QaA Qtj QaM QjY Quk Qlr Qat Qa9 QbD QUA Qq8 QbE9 Qco Qqk Qg5 Qbb Qwz QiK Qnk QwM Qil QjF QdI Quw QoY QGo Qlk QmC QCW QbEV.
Import QE1 Q4b.
Import QjK Qo2 Qkh.
Import QbP Qcu QEJ Qbr QEx Qkz Qea QPT Qj5 Qai Qbp QG QaP Qah Qa3 QR7 QdX QT QN QU Qcf Qa4 Qbc QaQ Qap QaG QeG QaH QJ Qab.
Import Qby Qag ProtectedGlobal QY.
Import Qam QZ Qaa Qak QbK Qaq Qbk QaV Qac Qaf QbQ Qaj Qes Qa7 Qct QuV QwK Qwd Qbv Qvj Qbe QQ Qb1.
Import QkN Qgp Qar FrameIterationWork QbJ Qa2 Qhh QDP Qc8.
Import QBh QdM Qbu QbFO QtB QbEN Q6B Qey QbFP QmD QQi QiX Qkj.
  Lemma YfXr input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in forall(entry:state 64 HostMemory.HostMemory)child cr cm,reached QG.entry_call start(Yh guestFn_frame_start)entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YiP entry cm ->forall a,YeuJ child a \/YPS child cr a ->forall en z r,reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->evaluate(prologue,en)=(r,z) ->Yah r ->memory z a=memory en a.
Proof.
intros D start entry child cr cm Re Ev Cur Fr Lo Gap C112 Q a A en z r Rp Ef Run Fl.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n child)in Pf.
assert(Mem:memory en=memory entry)by exact(f_equal(@memory 64 HostMemory.HostMemory)Ef).
assert(Gl:globals en=globals entry)by exact(f_equal(@globals 64 HostMemory.HostMemory)Ef).
assert(Dom:memaddrs en=memaddrs entry)by exact(f_equal(@memaddrs 64 HostMemory.HostMemory)Ef).
assert(Sts:structs en=structs entry)by exact(f_equal(@structs 64 HostMemory.HostMemory)Ef).
assert(Scr:scratchStart<=w2n a/\YeRV child a).
{ unfold YeRV;destruct A as[(i&I& ->)|([(off&L& ->)|Hi] &_)].
- rewrite Yq by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia).
split;[lia|right;exists i;split;[cbn in I;intuition|reflexivity]].
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|left;left;lia].
- split;[lia|left;right;exact Hi]. }
apply(YfXb input ctxt s0 k en child cm a r z D(reached_trans _ _ _ _ _ _ Re Rp)); [rewrite Gl;exact Ev|exact Fr|exact(proj1 Scr)|exact(proj2 Scr)|unfold Yl;rewrite Mem;exact C112| |exact Run|exact Fl].
destruct Q as(flag&F136&Q);exists flag;split;[unfold Yl in*;rewrite Mem;exact F136|].
rewrite Dom,Mem,Sts;exact Q.
Qed.
Lemma YfXs {F}(x y:state 64 F)m:w2n m+176<=dimword 64 ->memaddrs y=memaddrs x ->(forall a,w2n m<=w2n a ->memory y a=memory x a) ->YiP x m ->YiP y m.
Proof. intros Room D K Q;exact(YdDf x y m(w2n m)Room(N.le_refl _)D K Q). Qed.
  Theorem YfXt input ctxt s0 k(e t en mid:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first lower empty:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn en ->Ykn ev rec tail ->nested_frames root stack((ev,rec)::tail) ->rjb e ev rec tail l bs tx msg fence first en ->parked_packets en tail ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->mapped t ->clock t<=clock mid -> (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS en a) -> (forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) -> (f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yah r ->YFL u bs tx msg fence first((ev,rec)::tail) ->YFL t' bs tx msg fence first((ev,rec)::tail)) ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower<=clock t ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjb en ev ->YfXj start en ev rec tail root stack ->Ymc en ->Yw9 start t bs tx msg fence first.
Proof.
intros D start At Geo N Ien Pk Run Ft Mt Tm P1 P2 Addr U Pw Cut Empty Fits Xb Qg.
pose proof(YfXr input ctxt s0 k D:YfXm YiP start)as Prot.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Ien as((Lx&Cx&_) &_&Ar).
pose proof Lx as(Sx&Px&_).
pose proof(proj1(proj1 Sx))as Ev.
assert(Ca:child_arena en rec).
{ destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Rp:YFL en bs tx msg fence first((ev,rec)::tail)).
{ split;[exact Cx|intros p r[E|I];[injection E as<- <-;exact(proj1 Px)|exact(proj1(proj2 Px)p r I)]]. }
assert(MGt:Yx t=Yx mid).
{ unfold Yx;rewrite(f_equal(@memory 64 HostMemory.HostMemory)Ft:memory t=memory mid),(f_equal(@globals 64 HostMemory.HostMemory)Ft:globals t=globals mid);reflexivity. }
destruct(YfXq YiP start en mid lower ev rec tail root stack empty(@YfXs _)Ms Addr U Pw At ltac:(lia)Empty Ca Geo Ar Fits Xb(fun site m H=>H Qg)Prot Run)as(child' &cr' &Xm&Km).
apply(YfXZ input ctxt s0 k e t en mid root stack ev rec tail l bs tx msg fence first D At Geo N Ien Pk Run Ft Mt P1 P2).
- intros a A Na;rewrite(f_equal fst MGt:memory t=memory mid);exact(Km a A Na).
- intros child cr Ec Cc.
pose proof(YfXk start mid t child' cr' _ root _ MGt Tm Xm)as Xt.
pose proof Xt as(((E' &C' &_) &_) &_&Sp' &_).
unfold YF in E';rewrite Ec in E';injection E' as<-;rewrite Cc in C';injection C' as<-.
exact(conj(YfXl start t child cr _ root _ Xt)Sp').
Qed.
  Theorem YfXu input ctxt s0 k(e t en mid:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first lower empty:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn en ->Ykn ev rec tail ->nested_frames root stack((ev,rec)::tail) ->rjb e ev rec tail l bs tx msg fence first en ->parked_packets en tail ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->mapped t ->clock t<=clock mid -> (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS en a) -> (forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) -> (f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yah r ->YFL u bs tx msg fence first((ev,rec)::tail) ->YFL t' bs tx msg fence first((ev,rec)::tail)) ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower<=clock t ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjb en ev ->YfXj start en ev rec tail root stack ->YfXm(fun _ _=>True)start ->Yw9 start t bs tx msg fence first.
Proof.
intros D start At Geo N Ien Pk Run Ft Mt Tm P1 P2 Addr U Pw Cut Empty Fits Xb Prot.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Ien as((Lx&Cx&_) &_&Ar).
pose proof Lx as(Sx&Px&_).
pose proof(proj1(proj1 Sx))as Ev.
assert(Ca:child_arena en rec).
{ destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Rp:YFL en bs tx msg fence first((ev,rec)::tail)).
{ split;[exact Cx|intros p r[E|I];[injection E as<- <-;exact(proj1 Px)|exact(proj1(proj2 Px)p r I)]]. }
assert(MGt:Yx t=Yx mid).
{ unfold Yx;rewrite(f_equal(@memory 64 HostMemory.HostMemory)Ft:memory t=memory mid),(f_equal(@globals 64 HostMemory.HostMemory)Ft:globals t=globals mid);reflexivity. }
destruct(YfXq(fun _ _=>True)start en mid lower ev rec tail root stack empty(fun _ _ _ _ _ _ _=>I)Ms Addr U Pw At ltac:(lia)Empty Ca Geo Ar Fits Xb(fun _ _ _=>I)Prot Run)as(child' &cr' &Xm&Km).
apply(YfXZ input ctxt s0 k e t en mid root stack ev rec tail l bs tx msg fence first D At Geo N Ien Pk Run Ft Mt P1 P2).
- intros a A Na;rewrite(f_equal fst MGt:memory t=memory mid);exact(Km a A Na).
- intros child cr Ec Cc.
pose proof(YfXk start mid t child' cr' _ root _ MGt Tm Xm)as Xt.
pose proof Xt as(((E' &C' &_) &_) &_&Sp' &_).
unfold YF in E';rewrite Ec in E';injection E' as<-;rewrite Cc in C';injection C' as<-.
exact(conj(YfXl start t child cr _ root _ Xt)Sp').
Qed.
Import QbP QjM QlI QbK QdM QbD Qar.
  Theorem YfXv input ctxt s0 k(e t:state 64 HostMemory.HostMemory)f0 root stack ev rec tail l bs tx msg fence first ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)e ->mapped e ->nested_frames root stack((ev,rec)::tail) ->Ykn ev rec tail -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->xinv ev rec tail l e ->Ycx e bs tx msg fence first((ev,rec)::tail) ->Yad e ev ->YZ e ->parked_packets e tail ->YfXj start e ev rec tail root stack -> (forall en,reached(Yh f0)e(Yh guestFn_generic_call)en ->Yjb en ev) -> (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS en a) -> (forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) -> (f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yah r ->YFL u bs tx msg fence first((ev,rec)::tail) ->YFL t' bs tx msg fence first((ev,rec)::tail)) ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower<=clock t ->evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->rj_inv e ev rec tail l bs tx msg fence first t \/Yw9 start t bs tx msg fence first.
Proof.
intros D start Kind Root M N Geo Writers Le Ce Bfe Bae Pke Xbe Fits P1 P2 Addr U Pw Cut Run.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YfXP start e t f0 root stack ev rec tail l bs tx msg fence first ret Kind Cs Root M N Writers Le Ce Bfe Bae Run)as(en&mid&flag&Inner&Call&Qg&Ien&One&Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1];[right|left;exact(Rej F1)].
subst flag.
assert(At:reached QG.entry_call start Ybn en)by exact(reached_trans _ _ _ _ _ _ Root Inner).
pose proof(One eq_refl)as Ft.
pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(Ya7 _ _ _ _ _ _ _ _ Inner Run Call)as Tm.
pose proof Ien as((Len&_&Oen) &_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:forall a,w2n ev+280<=w2n a ->memory en a=memory e a).
{ intros a A;apply Oen;split;[right;exact A|intro E;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia]. }
pose proof Le as(_& (_&Tl&_) &_).
pose proof(YfRb e en root stack ev rec tail N Tl Pke High)as Pken.
destruct Xbe as(_&_&Sp&La&Pb).
destruct(YZa start e en root stack ev rec tail N Sp La(Yas _ _ _ _ Inner)Oen)as(Spn&Lan).
assert(Xbn:YfXj start en ev rec tail root stack).
{ split;[exact(proj1 Len)|split;[exact N|split;[exact Spn|split;[exact Lan|]]]].
rewrite(YfEb e en root stack ev rec tail N High);exact Pb. }
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D At(or_introl eq_refl))as(empty&Empty).
exact(YfXt input ctxt s0 k e t en mid root stack ev rec tail l bs tx msg fence first lower empty D At Geo N Ien Pken Call Ft Mt Tm P1 P2 Addr U Pw Cut Empty(Fits en Inner)Xbn Qg).
Qed.
Import QbEJ.
  Theorem YfXw {F}(start e t:state 64 F)f0 root stack ev rec tail l bs tx msg fence first exn: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->nested_frames root stack((ev,rec)::tail) -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->xinv ev rec tail l e ->Ycx e bs tx msg fence first((ev,rec)::tail) ->Yad e ev ->YZ e ->evaluate(Yh f0,e)=(Some(Exception(strlit "EvmErr")exn),t) ->rj_inv e ev rec tail l bs tx msg fence first t.
Proof.
intros Kind Cs Root M N Writers Lx Cx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
assert(Ie:rjb e ev rec tail l bs tx msg fence first e)by(split;[split;[exact Lx|split;[exact Cx|intros a _;reflexivity]]|exact(conj Bf Ba)]).
destruct(YfRU op _ e t exn Op Args Cut M Run)as[Early|(pre&en&mid&Prefix&Data&Inner&_&Throw&End)].
- exact(proj1(YfXO start e t e f0 root stack ev rec tail l bs tx msg fence first _ Kind Cs Root M N Writers Ie Early eq_refl)).
- pose proof(YfXO start e pre e f0 root stack ev rec tail l bs tx msg fence first None Kind Cs Root M N Writers Ie Prefix Logic.I)as Ipre.
assert(Ien:rjb e ev rec tail l bs tx msg fence first en).
{ apply(YfXK e pre en root stack ev rec tail l bs tx msg fence first N(eq_sym Data)); [rewrite(Qbb.YbH _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(Qbk.reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Ipre]. }
pose proof Ien as((Len&Cen&_) &_&Aen).
pose proof Len as(Sx&_).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
pose proof(YfXT en mid e root stack ev rec tail l bs tx msg fence first exn(path_mapped _ _ _ _ M Inner)N Aen Ca(proj1 Ien)Throw)as Im.
apply(YXN e mid t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 F)End)|exact(f_equal(@be 64 F)End)|exact Im].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory mid),(f_equal(@globals 64 F)End:globals t=globals mid);reflexivity.
Qed.
Import QCW Qa2.
  Theorem YfXx {F}(start s t:state 64 F)bs tx msg fence first:Yj t=Yj s ->clock t<=clock s ->Yw9 start s bs tx msg fence first ->Yw9 start t bs tx msg fence first.
Proof.
intros SF Time((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&Banks).
pose proof(proj1 L)as(E&Cur&_).
assert(Cs:YaC s ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &Pk).
pose proof(CR ev rec tail Cs)as Cc.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 F)SF).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)SF).
assert(Dom:memaddrs t=memaddrs s)by exact(f_equal(@memaddrs 64 F)SF).
assert(Be:be t=be s)by exact(f_equal(@be 64 F)SF).
assert(MG:Yx t=Yx s)by(unfold Yx;rewrite Mem,G;reflexivity).
destruct(YfXk start s t ev rec tail root stack MG Time(conj L(conj Nest(conj Spill(conj Launch Banks)))))as(Lt&Nt&St&Lat&Bt).
pose proof(YfR s t root stack ev rec tail l Nest MG Dom Xs)as Xt.
pose proof Xs as(_& (_&Tl&_) &_).
pose proof(YfRc s t root stack ev rec tail Nest Tl Mem Pk)as Pkt.
pose proof(Yib s t _ _ _ _ _ _ Mem G Dom Be Cc)as Ct.
pose proof(proj1 Lt)as(Et&Crt&_).
assert(Ct':YaC t ev rec tail)by exact(conj Et(conj Crt St)).
split;[split|].
- exists ev,rec,tail,root,stack;split;[exact Lt|split;[exact Nest|split;[exact St|split;[exact Lat|exact Bt]]]].
- intros ev' rec' tail'(E' &R' &C').
unfold YF in Et;rewrite Et in E';injection E' as<-;rewrite Crt in R';injection R' as<-.
pose proof(YmQ t ev rec _ St _ C')as Eq2;injection Eq2 as<-.
exact(conj(ex_intro _ l Xt)Pkt).
- exact(YfS5 t ev rec tail bs tx msg fence first Ct Ct').
Qed.
End QbFQ.
Module QbFR.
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
Open Scope N_scope.
Import Parameters.
Import Qak QU QJ QT QN Qab QDZ Q6z Qbc FrameIterationWork Qft.
Local Opaque evaluate Yi.
Lemma YfXy {F} root(start s z:state 64 F)op exn:op=244 \/op=250 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->exists en t,reached root start(Yh(Yax op))en/\ Yj en=Yj s/\evaluate(Yh(Yax op),en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf(Y05 op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YH3 _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yl2 _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yi(Y05 op) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yi(Y05 op)=Some([], (Yh(Yax op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Entry:QJ.entry_call s(Y05 op)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=Yh(Yax op)).
{ assert(Look:lookup_code(code s)(Y05 op)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yal _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh(Yax op),en))as[[res|]u]eqn:Body in Run; [destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+exact(conj eq_refl(conj Body eq_refl)).
Qed.
End QbFR.
Module QbFS.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qcf Qbc QaQ Qap Qaa QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal Qad.
Import Qam Qaa QbK Qaq QaV Qac Qaj.
Import Qkh Qbr QbS QEx Qkz QPT Qj5 Qaw QaP Qb7 Qa3 QR7 QgH QfP QdX QaF Qao Qa7 QwK.
Import Qbe Qae.
Import Q4N FrameIterationWork Qcm QeY.
Import Qhb Qs7 QfB QBh Qbu QdM QbEN Qgp Qar QbJ Qa2 Qvj Qbp Qcc Qai QG QY Qah QQ Qay QCW Qey QoY.
Import SourceSemantics.
Import QT QN QU Qam Qap Qab QdH.
Import asm.
Import QmZ.
Import QaP Qao Qay Qf0 QpE QJ.
Import Qae Qad Qbe Qam QU Qap Qa7 Qaa QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 QbJ.
Import Qbu QwM Qae QaV QaG.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QdU QdM QBh Qs7 QfB.
Import Qcf Qad Qmv Qe0 QbK Qjy SiteTracker Qvj QeY Qqb.
Import QbD Ql5 QwK QaF Qgz QoY QgH QfP Q4N Qgp QdX Qab Qzh Qey Qao Qay QT QN Qam QU QQ Qap Qa2 Qpy Qa7 QaM Qaj Qbr Qac QY Qar Qah Qaa QG QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal Qat Qa9.
Import QbD Qab Qaj Qbu Qs7 Qap Q4N Qwz QiK QwM Qil QjF QdI QaV QN QT QJ QaG QY Qac Qaq QoY Qey QfB QQ.
Open Scope N_scope.
Import QbFQ QtB Q6B Qgz QbFR QaF QlP Qbr QbF QaI QCW.
Import QbS FrameIterationWork Qbc Qft.
Local Opaque Yi guestAst evaluate dispatcher.
Local Lemma YfXz op:(op=244 \/op=250) ->exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\Yh(Yax op)=Yh f.
Proof. intros[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto. Qed.
  Lemma YfY0 {F}(a u out:state 64 F)root stack ev rec tail l bs tx msg fence first exn:mapped u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l u ->Ycx u bs tx msg fence first((ev,rec)::tail) ->Yeu a u ev rec ->FLOOKUP(locals u)(strlit "err")=Some exn ->evaluate(Yxl,u)=(None,out) ->xinv ev rec tail l out/\Ycx out bs tx msg fence first((ev,rec)::tail) /\Yeu a out ev rec.
Proof.
intros Mu N Xu Cz Oz Er Handler.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Yf9y u out root stack ev rec tail l exn Mu N Xu Er Handler)as Xo.
destruct(Yiv u out exn(proj1 Mu)Er Handler)as(err&ls&u' &v& -> &Arg&Body&End).
set(entry':=set_locals ls(dec_clock u))in*.
pose proof Xu as(((Evu&Curu&Emu&_) &_&_) &_).
destruct(Ypr entry' u' ev rec err v(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mu Emu Evu Curu Fe Gap Arg Body)as(Keys&Keep).
pose proof(YcS u ev rec(proj1 Xu))as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x/\w2n x<w2n ev) \/w2n ev+280<=w2n x \/x=(ev+n2w 136)%w) ->Yfq ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; (destruct X as[X|[X|[X|X]]];[rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite !Off in X by lia;lia])|].
intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(MemO:memory out=memory u')by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals u')by exact(f_equal(@globals 64 F)End).
assert(DomO:memaddrs out=memaddrs u')by exact(f_equal(@memaddrs 64 F)End).
assert(BeO:be out=be u')by exact(f_equal(@be 64 F)End).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom' &_&Be' &_).
split;[exact Xo|split].
+apply(Yib u' out _ _ _ _ _ _ MemO GO DomO BeO).
destruct Cz as(owns&Rt&Res).
pose proof Rt as(hz&_&_&_&Hz&Ahz&Hiz&_).
change(w2n Yy)with scratchStart in Hiz.
exists owns;split.
*apply(YHm u u' bs tx msg fence first hz hz owns Rt Hz); [unfold Yn in*;rewrite(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact Hz|exact Ahz|change scratchStart with(w2n Yy)in Hiz;lia|exact(Keys(strlit "bs")ltac:(cbn;tauto))|exact(Keys(strlit "ts")ltac:(cbn;tauto))|exact Dom'|exact Be'|].
intros c A;apply Keep;apply Gen;left;lia.
*intros p r I b len Seg.
pose proof Xu as(_& (ActU&TlU&_) &_).
destruct I as[E|I].
-- injection E as E1 E2;subst p r.
pose proof ActU as(tab&keys&nodes&ord&cp&size&stride&P136&_&Order&_&Rb&_).
pose proof Order as(O1&O2&O3&O4&O5).
apply(Res ev rec(or_introl eq_refl)b len);apply(YDb u u' ev tab b len P136);[|intros i Ii|exact Seg].
++apply Keep;apply Gen;right;right;right;reflexivity.
++apply Keep;apply Gen;right;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
-- destruct(Ymh _ _ _ _ _ N p r I)as(Above&Frq).
pose proof(YfC u p r(TlU p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
apply(Res p r(or_intror I)b len);apply(YDb u u' p tab' b len Q136);[|intros i Ii|exact Seg].
++apply Keep;apply Gen;right;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
++apply Keep;apply Gen;right;right;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
+pose proof(Ydza entry' u' ev rec err v Mu Fe Gap(proj1(proj1 Xu))Arg Body)as Ou.
intros c A;rewrite MemO,(Ou c A);exact(Oz c A).
Qed.
Import QjM QlI QbK Qcf QCG Qbr QbD QdM QbEN Qa2 QbJ Qgp QaF Qao Qay.
Local Opaque Yi guestAst evaluate dispatcher.
Import QuZ Qcc Qb7.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem launch_step input ctxt s0 k lower bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall s,reached QG.entry_call start Yce s ->mapped s ->Yaz4 s) -> (forall(h:state 64 HostMemory.HostMemory)f0 ev rec tail l,reached QG.entry_call start(Yh f0)h -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))h(rjb h ev rec tail l bs tx msg fence first)site f args) -> (forall(h:state 64 HostMemory.HostMemory)f0 en ev,reached QG.entry_call start(Yh f0)h -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->YF h ev ->reached(Yh f0)h(Yh guestFn_generic_call)en ->Yjb en ev) -> (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS en a) -> (forall ev rec tail(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) -> (f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yah r ->YFL u bs tx msg fence first((ev,rec)::tail) ->YFL t' bs tx msg fence first((ev,rec)::tail)) ->forall(x y:state 64 HostMemory.HostMemory)j pc(b:word 8),reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower+1<=clock y ->Yw9 start x bs tx msg fence first ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> (w2n b=244 \/w2n b=250) ->(forall ev,YF(dec_clock x)ev ->Yad(dec_clock x)ev) ->Yw9 start y bs tx msg fence first.
Proof.
intros D start U P Layout Writers Fits P1 P2 x y j pc b Loop On Step Time Live W NC Pc Fetch Op Placed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Cs0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yfo x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(evaluate_clock _ _ _ _ Step)as Clk;change(clock y<=clock x-1)in Clk.
pose proof(YfX3 start x bs tx msg fence first Live)as Rd.
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&Banks).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaC(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &Pk).
pose proof(CR ev rec tail Cs)as Cc.
assert(Geo:Ykn ev rec tail).
{ apply(Layout x Loop(path_mapped _ _ _ _ M Loop));exact(conj Ev(conj Cur(Yhj(dec_clock x)x ev rec _ eq_refl Spill))). }
destruct(Ym9(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YiD(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Bn:eval en Yar=Some(ValWord(n2w(w2n b))))by(change(eval en Yar=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
pose proof(Yk6 YR(dec_clock x)(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Step W NC Pc)as SiteL.
destruct(Yaz YA Yz en)as(kk&W2).
pose proof(Yjn _(dec_clock x)en u _(proj1 Men)SiteL Bn Call)as DL.
assert(Hop:Ya(Ya2 en(n2w(w2n b)))(strlit "op")(n2w(w2n b))).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(Yme start x Yce(lower+1)M(Yaa _ _ _ D)U P eq_refl Loop ltac:(lia))as Arena.
pose proof(Placed ev Ev)as Buf.
pose proof Xs as(_& (_&Tl&_) &_).
assert(Facts:forall h,Yj h=Yj(Ya2 en(n2w(w2n b))) ->clock h<=clock(dec_clock x) ->mapped h/\YF h ev/\memory h=memory(dec_clock x) /\xinv ev rec tail l h/\Ycx h bs tx msg fence first((ev,rec)::tail) /\ Yad h ev/\YZ h/\parked_packets h tail/\YfXj start h ev rec tail root stack).
{ intros h En Ch.
assert(Mem:memory h=memory(dec_clock x))by exact(f_equal(@memory 64 _)En).
assert(Gl:globals h=globals(dec_clock x))by exact(f_equal(@globals 64 _)En).
assert(Dom:memaddrs h=memaddrs(dec_clock x))by exact(f_equal(@memaddrs 64 _)En).
assert(Bh:be h=be(dec_clock x))by exact(f_equal(@be 64 _)En).
assert(MG:Yx h=Yx(dec_clock x))by(unfold Yx;rewrite Mem,Gl;reflexivity).
assert(Cdh:panSem.code h=panSem.code(dec_clock x))by exact(f_equal(@panSem.code 64 _)En).
split;[split;[rewrite Cdh;exact(proj1 Mx)|rewrite Dom;exact(proj2 Mx)]|].
split;[unfold YF in*;rewrite Gl;exact Ev|split;[exact Mem|split;[exact(YfR(dec_clock x)h root stack ev rec tail l Nest MG Dom Xs)|]]].
split;[exact(Yib(dec_clock x)h _ _ _ _ _ _ Mem Gl Dom Bh Cc)|split;[exact(Yem(dec_clock x)h ev MG Buf)|]].
split;[unfold YZ,YaH in*;rewrite Gl;exact Arena|split;[exact(YfRc(dec_clock x)h root stack ev rec tail Nest Tl Mem Pk)|]].
exact(YfXk start(dec_clock x)h ev rec tail root stack MG Ch(conj L(conj Nest(conj Spill(conj Launch Banks))))). }
destruct(YhL en u _ kk(proj1 Men)Bn Call W2)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(Yerp YR(dec_clock x)(Ya2 en(n2w(w2n b)))z(w2n b)rv Op(proj1 Men)Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
destruct(YfXz(w2n b)Op)as(f0&Kind&Fb).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(Yas _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
pose proof(Ya7 _ _ _ _ _ _ _ _ AtH Step HRun)as Ty.
assert(SF:Yj y=Yj t)by(rewrite End;exact HEnd).
destruct(YfXv input ctxt s0 k h t f0 root stack ev rec tail l bs tx msg fence first value lower D Kind RootG Mh Nest Geo(Writers h f0 ev rec tail l RootG Kind)Xh Chn Bfh Bah Pkh Xbh(fun en' R=>Fits h f0 en' ev RootG Kind Evh R)P1(P2 ev rec tail) (Yaa _ _ _ D)U P ltac:(lia)HRun)as[Rj|Full].
+destruct Rj as(Xt&Ct&Ot).
assert(MGy:Yx y=Yx t)by(unfold Yx;rewrite(f_equal(@memory 64 _)SF:memory y=memory t),(f_equal(@globals 64 _)SF:globals y=globals t);reflexivity).
pose proof(YfR t y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)SF)Xt)as Xy.
pose proof(Yib t y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)SF)(f_equal(@be 64 _)SF)Ct)as Cy.
assert(Oy:Yeu(dec_clock x)y ev rec)by(intros a A;rewrite(f_equal fst MGy:memory y=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
exact(YfX5 start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
+exact(YfXx start t y bs tx msg fence first SF ltac:(lia)Full).
- destruct(YfXy YR(dec_clock x)(Ya2 en(n2w(w2n b)))z(w2n b)exn Op(proj1 Men)Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
destruct(YfXz(w2n b)Op)as(f0&Kind&Fb).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(Yas _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
destruct(YfXw start h t f0 root stack ev rec tail l bs tx msg fence first exn Kind Cs0 RootG Mh Nest(Writers h f0 ev rec tail l RootG Kind)Xh Chn Bfh Bah HRun)as(Xt&Ct&Ot).
lazymatch type of Handler with evaluate(_,?st)=_=>set(uu:=st)in*end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run Men).
assert(Mu:mapped uu)by exact Mz.
assert(MGu:Yx uu=Yx t).
{ exact(f_equal(@Yx _)HEnd). }
assert(Du:memaddrs uu=memaddrs t)by exact(f_equal(@memaddrs 64 _)HEnd).
assert(Bu:be uu=be t)by exact(f_equal(@be 64 _)HEnd).
pose proof(YfR t uu root stack ev rec tail l Nest MGu Du Xt)as Xu.
pose proof(Yib t uu _ _ _ _ _ _(f_equal fst MGu)(f_equal snd MGu)Du Bu Ct)as Cu.
assert(Ou:Yeu(dec_clock x)uu ev rec)by(intros a A;rewrite(f_equal fst MGu:memory uu=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
assert(Er:FLOOKUP(locals uu)(strlit "err")=Some exn).
{ unfold uu;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(YfY0(dec_clock x)uu u root stack ev rec tail l bs tx msg fence first exn Mu Nest Xu Cu Ou Er Handler)as(Xo&Co&Oo).
assert(MGy:Yx y=Yx u)by exact(f_equal(@Yx _)End).
pose proof(YfR u y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)End)Xo)as Xy.
pose proof(Yib u y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Co)as Cy.
assert(Oy:Yeu(dec_clock x)y ev rec)by(intros a A;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Oo a A)).
exact(YfX5 start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
Qed.
Import Qkh.
Import QbS QEx Qkz QPT Qj5 Qaw QaP Qb7 QR7 QfP QdX QT QN QU Qcf Qbc QaQ Qap QaG QeG QaH QJ.
Import Qby ProtectedGlobal Qad.
Import Qam Qaa QbK Qaq QaV Qac QgH QaF Qao Qaj Qa7 QwK.
Import Qbe Qae Q4N QeY Qhb QfB QBh Qbu QbJ Qa2 Qvj Qbp Qai QG QY Qah QQ Qay QCW Qey QoY Qbr Qcm QoL Qs7.
Import FrameIterationWork QdM.
Import Qfp QuZ QbEN Qgp QlP Qa3 QbCW Q1E QbD Qar Qcc QfW Ql5 QXc.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
  End QbFS.
Module QbFT.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import Qa3C Qab.
Local Opaque Yi.
Definition YfY1:=strlit "new_account_charged".
Fixpoint fee_test(p:prog 64):bool:=match p with|panLang.Skip=>true|If _ a b=>fee_test a&&fee_test b|DecCall k _ _ _ q=>bool_decide(k<>YfY1) &&fee_test q|Seq(Assign Local k(Const one)) (Call(Some(None,None))f[Const amount])=>bool_decide(k=YfY1) &&bool_decide(one=n2w 1) &&bool_decide(f=strlit "charge_state_gas") &&bool_decide(amount=n2w 183600) |_=>false end.
Fixpoint new_account_test(p:prog 64):option(prog 64):=match p with|Dec k _ e q=>if bool_decide(k=YfY1)then match e,q with Const w,Seq test _=>if bool_decide(w=n2w 0)then Some test else None|_,_=>None end else new_account_test q|DecCall _ _ _ _ q|Seq _ q=>new_account_test q|_=>None end.
End QbFT.
Module QzG.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import Qa3C Qab.
Local Opaque Yi.
Import QbFT QaM QJ QkO.
Definition call_root:=Yh guestFn_op_call.
Definition fee_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=YfY1)|_=>false end.
Definition Yy0:exp 64:=Cmp NotEqual(Var Local(strlit "insufficient")) (Const(n2w 0)).
Definition Yb8(p:prog 64):=match p with Seq(If(Cmp NotEqual(Var Local k)_)_ _)_=>bool_decide(k=strlit "insufficient")|_=>false end.
End QzG.
Module Q0m.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaC QbC QaZ Qaa.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX Qc0 QaN.
Definition YfY2(x:mlstring)(e:exp 64)(lo hi:N):option(N*N):=match e with|panLang.Const c=>Some(w2n c,w2n c) |Op asm.Add[Var Local y;panLang.Const c]=>if bool_decide(y=x) && (hi+w2n c<?dimword 64)then Some(lo+w2n c,hi+w2n c)else None|_=>None end.
Fixpoint vrange(x:mlstring)(p:prog 64)(lo hi:N){struct p}:option(N*N):=match p with|Seq a b=>match vrange x a lo hi with Some(l,h)=>vrange x b l h|None=>None end|If _ a b=>match vrange x a lo hi,vrange x b lo hi with Some(l1,h1),Some(l2,h2)=>Some(N.min l1 l2,N.max h1 h2)|_,_=>None end|Dec y _ _ b=>if bool_decide(y=x)then None else vrange x b lo hi|DecCall y _ _ _ b=>if bool_decide(y=x)then None else vrange x b lo hi|Assign Local y e=>if bool_decide(y=x)then YfY2 x e lo hi else Some(lo,hi) |_=>if QaN.framed x p then Some(lo,hi)else None end.
  Fixpoint pvrange(x:mlstring)(mk:prog 64->bool)(p:prog 64)(lo hi:N){struct p}:option(N*N):=if mk p then Some(lo,hi)else match p with|Seq a b=>match vrange x a lo hi with Some(l,h)=>pvrange x mk b l h|None=>None end|Dec y _ e b=>if bool_decide(y=x)then match e with panLang.Const c=>pvrange x mk b(w2n c)(w2n c)|_=>None end else pvrange x mk b lo hi|DecCall y _ _ _ b=>if bool_decide(y=x)then None else pvrange x mk b lo hi|_=>None end.
Lemma YfY3 {F}(s t:state 64 F)k y:k<>y ->FLOOKUP(locals(YcX s t k))y=FLOOKUP(locals t)y.
Proof. intros N;unfold YcX;cbn[set_locals locals];rewrite YcMM;destruct(decide(k=y));[contradiction|reflexivity]. Qed.
Lemma YfY4(y x:mlstring):bool_decide(y=x)=false ->y<>x.
Proof. intros B E;subst;rewrite(proj2(bool_decide_spec(x=x))eq_refl)in B;discriminate B. Qed.
Lemma YfY5 {F}(s:state 64 F)x e lo hi l h v:YfY2 x e lo hi=Some(l,h) ->eval s e=Some v ->(forall w,Ya s x w ->lo<=w2n w<=hi) ->forall w,v=ValWord w ->l<=w2n w<=h.
Proof.
intros A Ev Pre w ->;destruct e;cbn[YfY2]in A;try discriminate A.
- injection A as<- <-;cbn[eval]in Ev;injection Ev as Ew;subst;lia.
- repeat(lazymatch type of A with context[match ?z with _=>_ end]=>destruct z eqn:?;try discriminate A end).
match goal with B:(bool_decide(_=x) &&_)%bool=true|- _=>apply andb_true_iff in B as(B1&B2)end.
apply bool_decide_spec in B1;subst;apply N.ltb_lt in B2.
injection A as<- <-.
cbn[eval extra.OPT_MMAP]in Ev;destruct(FLOOKUP(locals s)x)as[[[w1]| |]|]eqn:X;cbn in Ev;try discriminate Ev.
injection Ev as Ew;rewrite(proj1 WORD_ADD_0)in Ew;subst w.
pose proof(Pre w1 X)as R;lazymatch goal with|- _<=w2n(w1+?c)%w<=_=>pose proof(Yq w1(w2n c)ltac:(lia))as Q;rewrite n2w_w2n in Q;rewrite Q;lia end.
Qed.
Ltac range_fallback x V E Pre:=cbn[vrange]in V;destruct(QaN.framed x _)eqn:Fr in V;[injection V as<- <-|discriminate V];intros w W;apply Pre;unfold Ya in*;rewrite<-(QaN.Ybg _ _ Fr _ _ _ E Logic.I);exact W.
Lemma YfY6 {F} x:forall p(s t:state 64 F)lo hi l h,vrange x p lo hi=Some(l,h) ->evaluate(p,s)=(None,t) -> (forall w,Ya s x w ->lo<=w2n w<=hi) ->forall w,Ya t x w ->l<=w2n w<=h.
Proof.
induction p as[|m sh e b IHp|vk m e|m po es|e1 e2|e1 e2|e1 e2|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e b IHp| | |r f es|m sh f es b IHp|f a1 a2 a3 a4|ei e|e|os vk m e|os e1 e2| |m1 m2];intros s t lo hi l h V E Pre.
all:try(range_fallback x V E Pre;fail).
-   cbn[vrange]in V;destruct(bool_decide(m=x))eqn:B in V;[discriminate V|apply YfY4 in B].
destruct(Yd3 _ _ _ _ _ _ E)as(v&u&_&Run& ->).
intros w W;unfold Ya in W;rewrite YfY3 in W by exact B.
apply(IHp _ u lo hi l h V Run);[|exact W].
intros w' W';apply Pre;unfold Ya in*;rewrite Yhx in W' by exact B;exact W'.
-   destruct vk.
+cbn[vrange]in V;destruct(bool_decide(m=x))eqn:B in V.
*apply bool_decide_spec in B;subst m;destruct(Yc5 _ _ _ _ E)as(v&Ev& ->).
intros w W;unfold Ya in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W.
destruct(decide(x=x))as[_|N];[|contradiction N;reflexivity];injection W as ->.
exact(YfY5 s x e lo hi l h _ V Ev Pre w eq_refl).
*injection V as<- <-;apply YfY4 in B;destruct(Yc5 _ _ _ _ E)as(v&Ev& ->).
intros w W;apply Pre;unfold Ya in*;rewrite Yhx in W by exact B;exact W.
+range_fallback x V E Pre.
-   cbn[vrange]in V;destruct(vrange x p1 lo hi)as[[l1 h1]|]eqn:V1 in V;[|discriminate V].
destruct(Ya5 _ _ _ _ E)as(u&E1&E2);exact(IHp2 u t l1 h1 l h V E2(IHp1 s u lo hi l1 h1 V1 E1 Pre)).
-   cbn[vrange]in V;destruct(vrange x p1 lo hi)as[[l1 h1]|]eqn:V1 in V;[|discriminate V].
destruct(vrange x p2 lo hi)as[[l2 h2]|]eqn:V2 in V;[|discriminate V];injection V as<- <-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w0]| |]|];try discriminate E;destruct(negb _).
+intros w W;pose proof(IHp1 s t lo hi l1 h1 V1 E Pre w W);lia.
+intros w W;pose proof(IHp2 s t lo hi l2 h2 V2 E Pre w W);lia.
-   cbn[vrange]in V;destruct(bool_decide(m=x))eqn:B in V;[discriminate V|apply YfY4 in B].
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&u&_&_&_&Body& ->).
intros w W;unfold Ya in W;rewrite YfY3 in W by exact B.
apply(IHp _ u lo hi l h V Body);[|exact W].
intros w' W';apply Pre;unfold Ya in*;rewrite Yhx in W' by exact B;cbn[set_locals locals]in W';exact W'.
Qed.
Lemma YfY7 {F} x mk target(u:state 64 F)p s:caller_path mk target u p s ->forall lo hi l h,pvrange x mk p lo hi=Some(l,h) ->(forall w,Ya s x w ->lo<=w2n w<=hi) ->forall w,Ya u x w ->l<=w2n w<=h.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];intros lo hi l h V Pre;cbn[pvrange]in V.
- destruct target;cbn[pvrange]in V;rewrite Mk in V;injection V as<- <-;exact Pre.
- rewrite Mk in V;destruct(bool_decide(k=x))eqn:B in V.
+apply bool_decide_spec in B;subst k;destruct e;try discriminate V.
apply(IH _ _ l h V);intros w1 W;unfold Ya in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W.
destruct(decide(x=x))as[_|N];[|contradiction N;reflexivity];injection W as ->.
cbn[eval]in Ev;injection Ev as ->;lia.
+apply YfY4 in B;apply(IH _ _ l h V);intros w W;apply Pre;unfold Ya in*;rewrite Yhx in W by exact B;exact W.
- rewrite Mk in V;destruct(vrange x a lo hi)as[[l1 h1]|]eqn:V1 in V;[|discriminate V].
exact(IH l1 h1 l h V(YfY6 x a s mid lo hi l1 h1 V1 Ev Pre)).
- rewrite Mk in V;destruct(bool_decide(k=x))eqn:B in V;[discriminate V|apply YfY4 in B].
apply(IH _ _ l h V);intros w W;apply Pre;unfold Ya in*;rewrite Yhx in W by exact B;cbn[set_locals locals]in W;exact W.
Qed.
  Fixpoint spine_framed(x:mlstring)(mk:prog 64->bool)(p:prog 64):bool:=if mk p then true else match p with|Seq a b=>QaN.framed x a&&spine_framed x mk b|Dec k _ _ b=>negb(bool_decide(k=x)) &&spine_framed x mk b|DecCall k _ _ _ b=>negb(bool_decide(k=x)) &&spine_framed x mk b|_=>true end.
Lemma YfY8 {F} x mk target(u:state 64 F)p s:caller_path mk target u p s ->spine_framed x mk p=true ->FLOOKUP(locals u)x=FLOOKUP(locals s)x.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];intros K;[reflexivity| | |];cbn[spine_framed]in K;rewrite Mk in K;apply andb_true_iff in K as(K1&K2).
- rewrite(IH K2);apply Yhx;apply YcMO in K1;congruence.
- rewrite(IH K2);exact(QaN.Ybg x a K1 _ _ _ Ev Logic.I).
- rewrite(IH K2);rewrite Yhx;[reflexivity|apply YcMO in K1;congruence].
Qed.
End Q0m.
Module QCM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Open Scope N_scope.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import QaC QnC Q4b QP5 QE1.
Import Qbc QaQ QeG QaH FrameIterationWork.
Import Qby.
Import QEx.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qe0 Qjy Qbo Qvj Qqb Ql5 QwK Qgp Qab Q7k.
Import Qmx Qfx Qbe SiteTracker.
Import QGj Qkh.
Import QT QN QU QQ Qap Qa2 Qpy Qa7 QpT QaA Qbl Qaj QJ.
Import MessageFields.
Import QtB QzG QBV Qbf QaM Qcf.
Local Opaque Yi guestAst evaluate dispatcher.
Definition cc_bnd f:=YsO f||bool_decide(f=strlit "u256_is_zero") ||bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "get_account").
Example cc_prefix_checked:Yjk Yns(effect_function cc_bnd 5)(before_mark Yb8(Yh guestFn_op_callcode))=true.
Proof. vm_compute;reflexivity. Qed.
  Definition YL0:=match prefix_target Yb8[] (Yh guestFn_op_callcode)with Some q=>q|None=>panLang.Skip end.
Definition YAh:=match YL0 with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Import QpT QaA Qmx QvE.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YfY9(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[Var Local k;Const c]=>bool_decide(f=strlit "set_retdata") &&bool_decide(k=strlit "empty") &&bool_decide(c=n2w 0) |_=>false end.
Lemma YfYA p:YfY9 p=true ->p=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");Const(n2w 0)].
Proof.
unfold YfY9;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
rewrite !Bool.andb_true_iff in H;destruct H as((H1&H2) &H3);apply bool_decide_spec in H1,H2,H3;subst;reflexivity.
Qed.
Lemma YfYB {F}(x z o:state 64 F)root stack ev rec tail l bs tx msg fence first r:mapped x ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");Const(n2w 0)],x)=(r,z) ->YaX r ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros Mx N(Lx&Cx&Ox)Run Flow.
pose proof(proj1(proj1 Lx))as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEX F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBJ _(Yn9 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");Const(n2w 0)])Ck). }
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
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(YfXD x(set_locals(locals x)u)o root stack ev rec tail l bs tx msg fence first N G D B ltac:(intros a Away;apply Keep;intros i In;apply Away;cbn[Ykg List.In]in*;tauto)Lx Cx Ox)as(L1&C1&O1).
exact(conj L1(conj C1 O1)).
Qed.
Definition YfYC(p:prog 64):bool:=YfY9 p||match p with panLang.Store a e=>YwN Ykg a e|_=>false end.
  Definition cc_pay:=match YL0 with Seq(If _ _ b)_=>b|_=>panLang.Skip end.
Definition YfYD:=match YL0 with Seq _ q=>q|_=>panLang.Skip end.
Example cc_tail_shape:YfYD=QGj.after_started.
Proof. vm_compute;reflexivity. Qed.
Import Qe0 QoD QaL5 Q0m.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YfYE {F} root(start s t:state 64 F)k sh a q:code s=Yi ->reached root start(DecCall k sh(strlit "sat_word")a q)s ->evaluate(DecCall k sh(strlit "sat_word")a q,s)=(None,t) ->exists en last,reached root start q en/\Yx en=Yx s/\code en=Yi/\evaluate(q,en)=(None,last) /\t=YcX s last k.
Proof.
intros C R Run.
destruct(YcIg _ _ _ _ _ _ _ Run)as(en&last&Child&Rq& ->).
assert(Rd:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
assert(MC:Yx en=Yx s/\code en=Yi).
{ inversion Child;subst;[split;[reflexivity|exact C]|].
destruct(YAW s u(strlit "sat_word")a body ls _ _ Rd C H7 H8)as(Mz&Gz).
split;[transitivity(Yx u);[reflexivity|unfold Yx;rewrite Mz,Gz;reflexivity] |transitivity(code u);[reflexivity|rewrite(evaluate_code_invariant _ _ _ _ H8);exact C]]. }
exists en,last;split;[exact(reached_child _ _ _ _ _ _ R Child)|split;[exact(proj1 MC)|split;[exact(proj2 MC)|split;[exact Rq|reflexivity]]]].
Qed.
Import QAQ.
Definition dc_q(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition dc_sh(p:prog 64):=match p with DecCall _ sh _ _ _=>sh|_=>One end.
Definition dc_a(p:prog 64):=match p with DecCall _ _ _ a _=>a|_=>[]end.
Definition call_args(p:prog 64):=match p with panLang.Call _ _ a=>a|_=>[]end.
Example cc_pay_shape:cc_pay=DecCall(strlit "is")(dc_sh cc_pay)(strlit "sat_word")(dc_a cc_pay)(dc_q cc_pay) /\ dc_q cc_pay=DecCall(strlit "isz")(dc_sh(dc_q cc_pay))(strlit "sat_word")(dc_a(dc_q cc_pay))(dc_q(dc_q cc_pay)) /\ dc_q(dc_q cc_pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q cc_pay)))(strlit "sat_word")(dc_a(dc_q(dc_q cc_pay)))(dc_q(dc_q(dc_q cc_pay))) /\ dc_q(dc_q(dc_q cc_pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q cc_pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q cc_pay))))(dc_q(dc_q(dc_q(dc_q cc_pay)))) /\ dc_q(dc_q(dc_q(dc_q cc_pay)))=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(call_args(dc_q(dc_q(dc_q(dc_q cc_pay))))).
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YfYF {F} root(start u m:state 64 F):code u=Yi ->reached root start cc_pay u ->evaluate(cc_pay,u)=(None,m) ->exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag.
Proof.
intros C R Run.
destruct cc_pay_shape as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(YfYE _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& ->).
rewrite E2 in R1,Run1;destruct(YfYE _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& ->).
rewrite E3 in R2,Run2;destruct(YfYE _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3&l3&R3&M3&C3&Run3& ->).
rewrite E4 in R3,Run3;destruct(YfYE _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4&l4&R4&M4&C4&Run4& ->).
rewrite E5 in R4,Run4.
destruct(YdhJ _ _ _ e4 l4 Run4)as(b&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&_&Look&_);rewrite C4 in Look;apply Yap8 in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx e4=Yx u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
rewrite !YfY3 by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
End QCM.
Module QRF.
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
Import Parameters SourceSemantics.
Open Scope N_scope.
Import Qat Qa9.
Import QPT Qj5 Qbp Qa3.
Import Qkz.
Import QCu.
Import QbF Qwz QiK Qil QjF QGo.
Import QR7.
Import QmD QQi.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import QnC Q4b QP5 QE1.
Import Qbc QaQ QeG QaH FrameIterationWork.
Import Qby.
Import QEx.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp Qab.
Import Qbe SiteTracker.
Import QGj Qkh.
Import QT QN QU Qap Qa2 Qpy Qa7 Qbl Qaj Qa5 QG QJ.
Import MessageFields.
Import QSe QzG Qbf QaM QcA Qmx Qf2 Qe0 Q0m Qji QAQ QbFQ QCM QcL.
Local Opaque Yi guestAst evaluate dispatcher.
Example cc_cut:prefix_target Yb8[] (Yh guestFn_op_callcode)=Some YL0/\ YL0=Seq(If Yy0 YAh cc_pay)YfYD/\QcL.falls_through(If Yy0 YAh cc_pay)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Import QSe Qmx Qaj Qbf QAQ QcA Qji.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfYG {F} x f args(s w:state 64 F)tag ex:evaluate(panLang.Call(Some(Some(Local,x),None))f args,s)=(Some(Exception tag ex),w) ->exists b ls rt z,QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag ex),z) /\Yj w=Yj z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag' exn|ev']|];try discriminate E.
- destruct(negb _)in E;[discriminate E|destruct(is_valid_value _ _ _ _);discriminate E].
- injection E as<- <- <-.
exists b,ls,rt,z;split;[exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]|split;[exact Bb|reflexivity]].
Qed.
Definition gen_mark(p:prog 64):bool:=match p with panLang.Call(Some(Some(Local,_),None))f _=>bool_decide(f=strlit "generic_call") |_=>false end.
Example cc_pay_cut:prefix_target gen_mark[]cc_pay=Some(dc_q(dc_q(dc_q(dc_q cc_pay)))) /\ evm_error_free(evm_safe_callee 16)(before_mark gen_mark cc_pay)=true/\arithmetic_read_only(arithmetic_reader 5)(before_mark gen_mark cc_pay)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YfYH {F} root(start u m:state 64 F)err:code u=Yi ->reached root start cc_pay u ->evaluate(cc_pay,u)=(Some(Exception evm_tag err),m) ->exists en mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yj m=Yj mid.
Proof.
intros C R Run.
destruct cc_pay_cut as(CutG&Safe&RO).
destruct cc_pay_shape as(_&_&_&_&E5).
destruct(YDG _ _ _ CutG _ _ _ _ _ _ R Run)as[Early|(v&last&Path&Site&Bind)].
{ exfalso;exact(YBJ _(Yn9 16)(before_mark gen_mark cc_pay)Safe u m err C Early). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YdJ _(Yb3 5)_ RO u pre None C Exec)as Keep.
rewrite E5 in Bind,Site.
destruct(YfYG _ _ _ v last _ _ Bind)as(b&ls&rt&zz&Entry&Body&SF).
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Site),<-(YlT _ _ _ _ R);exact C).
pose proof Entry as(vs&_&Look&_);rewrite Cv in Look;apply Yap8 in Look;subst b.
exists(set_locals ls(dec_clock v)),zz;split;[exact(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx v=Yx u);rewrite<-Data;exact Keep|split;[exact Body|rewrite Exit;exact SF]].
Qed.
Lemma Y2x {F}(s t:state 64 F)r:Ya s(strlit "started")(n2w 1) ->evaluate(QGj.after_started,s)=(r,t) ->exists v,r=Some(panSem.Return v).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[QGj.after_started evaluate_body]in E.
rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as<- _;eexists;reflexivity.
Qed.
  End QRF.
Module QV1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Open Scope N_scope.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import QnC Q4b QP5 QE1.
Import QbI Qbc QaQ QeG QaH FrameIterationWork.
Import Qby.
Import Qaq.
Import QEx.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qe0 Qjy Qbo Qvj Qqb Ql5 QwK Qgp Qab Qa4 Q4p QO8.
Import QAB QrZ Qg0 Qli Qmx Qfx QbK Qbe SiteTracker.
Import Qkh.
Import QT QN QQ Qap Qa2 Qpy Qa7 Qbl Qaj Qak Qac Qbv Qco Qaa QG QJ.
Import MessageFields.
Import Qf2 QtB QzG QBV QjM Qbf QaM Qcf.
Local Opaque Yi guestAst evaluate dispatcher.
Import QCM.
Local Opaque Yi guestAst evaluate dispatcher.
Import QN QT QJ QPP QG QQh Qow Qaq Quj QbX Qak QCu QQ Qcs QtL QVW Qa3 Qab.
Import QbI Qkz.
Import FrameIterationWork Qbc.
Import Qbo Qa9G Qa2 Qcf Qap QF7.
Import Qa4 QUj ProtectedGlobal Qa3C Qaj.
Import QCM Q3r.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YEm f:=cc_bnd f||bool_decide(f=strlit "is_account_alive") ||bool_decide(f=strlit "charge_state_gas").
Example call_prefix_checked:Yjk Yns(effect_function YEm 5)(before_mark Yb8(Yh guestFn_op_call))=true.
Proof. vm_compute;reflexivity. Qed.
Example credit_writes_checked:List.forallb(YbOV(Ydz[strlit "min"])[64;72;192])[strlit "min"]=true/\ List.forallb(preserves_key(strlit "ev")4)[strlit "min"]=true/\ bound_frame_writes(Ydz[strlit "min"])[64;72;192](Yh guestFn_credit_state_gas_refund)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YHt {F}(s t:state 64 F)ev body leaves r:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->List.forallb(YbOV(Ydz leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->bound_frame_writes(Ydz leaves)[64;72;192]body=true ->YqZ body=true ->evaluate(body,s)=(r,t) ->forall addr,(forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros C Ev Calls Globals Slots CW Run addr Far.
pose proof(YbOU _ s ev _ _ addr C Ev(YA1 _ _ Globals)(YbOW _ _ Calls)Slots Far)as Safe.
exact(Yh0 _ _ _ C Safe(_,s)(reached_root _ _)CW _ _ Run).
Qed.
Example charge_cw:YqZ(Yh guestFn_charge_state_gas)=true.
Proof. vm_compute;reflexivity. Qed.
Example credit_cw:YqZ(Yh guestFn_credit_state_gas_refund)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma charge_lookup:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfYI:FLOOKUP Yi(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfYJ {F}(x z:state 64 F)r:code x=Yi ->evaluate(Yh guestFn_charge_state_gas,x)=(r,z) ->globals z=globals x.
Proof. intros C Run;apply fmap_eq_flookup;intro k;exact(YbU k _(YbM k 4)(Yh guestFn_charge_state_gas)ltac:(vm_compute;reflexivity)x z r C Run). Qed.
Lemma YfYK {F}(x z:state 64 F)r:code x=Yi ->evaluate(Yh guestFn_credit_state_gas_refund,x)=(r,z) ->globals z=globals x.
Proof. intros C Run;apply fmap_eq_flookup;intro k;exact(YbU k _(YbM k 4)(Yh guestFn_credit_state_gas_refund)ltac:(vm_compute;reflexivity)x z r C Run). Qed.
  Lemma YfYL {F} root(start o:state 64 F)rt0 stack ev rec tail l bs tx msg fence first f ps body sh leaves:mapped start ->nested_frames rt0 stack((ev,rec)::tail) ->FLOOKUP Yi f=Some(ps,(body,sh)) ->List.forallb(YbOV(Ydz leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->bound_frame_writes(Ydz leaves)[64;72;192]body=true ->YqZ body=true -> (forall(x z:state 64 F)r,code x=Yi ->evaluate(body,x)=(r,z) ->globals z=globals x) ->forall site args,YJ site f args ->YcR root start(rjb o ev rec tail l bs tx msg fence first)site f args.
Proof.
intros M N Fn Calls Glob Slots CW GK site args Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof Ix as((Lx&_) &_);pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaK _ _ _ N)as((Fe&_) &_).
pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(YHt(set_locals ls(dec_clock x))z ev body leaves r(proj1 Mx)Ev Calls Glob Slots CW Body)as Keep.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
apply(YfXL x z o rt0 stack ev rec tail l bs tx msg fence first N(GK(set_locals ls(dec_clock x))z r(proj1 Mx)Body)D B);[|exact Ix].
intros a A;apply Keep;intros i I E;subst a.
destruct A as[A|[A|(j&J&E)]]; [rewrite Off in A by(cbn in I;intuition lia);lia|rewrite Off in A by(cbn in I;intuition lia);cbn in I;intuition lia|apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in I,J;intuition lia);cbn in I,J;intuition lia].
Qed.
  Theorem YfYM {F}(start e y o:state 64 F)root stack ev rec tail l bs tx msg fence first r:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->nested_frames root stack((ev,rec)::tail) -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(rjb o ev rec tail l bs tx msg fence first)site f args) ->rjb o ev rec tail l bs tx msg fence first e ->evaluate(before_mark Yb8(Yh guestFn_op_call),e)=(r,y) ->YaX r ->rjb o ev rec tail l bs tx msg fence first y.
Proof.
intros Cs Root M N Writers Ie Run Flow.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(Q:=rjb o ev rec tail l bs tx msg fence first).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E D B;exact(YfXK o x z root stack ev rec tail l bs tx msg fence first N E D B)).
assert(Check:Yjk Yns(effect_function YEm 5)(before_mark Yb8(Yh guestFn_op_call))=true)by exact call_prefix_checked.
refine(YCA _ e Q T _(Yqm _ _ Q T YEm _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Lx&Cx&Ox) &Bf&Ba).
pose proof(proj1(proj1(proj1 Lx)))as Ev.
unfold YEm,cc_bnd,YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Al]|Cg].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
destruct(YfHY _ e root stack ev rec tail l bs tx msg fence first M N site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj(conj Lz(conj Cz Oz))(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
destruct(YfHY _ e root stack ev rec tail l bs tx msg fence first M N site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj(conj Lz(conj Cz Oz))(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(YfXL x z o root stack ev rec tail l bs tx msg fence first N Gl D B0);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YfXN start x z o site' root stack ev rec tail l bs tx msg fence first args p ls rt r0 Cs Root' Here' Mx N Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydz Yh4(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account") ||bool_decide(strlit "get_account"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;left;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Al;subst f.
assert(Wa:(Ydz Yh4(strlit "is_account_alive") ||bool_decide(strlit "is_account_alive"=strlit "get_account") ||bool_decide(strlit "is_account_alive"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "is_account_alive")args Wa ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Cg;subst f.
exact(YfYL _ e o root stack ev rec tail l bs tx msg fence first(strlit "charge_state_gas")_ _ _ YbOb M N charge_lookup(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw YfYJ site args Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YfXM x z o root stack ev rec tail l bs tx msg fence first _ _ r0 Sp N Ix Body Fl).
Qed.
End QV1.
Module QbFU.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qak.
Import Qkh QEx Qkz QPT Qj5 QaP Qa3 QR7 Qvr Qa7 QwK.
Import Qbe.
Import FrameIterationWork.
Import QBh Qbu Qgp Qa2 Qvj Qbp QG.
Import SourceSemantics.
Import QT QN QU QdS Qap Qab QdH.
Import asm.
Import QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap Qa7 QN QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qmv Qe0 Qjy SiteTracker Qvj Qqb.
Import Ql5 QwK Qgp Qab QT QN QU Qap Qa2 Qpy Qa7 QaM Qak QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qbu Qap Qwz QiK QbCI Qil QjF QN QT QJ.
Open Scope N_scope.
Import QbFQ QbF.
Import FrameIterationWork Qbc Qft.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qak QU QJ QT QN Qab QDZ Q6z QCU QdS Qbc FrameIterationWork Qft.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaQ QeG QaH Qby.
Import QEx Qkz QPT Qj5 QR7 Qvr.
Import Qbp.
Import QdS QdH QmZ.
Import QaP Qf0 QpE.
Import Qbe QnC Q4b QP5 QE1.
Import QV0 Qkh.
Import Qg2 QBh Qmv Qe0 Qjy Qvj Qqb QwK QU Qpy Qa7 QaM Qak QG.
Import ProtectedGlobal Qat Qa9.
Import Qbu Qap Qwz QiK QbCI Qil QjF QN QT QJ QbFQ QbF Qbc Qft Qa2.
Import FrameIterationWork.
Import Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qpy Qat Qa9.
Import Qbc QeG QaH Qby.
Import Qak QPT Qj5 Qbp QG Qa3.
Import QaQ Qkz.
Import QCU.
Import QCu.
Import QbF Qwz QiK QbCI Qil QjF.
Import QEx.
Import QR7 Qvr.
Import FrameIterationWork.
Import QmD QQi.
Import QdS QdH QmZ.
Import QaP Qf0 QpE QJ.
Import QU Qap Qa7 QN QT QnC Q4b QP5 QE1 Qa2.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp Qab.
Import Qbe SiteTracker.
Import Qkh.
Import MessageFields.
Import QaM Qe0 Q0m.
Import QbFQ.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfYN {F} root(start s z:state 64 F)op ret:op=241 \/op=242 \/op=244 \/op=250 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->exists en t value,reached root start(Yh(Yax op))en/\ Yj en=Yj s/\evaluate(Yh(Yax op),en)=(Some(panSem.Return value),t) /\Yj z=Yj t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf(Y05 op)))).
{ destruct Op as[->|[->|[->| ->]]];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YH3 _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yl2 _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(YrT _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Fn:FLOOKUP Yi(Y05 op)=Some([], (Yh(Yax op),One))).
{ destruct Op as[->|[->|[->| ->]]];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(Y05 op)[](Yh(Yax op))ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.
Lemma YfYO {F} root(start s z:state 64 F)op exn:op=241 \/op=242 \/op=244 \/op=250 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->exists en t,reached root start(Yh(Yax op))en/\ Yj en=Yj s/\evaluate(Yh(Yax op),en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf(Y05 op)))).
{ destruct Op as[->|[->|[->| ->]]];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YH3 _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yl2 _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yi(Y05 op) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yi(Y05 op)=Some([], (Yh(Yax op),One))).
{ destruct Op as[->|[->|[->| ->]]];vm_compute;reflexivity. }
assert(Entry:QJ.entry_call s(Y05 op)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=Yh(Yax op)).
{ assert(Look:lookup_code(code s)(Y05 op)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yal _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh(Yax op),en))as[[res|]u]eqn:Body in Run; [destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+exact(conj eq_refl(conj Body eq_refl)).
Qed.
    End QbFU.
Module QFJ.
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
Import Parameters SourceSemantics.
Open Scope N_scope.
Import Qat Qa9.
Import QPT Qj5 Qai Qbp Qa3.
Import Qkz.
Import QCu.
Import QbF QaI QCG Qwz QiK Qil QjF QdI Quw QGo.
Import QR7.
Import QDP.
Import QbEN Q6B QbFP QmD QQi.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import QnC Q4b QP5 QE1.
Import QbI Qbc QaQ QeG QaH FrameIterationWork.
Import Qby.
Import Qaq.
Import QEx.
Import Qfa Qbu QwM QaV.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QdM QBh QCw Qmv Qjy Qbo Qhh Qvj Qqb Ql5 QwK Qgp Qab Qa4 Q4p QO8.
Import QbD Qfx QbK Qbe SiteTracker.
Import QGj Qey Qkh.
Import QT QN QU QQ Qap Qa2 Qpy Qa7 Qbl Qaj QmC Qbr Qa5 Qak Qac QY Qar Qaa QG QJ.
Import MessageFields.
Import QSe QzG QBV QjM Qbf QaM QcA Qcf Qmx Qf2 Qe0 QoD Q0m Qji QAQ QbFQ QtB QCM QRF QV1 QcL QaB QbP Qbb Qbk.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YLX:=match prefix_target Yb8[] (Yh guestFn_op_call)with Some q=>q|None=>panLang.Skip end.
Definition YCZ:=match YLX with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition Yvi:=match YLX with Seq(If _ _ b)_=>b|_=>panLang.Skip end.
Definition YfYP:=match YLX with Seq _ q=>q|_=>panLang.Skip end.
Example call_tail_shape:YfYP=QGj.after_started.
Proof. vm_compute;reflexivity. Qed.
Import QdH QcL QmZ.
Import QaP Qf0 QpE.
Import QnC Q4b QP5 QE1.
Import QaQ QeG QaH Qby.
Import QEx.
Import Qfa Qbu QwM.
Import QV0.
Import Qg2 QdM QBh QCw Qmv Qe0 Qjy Qhh Qvj Qqb Ql5 QwK Qgp Q4p QO8 QaB.
Import QbD Qmx Qfx QbK Qbe SiteTracker.
Import QGj Qey Qkh.
Import Qpy Qa7 Qbl QmC Qa5 Qbb Qac Qar Qaa.
Import MessageFields.
Import QSe Qf2 Qji Qbk QtB QzG QBV QjM Qbf QaM QcA.
Import QN QT QJ QU QPP QG QQh Qow Qaq Quj QbX Qak QCu QbP QQ Qcs QtL QVW QY Qa3 Qab.
Import QaV QbI Qkz.
Import FrameIterationWork Qbc.
Import Qbo Qa9G Qa2 Qcf Qbr Qap QF7.
Import Qa4 QUj ProtectedGlobal Qa3C Qaj.
Import QCM.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfYQ {F} root(start o:state 64 F)rt0 stack ev rec tail l bs tx msg fence first f ps body sh leaves:mapped start ->nested_frames rt0 stack((ev,rec)::tail) ->FLOOKUP Yi f=Some(ps,(body,sh)) ->List.forallb(YbOV(Ydz leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->bound_frame_writes(Ydz leaves)[64;72;192]body=true ->YqZ body=true -> (forall(x z:state 64 F)r,code x=Yi ->evaluate(body,x)=(r,z) ->globals z=globals x) ->forall site args,YJ site f args ->YcR root start(rj_inv o ev rec tail l bs tx msg fence first)site f args.
Proof.
intros M N Fn Calls Glob Slots CW GK site args Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof Ix as(Lx&Cx&Ox);pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaK _ _ _ N)as((Fe&_) &_).
pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(YHt(set_locals ls(dec_clock x))z ev body leaves r(proj1 Mx)Ev Calls Glob Slots CW Body)as Keep.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Kp:forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory z a=memory(set_locals ls(dec_clock x))a).
{ intros a A;apply Keep;intros i I E;subst a.
destruct A as[A|[A|(j&J&E)]]; [rewrite Off in A by(cbn in I;intuition lia);lia|rewrite Off in A by(cbn in I;intuition lia);cbn in I;intuition lia|apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in I,J;intuition lia);cbn in I,J;intuition lia]. }
destruct(YfXJ x z o rt0 stack ev rec tail l bs tx msg fence first N(GK(set_locals ls(dec_clock x))z r(proj1 Mx)Body)D B Kp Lx Cx Ox)as(L1&C1&O1).
exact(conj L1(conj C1 O1)).
Qed.
Definition YfYR f:=YcN f||bool_decide(f=strlit "credit_state_gas_refund").
Example call_reject_checked:Yjk YfYC(effect_function YfYR 5)YCZ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfYS {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first r:mapped s ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(YCZ,s)=(r,t) ->YaX r ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Qs Run Flow.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E D B;exact(YXN o x y root stack ev rec tail l bs tx msg fence first N E D B)).
assert(Calls:forall site f args,YfYR f=true ->YJ site f args ->YcR YCZ s Q site f args).
{ intros site f args Sb Here x p ls rt r0 z At Ix Enter Body Fl.
unfold YfYR in Sb;apply Bool.orb_true_iff in Sb as[Se|Cr].
2:{ apply bool_decide_spec in Cr;subst f.
exact(YfYQ _ s o root stack ev rec tail l bs tx msg fence first(strlit "credit_state_gas_refund")_ _ _[strlit "min"]M N YfYI(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw YfYK site args Here x p ls rt r0 z At Ix Enter Body Fl). }
destruct Ix as(Lx&Cx&Ox).
destruct(YfHY YCZ s root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yli YCZ s o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
refine(YCA YCZ s Q Transfer _(Yqm YCZ s Q Transfer YfYR Calls M 5)M YfYC _ YCZ call_reject_checked s r t(reached_root _ _)Qs Run Flow).
intros q Sp x r0 z At Ix Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YfYC in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
- apply YfYA in Rc;subst q.
exact(YfYB x z o root stack ev rec tail l bs tx msg fence first r0 Mx N Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _;reflexivity. }
subst r0;exact(YfXE x z o root stack ev rec tail l bs tx msg fence first _ _ Sp N Ix Body).
Qed.
Example call_pay_shape:Yvi=DecCall(strlit "is")(dc_sh Yvi)(strlit "sat_word")(dc_a Yvi)(dc_q Yvi) /\ dc_q Yvi=DecCall(strlit "isz")(dc_sh(dc_q Yvi))(strlit "sat_word")(dc_a(dc_q Yvi))(dc_q(dc_q Yvi)) /\ dc_q(dc_q Yvi)=DecCall(strlit "os")(dc_sh(dc_q(dc_q Yvi)))(strlit "sat_word")(dc_a(dc_q(dc_q Yvi)))(dc_q(dc_q(dc_q Yvi))) /\ dc_q(dc_q(dc_q Yvi))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q Yvi))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q Yvi))))(dc_q(dc_q(dc_q(dc_q Yvi)))) /\ dc_q(dc_q(dc_q(dc_q Yvi)))=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(call_args(dc_q(dc_q(dc_q(dc_q Yvi))))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfYT {F} root(start u m:state 64 F):code u=Yi ->reached root start Yvi u ->evaluate(Yvi,u)=(None,m) ->exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag.
Proof.
intros C R Run.
destruct call_pay_shape as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(YfYE _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& ->).
rewrite E2 in R1,Run1;destruct(YfYE _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& ->).
rewrite E3 in R2,Run2;destruct(YfYE _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3&l3&R3&M3&C3&Run3& ->).
rewrite E4 in R3,Run3;destruct(YfYE _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4&l4&R4&M4&C4&Run4& ->).
rewrite E5 in R4,Run4.
destruct(YdhJ _ _ _ e4 l4 Run4)as(b&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&_&Look&_);rewrite C4 in Look;apply Yap8 in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx e4=Yx u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
rewrite !YfY3 by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
Example Y41:prefix_target Yb8[] (Yh guestFn_op_call)=Some YLX/\ YLX=Seq(If Yy0 YCZ Yvi)YfYP/\QcL.falls_through(If Yy0 YCZ Yvi)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example call_pay_cut:prefix_target gen_mark[]Yvi=Some(dc_q(dc_q(dc_q(dc_q Yvi)))) /\ evm_error_free(evm_safe_callee 16)(before_mark gen_mark Yvi)=true/\arithmetic_read_only(arithmetic_reader 5)(before_mark gen_mark Yvi)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfYU {F} root(start u m:state 64 F)err:code u=Yi ->reached root start Yvi u ->evaluate(Yvi,u)=(Some(Exception evm_tag err),m) ->exists en mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yj m=Yj mid.
Proof.
intros C R Run.
destruct call_pay_cut as(CutG&Safe&RO).
destruct call_pay_shape as(_&_&_&_&E5).
destruct(YDG _ _ _ CutG _ _ _ _ _ _ R Run)as[Early|(v&last&Path&Site&Bind)].
{ exfalso;exact(YBJ _(Yn9 16)(before_mark gen_mark Yvi)Safe u m err C Early). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YdJ _(Yb3 5)_ RO u pre None C Exec)as Keep.
rewrite E5 in Bind,Site.
destruct(YfYG _ _ _ v last _ _ Bind)as(b&ls&rt&zz&Entry&Body&SF).
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Site),<-(YlT _ _ _ _ R);exact C).
pose proof Entry as(vs&_&Look&_);rewrite Cv in Look;apply Yap8 in Look;subst b.
exists(set_locals ls(dec_clock v)),zz;split;[exact(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx v=Yx u);rewrite<-Data;exact Keep|split;[exact Body|rewrite Exit;exact SF]].
Qed.
Theorem call_op input ctxt s0 k(e t:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->nested_frames root stack((ev,rec)::tail) ->Ykn ev rec tail -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->xinv ev rec tail l e ->Ycx e bs tx msg fence first((ev,rec)::tail) ->Yad e ev ->YZ e ->parked_packets e tail ->YfXj start e ev rec tail root stack -> (forall en,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en ->Yjb en ev) -> (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS en a) -> (forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) -> (f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yah r ->YFL u bs tx msg fence first((ev,rec)::tail) ->YFL t' bs tx msg fence first((ev,rec)::tail)) ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower<=clock t ->YfXm(fun _ _=>True)start ->evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) ->rj_inv e ev rec tail l bs tx msg fence first t \/Yw9 start t bs tx msg fence first.
Proof.
intros D start Root M N Geo Writers Le Ce Bfe Bae Pke Xbe Fits P1 P2 Addr U Pw Cut Prot Run.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct Y41 as(Cut0&Sh&FT).
destruct(Yhh _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjb e ev rec tail l bs tx msg fence first e)by(split;[split;[exact Le|split;[exact Ce|intros a _;reflexivity]]|exact(conj Bfe Bae)]).
pose proof(YfYM start e pre e root stack ev rec tail l bs tx msg fence first None Cs Root M N Writers Ie Exec Logic.I)as Ipre.
assert(Iu:rjb e ev rec tail l bs tx msg fence first u).
{ apply(YfXK e pre u root stack ev rec tail l bs tx msg fence first N(eq_sym Data)); [rewrite(Qbb.YbH _ _ _ _ Site),(proj1(evaluate_invariants _ _ _ _ Exec));reflexivity|rewrite(Qbk.reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec))));reflexivity|exact Ipre]. }
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaG _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
pose proof(YI _ _ _ _ Run M)as Mt.
assert(Tail_rj:rj_inv e ev rec tail l bs tx msg fence first m ->rj_inv e ev rec tail l bs tx msg fence first t).
{ intro Im;pose proof(YuY m last e root stack ev rec tail l bs tx msg fence first QGj.after_started 1 _ started_tail_checked Mm N Im TailRun Logic.I)as Il.
apply(YXN e last t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)Exit)|exact(f_equal(@be 64 _)Exit)|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last),(f_equal(@globals 64 _)Exit:globals t=globals last);reflexivity. }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail_rj(YfYS u m e root stack ev rec tail l bs tx msg fence first None Mu N(proj1 Iu)IfRun Logic.I)).
- destruct(YfYT _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
assert(Ien:rjb e ev rec tail l bs tx msg fence first en).
{ apply(YfXK e u en root stack ev rec tail l bs tx msg fence first N MGen); [rewrite(Qbb.YbH _ _ _ _ Inner),(Qbb.YbH _ _ _ _ Site);reflexivity|rewrite(Qbk.reached_byte_order _ _ _ _ Inner),(Qbk.reached_byte_order _ _ _ _ Site);reflexivity|exact Iu]. }
pose proof Ien as((Len&Cen&Oen) &_&Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as At.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QGj.started_skip m last ret Hs TailRun)as Lm.
assert(Ft:Yj t=Yj mid)by(rewrite Exit,Lm;exact SFm).
pose proof(Ya7 _ _ _ _ _ _ _ _ Inner Run Call)as Tm.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:forall a,w2n ev+280<=w2n a ->memory en a=memory e a).
{ intros a A;apply Oen;split;[right;exact A|intro E;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia]. }
pose proof Le as(_& (_&Tl&_) &_).
pose proof(YfRb e en root stack ev rec tail N Tl Pke High)as Pken.
destruct Xbe as(_&_&Sp&La&Pb).
destruct(YZa start e en root stack ev rec tail N Sp La(Yas _ _ _ _ Inner)Oen)as(Spn&Lan).
assert(Xbn:YfXj start en ev rec tail root stack).
{ split;[exact(proj1 Len)|split;[exact N|split;[exact Spn|split;[exact Lan|]]]].
rewrite(YfEb e en root stack ev rec tail N High);exact Pb. }
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D At(or_introl eq_refl))as(empty&Empty).
exact(YfXu input ctxt s0 k e t en mid root stack ev rec tail l bs tx msg fence first lower empty D At Geo N Ien Pken Call Ft Mt Tm P1 P2 Addr U Pw Cut Empty(Fits en Inner)Xbn Prot).
+left.
destruct(YfXI en mid root stack ev rec tail l bs tx msg fence first flag Men N Len Cen Call F1)as(_&Lm&Cm&Om).
assert(Im:rj_inv e ev rec tail l bs tx msg fence first mid)by(split;[exact Lm|split;[exact Cm|intros a A;rewrite(Om a A);exact(Oen a A)]]).
apply Tail_rj.
apply(YXN e mid m root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)SFm)|exact(f_equal(@be 64 _)SFm)|exact Im].
unfold Yx;rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),(f_equal(@globals 64 _)SFm:globals m=globals mid);reflexivity.
Qed.
Theorem YfYV {F}(start e t:state 64 F)root stack ev rec tail l bs tx msg fence first exn:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->nested_frames root stack((ev,rec)::tail) -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->xinv ev rec tail l e ->Ycx e bs tx msg fence first((ev,rec)::tail) ->Yad e ev ->YZ e ->evaluate(Yh guestFn_op_call,e)=(Some(Exception(strlit "EvmErr")exn),t) ->rj_inv e ev rec tail l bs tx msg fence first t.
Proof.
intros Cs Root M N Writers Le Ce Bfe Bae Run.
destruct Y41 as(Cut0&Sh&FT).
assert(Ie:rjb e ev rec tail l bs tx msg fence first e)by(split;[split;[exact Le|split;[exact Ce|intros a _;reflexivity]]|exact(conj Bfe Bae)]).
destruct(YDG _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ exact(proj1(YfYM start e t e root stack ev rec tail l bs tx msg fence first _ Cs Root M N Writers Ie Early eq_refl)). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfYM start e pre e root stack ev rec tail l bs tx msg fence first None Cs Root M N Writers Ie Exec Logic.I)as Ipre.
assert(Iu:rjb e ev rec tail l bs tx msg fence first u).
{ apply(YfXK e pre u root stack ev rec tail l bs tx msg fence first N(eq_sym Data)); [rewrite(Qbb.YbH _ _ _ _ Site),(proj1(evaluate_invariants _ _ _ _ Exec));reflexivity|rewrite(Qbk.reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec))));reflexivity|exact Ipre]. }
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
assert(ToT:forall x,Yj last=Yj x ->rj_inv e ev rec tail l bs tx msg fence first x ->rj_inv e ev rec tail l bs tx msg fence first t).
{ intros x SF Ix;assert(SF':Yj t=Yj x)by(rewrite Exit;exact SF).
apply(YXN e x t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)SF')|exact(f_equal(@be 64 _)SF')|exact Ix].
unfold Yx;rewrite(f_equal(@memory 64 _)SF':memory t=memory x),(f_equal(@globals 64 _)SF':globals t=globals x);reflexivity. }
assert(ToM:forall x y,Yj y=Yj x ->rj_inv e ev rec tail l bs tx msg fence first x ->rj_inv e ev rec tail l bs tx msg fence first y).
{ intros x y SF Ix.
apply(YXN e x y root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)SF)|exact(f_equal(@be 64 _)SF)|exact Ix].
unfold Yx;rewrite(f_equal(@memory 64 _)SF:memory y=memory x),(f_equal(@globals 64 _)SF:globals y=globals x);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjb e ev rec tail l bs tx msg fence first x ->child_arena x rec).
{ intros x((Lx&_) &_&Ar).
pose proof Lx as(Sx&_).
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Gen:forall en,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en ->Yx en=Yx u ->rjb e ev rec tail l bs tx msg fence first en).
{ intros en Inner MGen.
apply(YfXK e u en root stack ev rec tail l bs tx msg fence first N MGen); [rewrite(Qbb.YbH _ _ _ _ Inner),(Qbb.YbH _ _ _ _ Site);reflexivity|rewrite(Qbk.reached_byte_order _ _ _ _ Inner),(Qbk.reached_byte_order _ _ _ _ Site);reflexivity|exact Iu]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&IfRun&TailRun)|(_&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:rj_inv e ev rec tail l bs tx msg fence first m ->rj_inv e ev rec tail l bs tx msg fence first t).
{ intro Im;apply(ToT last eq_refl).
exact(YuY m last e root stack ev rec tail l bs tx msg fence first QGj.after_started 1 _ started_tail_checked Mm N Im TailRun eq_refl). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+exact(Tail(YfYS u m e root stack ev rec tail l bs tx msg fence first None Mu N(proj1 Iu)IfRun Logic.I)).
+destruct(YfYT _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
*subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y2x m last _ Hs TailRun)as(v&Bad);discriminate Bad.
*pose proof(Gen en Inner MGen)as Ien.
pose proof Ien as((Len&Cen&Oen) &_).
destruct(YfXI en mid root stack ev rec tail l bs tx msg fence first flag(path_mapped _ _ _ _ M Inner)N Len Cen Call F1)as(_&Lm&Cm&Om).
assert(Im:rj_inv e ev rec tail l bs tx msg fence first mid)by(split;[exact Lm|split;[exact Cm|intros a A;rewrite(Om a A);exact(Oen a A)]]).
exact(Tail(ToM mid m SFm Im)).
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+exact(ToT last eq_refl(YfYS u last e root stack ev rec tail l bs tx msg fence first _ Mu N(proj1 Iu)IfThrow eq_refl)).
+destruct(YfYU _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en&mid&Inner&MGen&GT&SF).
pose proof(Gen en Inner MGen)as Ien.
pose proof Ien as(_&_&Aen).
exact(ToT mid SF(YfXT en mid e root stack ev rec tail l bs tx msg fence first exn(path_mapped _ _ _ _ M Inner)N Aen(Ca en Ien)(proj1 Ien)GT)).
Qed.
End QFJ.
Module QbFV.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qcf Qbc QaQ Qap QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qam QbK Qaq QaV Qac Qaj.
Import Qkh Qbr QbS QEx Qkz QPT Qj5 Qaw QaP Qb7 Qa3 QR7 QaF Qao Qa7 QwK.
Import Qbe.
Import FrameIterationWork Qcm.
Import Qhb QBh Qbu QdM QbEN Qgp Qar QbJ Qa2 Qvj Qbp Qcc Qai QG QY Qah QQ Qay QCW Qey QoY.
Import SourceSemantics.
Import QT QN QU Qam Qap Qab QdH.
Import asm.
Import QmZ.
Import QaP Qao Qay Qf0 QpE QJ.
Import Qbe Qam QU Qap Qa7 QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 QbJ.
Import Qbu QwM QaV QaG.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QdU QdM QBh.
Import Qcf Qmv Qe0 QbK Qjy SiteTracker Qvj Qqb.
Import QbD Ql5 QwK QaF Qgz QoY Qgp Qab Qey Qao Qay QT QN Qam QU QQ Qap Qa2 Qpy Qa7 QaM Qbl Qaj Qbr Qac QY Qar Qah QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import QbD Qab Qaj Qbu Qap Qwz QiK QwM Qil QjF QdI QaV QN QT QJ QaG QY Qac Qaq QoY Qey QQ.
Open Scope N_scope.
Import QbFQ QtB Q6B Qgz QaF QlP Qbr QbF QaI QCW.
Import QbS FrameIterationWork Qbc Qft.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbFS Qgz.
Import QU QJ QT QN QQ Qab Qbc QaF FrameIterationWork Qft QY QbS.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaQ QeG QaH Qby.
Import QEx Qkz QPT Qj5 Qaw QR7.
Import Qhb Qbp Qai.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import Qbe QnC Q4b QP5 QE1.
Import QV0 Qkh.
Import Qg2 QdU QBh Qmv Qe0 Qjy Qvj Qqb QwK Qam QU Qpy Qa7 QaM Qbl Qah QG.
Import ProtectedGlobal Qat Qa9.
Import Qaj Qbu Qap Qwz QiK QwM Qil QjF QdI QaV QN QT QJ QaG QY Qac Qaq QoY Qey QQ QbFQ QtB Q6B Qgz QbF QaI QCW QbS Qbc Qft QjM QbK Qcf QCG Qa2 QbJ QaF Qao Qay Qb7 Qbr Qcm QoL.
Import FrameIterationWork QdM.
Import Qfp QuZ QbEN Qgp QlP Qa3 QbCW Q1E QbD Qar Qcc QfW Ql5 QXc.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qpy Qat Qa9.
Import Qbc QeG QaH Qby.
Import QbS QPT Qj5 Qcc Qai Qbp QG Qaw Qah Qb7 Qa3.
Import QaQ Qkz.
Import QCu.
Import QbF QaI QCG Qwz QiK Qil QjF QdI Qaq.
Import QEx.
Import QR7.
Import FrameIterationWork Qcm.
Import Qhb.
Import QbEN Q6B QmD QQi.
Import QCW QdH QmZ.
Import QaP Qao Qf0 QpE QJ.
Import Qam QU Qap Qa7 QN QT QnC Q4b QP5 QE1 QbJ Qa2.
Import Qbu QwM QaV.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QdM QBh Qmv QQ Qjy Qvj Qqb Qac QY Ql5 QwK QaF Qgz QoY Qgp Qab Qay Qbr.
Import Qar QbD QbK Qbe SiteTracker.
Import Qey Qkh.
Import MessageFields QaG.
Import QdU QjM QaM Qcf Qe0 Q0m.
Import QbFQ QtB Qaj QzG Qbl.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qpy Qbl Qat Qa9.
Import QeG QaH Qby.
Import QPT Qj5 Qcc Qai Qbp Qaw Qah Qb7.
Import QaQ.
Import QbF QaI QCG Qwz QiK Qil QjF QdI.
Import QEx.
Import QR7.
Import Qcm Qhb.
Import QbEN Q6B QmD QQi.
Import QCW QdH QmZ.
Import QaP Qao Qf0 QpE.
Import Qa7 QnC Q4b QP5 QE1.
Import Qbu QwM.
Import QV0.
Import Qg2 QdM QBh Qmv Qjy Qvj Qqb Qac Ql5 QwK Qgz QoY Qgp Qay.
Import Qar QbD QbK Qbe SiteTracker.
Import Qey Qkh.
Import MessageFields QaG.
Import QdU QzG QjM QaM Qe0 Q0m QbFQ QtB.
Import QN QT QJ QU QPP QG QQh Qow Qaq Quj QbX QCu QQ Qcs QtL QVW QY Qa3 QbS Qab.
Import QaV Qkz.
Import FrameIterationWork Qbc QaF.
Import Qa9G Qft Qa2 Qcf Qbr Qap Qam QF7.
Import ProtectedGlobal Qa3C Qaj QbJ.
Import QbFU QFJ.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem call_step input ctxt s0 k lower bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall s,reached QG.entry_call start Yce s ->mapped s ->Yaz4 s) -> (forall(h:state 64 HostMemory.HostMemory)ev rec tail l,reached QG.entry_call start(Yh guestFn_op_call)h ->forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))h(rjb h ev rec tail l bs tx msg fence first)site f args) -> (forall(h:state 64 HostMemory.HostMemory)en ev,reached QG.entry_call start(Yh guestFn_op_call)h ->YF h ev ->reached(Yh guestFn_op_call)h(Yh guestFn_generic_call)en ->Yjb en ev) ->YfXm(fun _ _=>True)start -> (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS en a) -> (forall ev rec tail(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) -> (f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yah r ->YFL u bs tx msg fence first((ev,rec)::tail) ->YFL t' bs tx msg fence first((ev,rec)::tail)) ->forall(x y:state 64 HostMemory.HostMemory)j pc(b:word 8),reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower+1<=clock y ->Yw9 start x bs tx msg fence first ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->w2n b=241 ->(forall ev,YF(dec_clock x)ev ->Yad(dec_clock x)ev) ->Yw9 start y bs tx msg fence first.
Proof.
intros D start U P Layout Writers Fits Prot P1 P2 x y j pc b Loop On Step Time Live W NC Pc Fetch Op Placed.
assert(Op4:w2n b=241 \/w2n b=242 \/w2n b=244 \/w2n b=250)by(left;exact Op).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Cs0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yfo x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(evaluate_clock _ _ _ _ Step)as Clk;change(clock y<=clock x-1)in Clk.
pose proof(YfX3 start x bs tx msg fence first Live)as Rd.
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&Banks).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaC(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &Pk).
pose proof(CR ev rec tail Cs)as Cc.
assert(Geo:Ykn ev rec tail).
{ apply(Layout x Loop(path_mapped _ _ _ _ M Loop));exact(conj Ev(conj Cur(Yhj(dec_clock x)x ev rec _ eq_refl Spill))). }
destruct(Ym9(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YiD(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Bn:eval en Yar=Some(ValWord(n2w(w2n b))))by(change(eval en Yar=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
pose proof(Yk6 YR(dec_clock x)(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Step W NC Pc)as SiteL.
destruct(Yaz YA Yz en)as(kk&W2).
pose proof(Yjn _(dec_clock x)en u _(proj1 Men)SiteL Bn Call)as DL.
assert(Hop:Ya(Ya2 en(n2w(w2n b)))(strlit "op")(n2w(w2n b))).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(Yme start x Yce(lower+1)M(Yaa _ _ _ D)U P eq_refl Loop ltac:(lia))as Arena.
pose proof(Placed ev Ev)as Buf.
pose proof Xs as(_& (_&Tl&_) &_).
assert(Facts:forall h,Yj h=Yj(Ya2 en(n2w(w2n b))) ->clock h<=clock(dec_clock x) ->mapped h/\YF h ev/\memory h=memory(dec_clock x) /\xinv ev rec tail l h/\Ycx h bs tx msg fence first((ev,rec)::tail) /\ Yad h ev/\YZ h/\parked_packets h tail/\YfXj start h ev rec tail root stack).
{ intros h En Ch.
assert(Mem:memory h=memory(dec_clock x))by exact(f_equal(@memory 64 _)En).
assert(Gl:globals h=globals(dec_clock x))by exact(f_equal(@globals 64 _)En).
assert(Dom:memaddrs h=memaddrs(dec_clock x))by exact(f_equal(@memaddrs 64 _)En).
assert(Bh:be h=be(dec_clock x))by exact(f_equal(@be 64 _)En).
assert(MG:Yx h=Yx(dec_clock x))by(unfold Yx;rewrite Mem,Gl;reflexivity).
assert(Cdh:panSem.code h=panSem.code(dec_clock x))by exact(f_equal(@panSem.code 64 _)En).
split;[split;[rewrite Cdh;exact(proj1 Mx)|rewrite Dom;exact(proj2 Mx)]|].
split;[unfold YF in*;rewrite Gl;exact Ev|split;[exact Mem|split;[exact(YfR(dec_clock x)h root stack ev rec tail l Nest MG Dom Xs)|]]].
split;[exact(Yib(dec_clock x)h _ _ _ _ _ _ Mem Gl Dom Bh Cc)|split;[exact(Yem(dec_clock x)h ev MG Buf)|]].
split;[unfold YZ,YaH in*;rewrite Gl;exact Arena|split;[exact(YfRc(dec_clock x)h root stack ev rec tail Nest Tl Mem Pk)|]].
exact(YfXk start(dec_clock x)h ev rec tail root stack MG Ch(conj L(conj Nest(conj Spill(conj Launch Banks))))). }
destruct(YhL en u _ kk(proj1 Men)Bn Call W2)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(YfYN YR(dec_clock x)(Ya2 en(n2w(w2n b)))z(w2n b)rv Op4(proj1 Men)Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
assert(Fb:Yh(Yax(w2n b))=Yh guestFn_op_call)by(rewrite Op;reflexivity).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(Yas _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
pose proof(Ya7 _ _ _ _ _ _ _ _ AtH Step HRun)as Ty.
assert(SF:Yj y=Yj t)by(rewrite End;exact HEnd).
destruct(call_op input ctxt s0 k h t root stack ev rec tail l bs tx msg fence first value lower D RootG Mh Nest Geo(Writers h ev rec tail l RootG)Xh Chn Bfh Bah Pkh Xbh(fun en' R=>Fits h en' ev RootG Evh R)P1(P2 ev rec tail) (Yaa _ _ _ D)U P ltac:(lia)Prot HRun)as[Rj|Full].
+destruct Rj as(Xt&Ct&Ot).
assert(MGy:Yx y=Yx t)by(unfold Yx;rewrite(f_equal(@memory 64 _)SF:memory y=memory t),(f_equal(@globals 64 _)SF:globals y=globals t);reflexivity).
pose proof(YfR t y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)SF)Xt)as Xy.
pose proof(Yib t y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)SF)(f_equal(@be 64 _)SF)Ct)as Cy.
assert(Oy:Yeu(dec_clock x)y ev rec)by(intros a A;rewrite(f_equal fst MGy:memory y=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
exact(YfX5 start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
+exact(YfXx start t y bs tx msg fence first SF ltac:(lia)Full).
- destruct(YfYO YR(dec_clock x)(Ya2 en(n2w(w2n b)))z(w2n b)exn Op4(proj1 Men)Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
assert(Fb:Yh(Yax(w2n b))=Yh guestFn_op_call)by(rewrite Op;reflexivity).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(Yas _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
destruct(YfYV start h t root stack ev rec tail l bs tx msg fence first exn Cs0 RootG Mh Nest(Writers h ev rec tail l RootG)Xh Chn Bfh Bah HRun)as(Xt&Ct&Ot).
lazymatch type of Handler with evaluate(_,?st)=_=>set(uu:=st)in*end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run Men).
assert(Mu:mapped uu)by exact Mz.
assert(MGu:Yx uu=Yx t).
{ exact(f_equal(@Yx _)HEnd). }
assert(Du:memaddrs uu=memaddrs t)by exact(f_equal(@memaddrs 64 _)HEnd).
assert(Bu:be uu=be t)by exact(f_equal(@be 64 _)HEnd).
pose proof(YfR t uu root stack ev rec tail l Nest MGu Du Xt)as Xu.
pose proof(Yib t uu _ _ _ _ _ _(f_equal fst MGu)(f_equal snd MGu)Du Bu Ct)as Cu.
assert(Ou:Yeu(dec_clock x)uu ev rec)by(intros a A;rewrite(f_equal fst MGu:memory uu=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
assert(Er:FLOOKUP(locals uu)(strlit "err")=Some exn).
{ unfold uu;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(YfY0(dec_clock x)uu u root stack ev rec tail l bs tx msg fence first exn Mu Nest Xu Cu Ou Er Handler)as(Xo&Co&Oo).
assert(MGy:Yx y=Yx u)by exact(f_equal(@Yx _)End).
pose proof(YfR u y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)End)Xo)as Xy.
pose proof(Yib u y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Co)as Cy.
assert(Oy:Yeu(dec_clock x)y ev rec)by(intros a A;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Oo a A)).
exact(YfX5 start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
Qed.
  End QbFV.
Module Q6b.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM Qay QbM QSF.
Open Scope N_scope.
Import finite_map.
Import QN QJ.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QT QaM Qay QbM QSF QN QJ Qab QGj Qap.
Local Opaque evaluate source_work Yi Yh.
Definition YjM(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "generic_create") |_=>false end.
Definition create_args:=match prefix_target YjM[] (Yh guestFn_op_create)with Some(DecCall _ _ _ a _)=>a|_=>[]end.
Example create_cut:prefix_target YjM[] (Yh guestFn_op_create)=Some(DecCall(strlit "started")One(strlit "generic_create")create_args after_started).
Proof. vm_compute;reflexivity. Qed.
Lemma YfYW:FLOOKUP Yi(strlit "generic_create")=Some((match guestFn_generic_create with Function f=>params f|_=>[]end),(Yh guestFn_generic_create,One)).
Proof. vm_compute;reflexivity. Qed.
  End Q6b.
Module QbFW.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbl QT QaM QbM QSF.
Open Scope N_scope.
Import finite_map.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import QnC Q4b QP5 QE1.
Import Qbc QaQ QeG QaH FrameIterationWork.
Import Qby.
Import QEx.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp Qab.
Import Qfx Qbe SiteTracker.
Import Qkh.
Import QT QN Qap Qa2 Qpy Qa7 Qbl QJ.
Import MessageFields.
Import QtB QBV QaM Qe0 Q0m QCM Q6b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import QnC Q4b QP5 QE1.
Import Qbc QaQ QeG QaH FrameIterationWork.
Import Qby.
Import QEx.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp Qab.
Import Qfx Qbe SiteTracker.
Import Qkh.
Import QT QN Qap Qa2 Qpy Qa7 Qbl QJ.
Import MessageFields.
Import QtB QBV QaM Qe0 Q0m QCM Q6b.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YfYX f:=bool_decide(f=strlit "require_not_static") ||bool_decide(f=strlit "extend_memory_cost1") ||bool_decide(f=strlit "words_of").
Definition YfYY f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "compute_contract_address").
Definition YfYZ f:=cc_bnd f||YfYX f||YfYY f.
Example create_prefix_checked:Yjk Yns(effect_function YfYZ 5)(before_mark YjM(Yh guestFn_op_create))=true.
Proof. vm_compute;reflexivity. Qed.
  End QbFW.
Module Qkq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import QnC Q4b QP5 QE1.
Import Qbc QaQ QeG QaH FrameIterationWork.
Import Qby.
Import QEx.
Import Qfa Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp Qab.
Import Qfx Qbe SiteTracker.
Import Qkh.
Import QT QN Qap Qa2 Qpy Qa7 Qbl Qaj QJ.
Import MessageFields.
Import QtB QBV QaM Qcf Qe0 Q0m.
Import asm.
Import Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import QaQ.
Import MessageFields.
Import QbF Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 Qa7 QwK Qvj Qbe Qgp QBh Qbu QmD QQi.
Import QbFQ QtB.
Import QN QT QJ QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qa9G Qa2 Qcf Qap QF7.
Import ProtectedGlobal Qa3C Qaj.
Import QCM.
Import Base.
Import Qbl QT QaM QbM QSF QN QJ QCM.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import QCM.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YfYa(g:funname)(p:prog 64):bool:=match p with Seq(If _(Seq(panLang.Call _ f _)_)panLang.Skip)_=>bool_decide(f=g) |_=>false end.
Definition gc_wr f:=bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "warm_address") ||bool_decide(f=strlit "is_account_alive") ||bool_decide(f=strlit "account_deployable") ||bool_decide(f=strlit "increment_nonce").
Definition gc_bnd f:=YcN f||bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "credit_state_gas_refund") ||gc_wr f.
Definition YfYb(p:prog 64):bool:=YfYC p||match p with panLang.Store a e=>YwN[64;72;184]a e|_=>false end.
Definition Yby:=Yh guestFn_generic_create.
Definition gc_m1:=YfYa(strlit "stack_push").
Definition gc_m2:=YfYa(strlit "increment_nonce").
Definition gc_t1:=match prefix_target gc_m1[]Yby with Some q=>q|None=>panLang.Skip end.
Definition gc_c1:=match gc_t1 with Seq(If c _ _)_=>c|_=>panLang.Const(n2w 0)end.
Definition YfYc:=match gc_t1 with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition Ygg:=match gc_t1 with Seq _ b=>b|_=>panLang.Skip end.
Definition gc_t2:=match prefix_target gc_m2[]Ygg with Some q=>q|None=>panLang.Skip end.
Definition gc_c2:=match gc_t2 with Seq(If c _ _)_=>c|_=>panLang.Const(n2w 0)end.
Definition gc_col:=match gc_t2 with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition YcK:=match gc_t2 with Seq _ b=>b|_=>panLang.Skip end.
Example gc_cut1:prefix_target gc_m1[]Yby=Some gc_t1/\gc_t1=Seq(If gc_c1 YfYc panLang.Skip)Ygg.
Proof. split;vm_compute;reflexivity. Qed.
Example gc_cut2:prefix_target gc_m2[]Ygg=Some gc_t2/\gc_t2=Seq(If gc_c2 gc_col panLang.Skip)YcK.
Proof. split;vm_compute;reflexivity. Qed.
Example gc_checked:Yjk YfYb(effect_function gc_bnd 5)(before_mark gc_m1 Yby)=true/\ Yjk YfYb(effect_function gc_bnd 5)YfYc=true/\ Yjk YfYb(effect_function gc_bnd 5)(before_mark gc_m2 Ygg)=true/\ Yjk YfYb(effect_function gc_bnd 5)gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
    Lemma Ykm {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->Yj t=Yj s ->rj_inv o ev rec tail l bs tx msg fence first s ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N E I.
apply(YXN o s t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)E)|exact(f_equal(@be 64 _)E)|exact I].
unfold Yx;rewrite(f_equal(@memory 64 _)E:memory t=memory s),(f_equal(@globals 64 _)E:globals t=globals s);reflexivity.
Qed.
      End Qkq.
Module QVx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import QnC Q4b QP5 QE1.
Import Qbc QaQ QeG QaH FrameIterationWork.
Import Qby.
Import QEx.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp Qab.
Import Qbe SiteTracker.
Import Qkh.
Import QT QN Qap Qa2 Qpy Qa7 Qak QG QJ.
Import MessageFields.
Import QaM Qe0 Q0m.
Import asm.
Import Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import QaQ.
Import MessageFields.
Import QbF Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 Qa7 QwK Qvj Qbe Qgp QBh Qbu QmD QQi.
Import QbFQ.
Import QN QT QJ QPP QG QQh Qow Quj QbX Qak QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qa9G Qa2 Qap QF7.
Import ProtectedGlobal Qa3C.
Import Base.
Import QT QaM QbM QSF QN QJ Q6b.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Q6b Qkq.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma dcall_ret {F} k sh f args q(s w:state 64 F)r:evaluate(DecCall k sh f args q,s)=(Some(panSem.Return r),w) ->exists b ls rt z v w',QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ shape_of v=sh/\shape_of v=rt/\ evaluate(q,set_var k v(set_locals(locals s)z))=(Some(panSem.Return r),w') /\Yj w=Yj w'.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag' exn|ev']|];try discriminate E.
destruct(andb _ _)eqn:Sb in E;[|discriminate E].
apply Bool.andb_true_iff in Sb as(S1&S2);apply bool_decide_spec in S1,S2.
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(q,_))as[r' w']eqn:Q;injection E as -> <-.
exists b,ls,rt,z,v,w';split;[exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]|split;[exact Bb|split;[exact S1|split;[exact S2|split;[exact Q|reflexivity]]]]].
Qed.
Lemma YfYd {F} k sh f args q(s w:state 64 F)tag ex:evaluate(DecCall k sh f args q,s)=(Some(Exception tag ex),w) ->exists b ls rt z,QJ.entry_call s f args b ls rt/\ ((evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag ex),z) /\Yj w=Yj z) \/exists v w',evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\shape_of v=sh/\shape_of v=rt/\ evaluate(q,set_var k v(set_locals(locals s)z))=(Some(Exception tag ex),w') /\Yj w=Yj w').
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
assert(En:QJ.entry_call s f args b ls rt)by(exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]).
destruct o as[[| | | |v|tag' exn|ev']|];try discriminate E.
- destruct(andb _ _)eqn:Sb in E;[|discriminate E].
apply Bool.andb_true_iff in Sb as(S1&S2);apply bool_decide_spec in S1,S2.
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(q,_))as[r' w']eqn:Q;injection E as -> <-.
exists b,ls,rt,z;split;[exact En|right;exists v,w';split;[exact Bb|split;[exact S1|split;[exact S2|split;[exact Q|reflexivity]]]]].
- injection E as<- <- <-.
exists b,ls,rt,z;split;[exact En|left;split;[exact Bb|reflexivity]].
Qed.
Lemma YfYe {F}(u:state 64 F)b ls rt:code u=Yi ->QJ.entry_call u(strlit "generic_create")create_args b ls rt ->b=Yby.
Proof. intros C(vs&_&Look&_);exact(Yal _ _ _ _ _ _ _ _ _ C YfYW Look). Qed.
Lemma frame_set_var {F}(z:state 64 F)k v l:Yj(set_var k v(set_locals l z))=Yj z.
Proof. reflexivity. Qed.
    End QVx.
Module QbFX.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qak.
Import Qkh QEx Qkz QPT Qj5 QaP Qa3 QR7 Qvr Qa7 QwK.
Import Qbe.
Import FrameIterationWork.
Import QBh Qbu Qgp Qa2 Qvj Qbp QG.
Import SourceSemantics.
Import QT QN QU QdS Qap Qab QdH.
Import asm.
Import QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap Qa7 QN QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qmv Qe0 Qjy SiteTracker Qvj Qqb.
Import Ql5 QwK Qgp Qab QT QN QU Qap Qa2 Qpy Qa7 QaM Qak QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qbu Qap Qwz QiK QbCI Qil QjF QN QT QJ.
Open Scope N_scope.
Import QbFQ QbF.
Import FrameIterationWork Qbc Qft.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qak QU QJ QT QN Qab QDZ Q6z QCU QdS Qbc FrameIterationWork Qft.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaQ QeG QaH Qby.
Import QEx Qkz QPT Qj5 QR7 Qvr.
Import Qbp.
Import QdS QdH QmZ.
Import QaP Qf0 QpE.
Import Qbe QnC Q4b QP5 QE1.
Import QV0 Qkh.
Import Qg2 QBh Qmv Qe0 Qjy Qvj Qqb QwK QU Qpy Qa7 QaM Qak QG.
Import ProtectedGlobal Qat Qa9.
Import Qbu Qap Qwz QiK QbCI Qil QjF QN QT QJ QbFQ QbF Qbc Qft Qa2.
Import FrameIterationWork.
Import Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qpy Qat Qa9.
Import Qbc QeG QaH Qby.
Import Qak QPT Qj5 Qbp QG Qa3.
Import QaQ Qkz.
Import QCU.
Import QCu.
Import QbF Qwz QiK QbCI Qil QjF.
Import QEx.
Import QR7 Qvr.
Import FrameIterationWork.
Import QmD QQi.
Import QdS QdH QmZ.
Import QaP Qf0 QpE QJ.
Import QU Qap Qa7 QN QT QnC Q4b QP5 QE1 Qa2.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp Qab.
Import Qbe SiteTracker.
Import Qkh.
Import MessageFields.
Import QaM Qe0 Q0m.
Import QbFQ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qpy Qat Qa9.
Import QeG QaH Qby.
Import QPT Qj5 Qbp.
Import QaQ.
Import QCU.
Import QbF Qwz QiK QbCI Qil QjF.
Import QEx.
Import QR7 Qvr.
Import QmD QQi.
Import QdS QdH QmZ.
Import QaP Qf0 QpE.
Import Qa7 QnC Q4b QP5 QE1.
Import Qbu.
Import QV0.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp.
Import Qbe SiteTracker.
Import Qkh.
Import MessageFields.
Import QaM Qe0 Q0m QbFQ.
Import QN QT QJ QU QPP QG QQh Qow Quj QbX Qak QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import QDZ.
Import Qa9G Q6z Qft Qa2 Qap QF7.
Import ProtectedGlobal Qa3C.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfYf {F} root(start s z:state 64 F)op ret:op=240 \/op=245 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->exists en t value,reached root start(Yh(Yax op))en/\ Yj en=Yj s/\evaluate(Yh(Yax op),en)=(Some(panSem.Return value),t) /\Yj z=Yj t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf(Y05 op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YH3 _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yl2 _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(YrT _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Fn:FLOOKUP Yi(Y05 op)=Some([], (Yh(Yax op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(Y05 op)[](Yh(Yax op))ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.
Lemma YfYg {F} root(start s z:state 64 F)op exn:op=240 \/op=245 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->exists en t,reached root start(Yh(Yax op))en/\ Yj en=Yj s/\evaluate(Yh(Yax op),en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf(Y05 op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YH3 _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yl2 _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yi(Y05 op) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yi(Y05 op)=Some([], (Yh(Yax op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Entry:QJ.entry_call s(Y05 op)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=Yh(Yax op)).
{ assert(Look:lookup_code(code s)(Y05 op)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yal _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh(Yax op),en))as[[res|]u]eqn:Body in Run; [destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+exact(conj eq_refl(conj Body eq_refl)).
Qed.
    End QbFX.
Module QbFY.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qfx Qak.
Import Qkh QEx Qkz QPT Qj5 QaP Qa3 QR7 Qa7 QwK.
Import Qbe.
Import FrameIterationWork.
Import QBh Qbu Qgp Qa2 Qvj Qbp QG.
Import SourceSemantics.
Import QT QN Qap Qab QdH.
Import asm.
Import QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QN QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qmv Qe0 QBV Qjy SiteTracker Qvj Qqb.
Import Qfx Ql5 QwK Qgp Qab QT QN Qap Qa2 Qpy Qa7 QaM Qbl Qak QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qbu Qap Qwz QiK Qil QjF QN QT QJ QGo.
Open Scope N_scope.
Import QbFQ QtB QbF.
Import FrameIterationWork Qbc.
Local Opaque Yi guestAst evaluate dispatcher.
Import QCM.
Import Qak QJ QT QN Qab Qbc FrameIterationWork.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaQ QeG QaH Qby.
Import QEx Qkz QPT Qj5 QR7.
Import Qbp.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import Qbe QnC Q4b QP5 QE1.
Import QV0 Qkh.
Import Qg2 QBh Qmv Qe0 QBV Qjy Qvj Qqb Qfx QwK Qpy Qa7 QaM Qbl Qak QG.
Import ProtectedGlobal Qat Qa9.
Import Qbu Qap Qwz QiK Qil QjF QN QT QJ QGo QbFQ QtB QbF Qbc Qa2.
Import FrameIterationWork.
Import Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qpy Qat Qa9.
Import Qbc QeG QaH Qby.
Import Qak QPT Qj5 Qbp QG Qa3.
Import QaQ Qkz.
Import QCu.
Import QbF Qwz QiK Qil QjF QGo.
Import QEx.
Import QR7.
Import FrameIterationWork.
Import QmD QQi.
Import QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qap Qa7 QN QT QnC Q4b QP5 QE1 Qa2.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp Qab.
Import Qfx Qbe SiteTracker.
Import QGj Qkh.
Import MessageFields.
Import QBV QaM Qe0 Q0m.
Import QbFQ QtB QCM Qbl.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qpy Qbl Qat Qa9.
Import QeG QaH Qby.
Import QPT Qj5 Qbp.
Import QaQ.
Import QbF Qwz QiK Qil QjF QGo.
Import QEx.
Import QR7.
Import QmD QQi.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import Qa7 QnC Q4b QP5 QE1.
Import Qbu.
Import QV0.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp.
Import Qfx Qbe SiteTracker.
Import QGj Qkh.
Import MessageFields.
Import QBV QaM Qe0 Q0m QbFQ QtB.
Import QN QT QJ QPP QG QQh Qow Quj QbX Qak QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qa9G Qa2 Qap QF7.
Import ProtectedGlobal Qa3C.
Import QCM.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qkq QbFW Q6b.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YfYh:=match prefix_target YjM[] (Yh guestFn_op_create2)with Some(DecCall _ _ _ a _)=>a|_=>[]end.
Example create2_cut:prefix_target YjM[] (Yh guestFn_op_create2)=Some(DecCall(strlit "started")One(strlit "generic_create")YfYh after_started).
Proof. vm_compute;reflexivity. Qed.
Definition YfYi f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "compute_create2_contract_address").
Definition YfYj f:=cc_bnd f||YfYX f||YfYi f.
Example create2_prefix_checked:Yjk Yns(effect_function YfYj 5)(before_mark YjM(Yh guestFn_op_create2))=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YfYk {F}(u:state 64 F)b ls rt:code u=Yi ->QJ.entry_call u(strlit "generic_create")YfYh b ls rt ->b=Yby.
Proof. intros C(vs&_&Look&_);exact(Yal _ _ _ _ _ _ _ _ _ C YfYW Look). Qed.
  End QbFY.
Module QFc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab QdH QZ.
Import asm.
Import QmZ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe Qap Qau QZ Qa7 Qaa QN QT QnC.
Import Parameters SourceSemantics.
Import QaZ Qab Q4b QaS QP5.
Import SourceAllocation.
Import QE1 Qmi Qbu Qau Qa2 QwM Qb1.
Import QT QN Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import QZ QbQ QEx Qa2.
Import Qbu QwM Qau QaS QaG Qmi.
Import Qby.
Import Qbe Qa7 Qwd Qbv.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QdM QBh QX4.
Import Qmv Qe0 Qjy SiteTracker Qgp Qvj Qqb.
Import Qaa Ql5 QwK Qb1.
Import SourceSemantics.
Import Qab.
Import SiteTracker.
Import QT QN QZ Qap Qpy QaZ QaM Qbv Qaa QbQ QJ.
Import MessageFields QaG.
Import Qkh Qa7 QEx Qwd QwK Qkz QPT Qj5 QaP Qa3 QR7 QX4 Qbe QaS Qb1.
Import FrameIterationWork.
Import QBh Qmi Qau Qbu QdM Qgp Qa2 Qvj Qbp.
Import SourceSemantics Parameters.
Import Qat Qa9 Qwz QiK Qil QjF.
Import Qfp Qgp QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import QwM.
Import Qvj Qbv QaQ Qa7.
Import Qaa.
Import MessageFields.
Import QbF Qwd Qb1 QaG.
Import QE1 Q4b QaS Qbu QmD QQi QdM.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QN QT QJ QPP QQh Qow Quj QbX QZ QCu QbQ Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qa9G Qa2 Qap QF7.
Import ProtectedGlobal Qa3C.
Import QBh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition frame_keys:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
  Lemma YKu {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->YaE s ev rec ->YaE t ev rec.
Proof.
intros(Lo&Roof&_)Gap Gk Mem((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i Small;unfold Yl;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YF;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia));rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite !Gk by(cbn;tauto);split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yl t rec off=Yl s rec off).
{ intros off Small;apply Mem;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in*.
change(Y2n(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !K by lia.
Qed.
  Lemma YfYl {F}(x y:state 64 F)root stack ev rec tail l(sp:word 64):nested_frames root stack((ev,rec)::tail) ->memaddrs y=memaddrs x -> (forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall low,YaJ low(globals x) ->YaJ low(globals y)) ->w2n sp<=w2n rec ->(forall a,w2n sp<=w2n a ->memory y a=memory x a) ->(forall a,YeP x ev a ->memory y a=memory x a) -> (forall p r b len,List.In(p,r)tail ->YeY x p b len ->forall a,YD b len a ->memory y a=memory x a) ->xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N Dom Gk Grow SpRec High Own Seg(Sx&Px&Plx&L88).
destruct(YaK _ _ _ N)as((Fe&Gap&Rs) &_).
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YUC x ev rec tail Px)as(hp&Hp).
assert(Hev:forall a,w2n rec<=w2n a ->memory y a=memory x a)by(intros a A;apply High;lia).
split;[exact(YKu x y ev rec Fe Gap Gk Hev Sx)|split].
- apply(YV8 x y root stack ev rec tail hp N Px Hp Dom Grow);[|intros a A;apply High;lia|exact Seg].
exact Own.
- assert(G88:Yl y ev 88=Yl x ev 88).
{ unfold Yl;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(G8:Yl y ev 8=Yl x ev 8).
{ unfold Yl;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(G232:Yl y ev 232=Yl x ev 232).
{ unfold Yl;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros b0 c Bb Cc;rewrite G8 in Bb;rewrite G232 in Cc;exact(Plx b0 c Bb Cc)|rewrite G88;exact L88].
Qed.
End QFc.
Module QzD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QJ QG QQ QeO QaT Qae Qab QU Qau QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Qrz.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0 Qau Qac QbX Qbe QgY QaJ Qhl Qat QbE Qbh.
Import Qa9 Qs2 Qgo Qbm Qas.
Import Base.
Import words alignment.
Import panSem.
Import Qbm Qbh QaJ Qau Qat QaT Qae QbE Qa0.
Import SourceSemantics Parameters.
Import Qc7 Qan QQ Qai QJ QaJ QG Qae Qau.
Import SourceSemantics.
Import Qc7 Qai.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QQ QY QaX Qae Qbm QaT QG QU Qac QhI Qan QaB QbY Qab Qat QfS Qa0 Qa9 QbE Qau QaJ Qby.
Import Ast HostMemory.
Import QaB QT QU Qan QQ Qac QgY Qab QJ QY Qbh QaJ QG Qae Qby.
Import asm.
Import Qa2 Qpy Qa7 QY QG.
Import ProtectedGlobal.
Import QMs QaM QKr Qae2.
Import Qbm Qat Qae Qa0 QaB QT QU QQ Qnz Qac QJ Qab QaT Qrz Qa9 Qau QeO Qhl QbE.
Import Qs2 Qc7 Qkt QBM Qap QaJ Qbh QgY QO5 Qgo Q1v.
Import Parameters SourceSemantics.
Import QT QaR Qa0 Qbm QnC QaJ Qat Qa9 QaT Qau Qae Q6t Qgo Q1v QtJ QgY Qbh Qby QbA4 QYW.
Import extra.
Import QT QU QQ QaQ QiF Qef QJ Qnj Qai QG Qha QgV QY Qae Qkb Qab QiP Qau QaT QaB Qbm QaM Qan Qac QbF QQ6 QS3 QbA4.
Open Scope N_scope.
Import QbF QQ6 QS3 Q2b QbA4 QYW QtJ Qbh Qby QgY Qgo Q1v.
  Theorem Y51 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)row name key:Y7 s bs tx msg fence first owns ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Ymj s t _ name tx(Yo item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybl en hp item).
{ pose proof(YlZ s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bound b len Own)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Ylk en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(YfV _ _)Apart b len Own)Cell).
Qed.
Theorem YfYm {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)ret:Y7 s bs tx msg fence first owns ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybl en hp item).
{ pose proof(YlZ s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bounds b len Own)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Ylk en fin hp item key(n2w 1)rv Re Ptr Lim Me T K V Body b len a Low Size End(proj1(YfV _ _)Apart b len Own)Cell).
Qed.
  Definition tracked(owns:word 64->N->Prop)(bs a:word 64):=w2n bs<=w2n a/\exists b len,owns b len/\YD b len a.
Definition frozen {F}(owns:word 64->N->Prop)bs(s0 u:state 64 F):=forall a,tracked owns bs a ->memory u a=memory s0 a.
Lemma frozen_frame {F} owns bs(s0 u v:state 64 F):Yj v=Yj u ->frozen owns bs s0 u ->frozen owns bs s0 v.
Proof. intros E Fz a T;rewrite<-(Fz a T);exact(f_equal(fun st:state 64 F=>memory st a)E). Qed.
Lemma frozen_owned {F} owns bs(s0 u v:state 64 F):(forall b len a,owns b len ->YD b len a ->memory v a=memory u a) ->frozen owns bs s0 u ->frozen owns bs s0 v.
Proof. intros K Fz a(Lo&b&len&O&C);rewrite(K b len a O C);exact(Fz a(conj Lo(ex_intro _ b(ex_intro _ len(conj O C))))). Qed.
Theorem tri_block_lookup_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start block_lookup_tail s ->RM s ->RO s ->frozen owns bs s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root start(fun u=>RM u/\RO u/\frozen owns bs s0 u) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns bs s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycu s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(YhE s t _ _ _ _ _ _ Frame TablesO)(frozen_frame owns bs s0 s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycu s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(YhE s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(frozen_frame owns bs s0 s mark Entry Fz)as Fm.
assert(Tz:RM marked/\RO marked).
{ destruct(Yi7 s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(YdaK mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf4W mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(Ydav mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write)|].
exact(Yf4X mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(frozen_owned owns bs s0 mark marked(YfYm mark marked bs tx msg fence first owns value TmO Mm Write)Fm)as Fz2.
destruct Tz as(Tz&TzO).
pose proof(Ycu marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(YhE marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(frozen_frame owns bs s0 marked before Next Fz2)))Read)as(Wd&WdO&WdF).
exact(conj(Ycu done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(YhE done_ t _ _ _ _ _ _ Exit WdO)(frozen_frame owns bs s0 done_ t Exit WdF))).
Qed.
Local Definition optional_tail_t:=Yoe(Yh guestFn_get_account_optional).
Theorem tri_optional_account_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->RO s ->frozen owns bs s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root start(fun u=>RM u/\RO u/\frozen owns bs s0 u) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns bs s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")optional_tail_t s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf4N true s u bs pl rows n bo arr tx log builder msg fence first owns key TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(frozen_owned owns bs s0 s u(Y51 s u bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key TablesO(or_introl eq_refl)Ms Addr Mark)Fz)as Fu.
pose proof(Y3F s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycu u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(YhE u t _ _ _ _ _ _ Same RuO)(frozen_frame owns bs s0 u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycu u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YhE u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(frozen_frame owns bs s0 u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf4N false mark marked bs pl rows n bo arr tx log builder msg fence first owns key RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(frozen_owned owns bs s0 mark marked(Y51 mark marked bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key RmO(or_introl eq_refl)Mm AddrM MarkM)Fm)as Fmk.
pose proof(Y3F mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(Yi7 u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(tri_block_lookup_tables root start marked last s0 key value bs pl rows n bo arr tx log builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ(YFZ mark marked key AddrM MarkM)Witness Read)as(Lm&Lo&Lf).
exact(conj(Ycu last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(YhE last t _ _ _ _ _ _ Exit Lo)(frozen_frame owns bs s0 last t Exit Lf))).
Qed.
Lemma tracked_below {F}(u:state 64 F)bs tx msg fence first owns hp a:Y7 u bs tx msg fence first owns ->Yn u hp ->tracked owns bs a ->w2n a+8<=w2n hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Hp(_&b&len&O&C1&C2).
unfold Yn in H,Hp;rewrite Hp in H;injection H as ->.
destruct(Bounds b len O)as(_&_&E);lia.
Qed.
  Lemma witness_tri input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YIM(Yh guestFn_get_account)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns/\frozen owns bs s0 u).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf4d input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.
  End QzD.
Module QbFZ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QY Qhy QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac QhI QaB QbY Qab Qat QfS Qa9.
Import alignment.
Import QeO Qc7 Qkt Qbj Qap QO5 Qaj9 Qaji QaJ QgY QbA1 QbA7 QsA Q7q QN QT Qad Qae QQ QU QaB.
Import SourceSemantics Parameters.
Import QG QJ QQ Qab.
Import extra.
Import QJ QaM Qab QU Qas.
Import Base.
Import words alignment.
Import panSem.
Import Qat QaT Qah QQ Qai Qae Qad.
Import Qc7 QT QJ QN QG QaJ Qby.
Import Ast HostMemory.
Import QaB QT QU Qah QQ Qac QgY Qab QJ QY QaJ QN QG Qae Qby Qad.
Import asm.
Import Qa2 Qpy Qa7 QY Qah.
Import ProtectedGlobal.
Import QMs QaM QKr Qae2 QsA.
Import QG QiP QhA Qbj QaX QbX Qbe Qa9.
Import Qat Qae QeO QaB Qc7 QT QU QQ Qnz QO5 Qac QgY Qkt QJ Qab QN QaT Qad Qhl QaJ Qap.
Import Parameters SourceSemantics.
Import QnC QaJ Qat Qa9 Q6t QgY Qby QN QT QU QQ QaQ Qad QiF Qef QJ Qnj Qai QG Qha QgV QY Qae Qkb Qab QiP Qbj QaT QaB QaM Qac QbF QS3.
Open Scope N_scope.
Import QbA9 QS3 QbF.
Local Opaque Yi guestAst evaluate.
  Theorem YfYn input ctxt s0 k st last target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start block_lookup_tail st ->Yak st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last addr=memory st addr.
Proof.
intros D start Root Tables Key Sp Cap Floor U P Run Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YqK _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Key Run)as[Eq|(m&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(Ycu st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(Yj m));rewrite Entry;exact Ms).
pose proof(Yf4A m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark addr Floor)as MarkHigh.
destruct(Yf4f m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&h&H&Fit).
assert(Hb:Yn before h)by(change(Yn(Yj before)h);rewrite Next;exact H).
assert(G:forall k,List.In k Yx7 ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yj before))key=FLOOKUP(globals(Yj st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Wsys.
destruct(indexed_witness_nibble_order input ctxt s0 k before D Wsys)as(owner&nib&B&Nib&Nlo).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&F0&F1&First&BG&_).
rewrite(G(strlit "bs") (or_introl eq_refl)),BG in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Time.
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold Yx7;cbn[List.map List.In];tauto]).
pose proof(Ydyt input ctxt s0 k before done_ rv nib addr h sp lower D Wsys Floor Hb Fit S Cap U P ltac:(lia)Nib ltac:(change(w2n Yy)with scratchStart in Lim;lia)Read)as W.
change(memory(Yj last)addr=memory(Yj st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(Yj before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
Local Definition optional_tail_h:=Yoe(Yh guestFn_get_account_optional).
  Theorem YfYo input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account_optional)en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true en tx target ->Ya en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")optional_tail_h en result rv eq_refl Run)as(after&Mark&Tail).
pose proof(account_mark_step true en after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(YdaS en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(YdcH en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Yx7)by(unfold Yx7;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yh guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(YzX _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(YdaS m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(YdcH m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yj m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ya7 _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(YfYn input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit Where)Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite<-H1;change(memory(Yj result)addr=memory(Yj after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
  End QbFZ.
Module QP6.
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
Import QN QT.
Import Qbq Qa4 ProtectedGlobal QaH.
Import panSem.
Import QD5 QN Qc6 Qbq QQ QT QJ.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Import Qa4 QaM Qwt.
Import Qlc.
Import QN QJ ProtectedGlobal.
Import Qce QbH Qav Qe3.
Import alignment.
Import QaS Qfd Qdc Qlc Qab QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b QaS QP5.
Import SourceAllocation.
Import QE1.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import QEx Qa2.
Import Qbu QaS.
Import Qby.
Import Qbe Qa7.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qa4 Qmv Qe0 QQ Qjy SiteTracker Qgp Qvj Qqb.
Import Ql5 QwK.
Import SourceSemantics.
Import Qab.
Import Qa4.
Import SiteTracker.
Import QT QN Qap Qpy QaM QJ.
Import MessageFields.
Import Qkh Qa7 QEx QwK Qkz QPT Qj5 QaP Qa3 QR7 Qbe QaS.
Import FrameIterationWork.
Import QBh Qbu Qgp Qa2 Qvj Qbp QQ.
Import SourceSemantics Parameters.
Import Qat Qa9 Qwz QiK Qil QjF.
Import Qfp Qgp QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qav.
Import Qvj QaQ Qa7.
Import MessageFields.
Import QbF.
Import QE1 Q4b QaS Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QN QT QJ QbH QPP QQh Qow Quj QbX QCu QQ Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap QF7.
Import Qa4 ProtectedGlobal Qa3C.
Import QBh.
Open Scope N_scope.
Import Qij QLr Qcw.
Local Opaque Yi guestAst evaluate.
  Example get_account_frame_globals:call_global_check(strlit "ev")(enabled(YHB(strlit "ev")))(Yh guestFn_get_account)=true/\ call_global_check(strlit "cur_cont")(enabled(YHB(strlit "cur_cont")))(Yh guestFn_get_account)=true/\ call_global_check(strlit "evm_empty")(enabled(YHB(strlit "evm_empty")))(Yh guestFn_get_account)=true/\ call_global_check(strlit "frame_mem_ptr")(enabled(YHB(strlit "frame_mem_ptr")))(Yh guestFn_get_account)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example get_account_scratch_check:arena_check Ydca(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Example get_account_heap_checks:check_marks[] (Yh guestFn_get_account)=true/\Yg8(Yh guestFn_get_account)=true/\ excludes_site Ynb Yno(Yh guestFn_get_account)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YK9 {F}(s t:state 64 F)sp v:mapped s ->Ym8 sp(globals s) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return v),t) ->Ym8 sp(globals t).
Proof.
intros M Sp Run.
pose proof(Yp4 YrI(@YtF(Ym8 sp)F) (@YE3(Ym8 sp)(YXT sp)F)YdcZ YdcX(YdcY sp))as Env.
exact(Yqo _(YXT sp)_ Env _ get_account_scratch_check s t _ M Sp Run Logic.I).
Qed.
Theorem Yua {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_get_account,s)=(r,t) ->forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct get_account_frame_globals as(G1&G2&G3&G4).
destruct K as[->|[->|[->| ->]]].
- exact(YbU _ _(@Yoh F _)_ G1 s t r C Run).
- exact(YbU _ _(@Yoh F _)_ G2 s t r C Run).
- exact(YbU _ _(@Yoh F _)_ G3 s t r C Run).
- exact(YbU _ _(@Yoh F _)_ G4 s t r C Run).
Qed.
Theorem YfYp {F}(s t:state 64 F)low ret:code s=Yi ->YaJ low(globals s) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init Run;destruct get_account_heap_checks as(A&B&Cc).
exact(Yie _ s t low ret C A B Cc Init Run).
Qed.
End QP6.
Module Qjr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qb2g QaB QT QU Qaw Qan Qah QQ Qac QbC QgY Qab QJ Qfv Qic QY Qbh QaJ QN Qu2 QG Qae Qby Qad Qau.
Import words.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU Qau Qaa QZ QiP QhA.
Import lemmas.
Import QaB.
Import Parameters.
Import alignment.
Import QaX Qau Qaf Qac QbX Qic Qbe QgY QaJ Qhl Qat Qbh.
Import Qa9 QaD Qas.
Import Base.
Import panSem.
Import QaD Qbh Qau Qat QaT Qaw Qan Qah QQ Qai Qaf QJ QaJ QN QG Qae Qad.
Import SourceSemantics.
Import Qai.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Import QQ QY QaX Qae Qad Qah QaT QG Qaw QZ QU Qaa Qac QhI Qan QaB QbY Qab Qat QfS Qa9 QaD Qau QaJ Qby.
Import asm.
Import Qa2 Qpy Qa7 QaZ Qaf QY Qah QG.
Import ProtectedGlobal.
Import QMs QaM QKr Qae2.
Import QZ Qaa Qat Qae QaB QT QU QQ Qnz Qac QJ Qab QN QaT Qad Qa9 Qau Qhl.
Import QaD Qap QaJ Qbh QgY Qec Qf8.
Import Parameters SourceSemantics.
Import QN QT QaR QaD QnC Qaa QZ QaJ Qat Qa9 QaT Qau Qae Qad Q6t QtJ QgY Qbh Qby QTX QbA4 QYW.
Import extra.
Import QaQ Qbt Qaa QiF Qef Qnj Qai Qha QgV QY Qkb QiP QaT QZ Qan Qac.
Import Qx7 QbA4 QYW QtJ QTX Qbh Qby.
Import Qau QaJ QgY Qec QN QT Qad Qae Qda QbC QaB Qaf QG Qaw QQ QJ QaM Qab QU QbA9 QRS Qic Qu2 QbF.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU Qbt QQ QT QJ.
Import alist.
Import panProps.
Import QbC.
Import QgM QaM Qwt QG Qah Qaw.
Import Qaf ProtectedGlobal.
Import QY Qan Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe QU Qap Qau QZ Qa7 Qaa QN QT QnC QaZ QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QaD QaJ Qbh QV0.
Import QbDr Qg2 Qbt Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7 Qvr QX4.
Import Qmi Qau Qbp Qai.
Import Qwz QiK Qil QjF.
Import QbCW QaR Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qgb Qae Qs7.
Import QaQ.
Import MessageFields.
Import QbF QfB.
Import QE1 Q4b Qad Qbu Qey QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ QaB.
Import QPP QG QQh Qow Quj QbX QCu Qcs QtL QVW QY Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QBh QtB QFc.
Import Qaw Qah QaZ QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx QVS Qkh Qfp QwK QN QT QU Qaa QZ Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ Qaf Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import QG QZ Qgk QaH Qaf QY Qa3 QaP Qab QaB.
Import Qac FrameIterationWork.
Import Qbp QaX Qcs Qef Qai.
Import Q1E Qah Qaw QbCq QbCu QbCt QfW QbCW QbCl.
Import ProtectedGlobal.
Import QT QN QJ Qap Qaa QU QQ QbD0 Qqf QbD6 Qjy QaZ Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QVS QBh QX4 Qs7 QfB Qmi Qgb Qey Qbu QaJ QaD Qbh Qbe Qau QaR.
Import list.
Import QbDp QXc Qey QaR Qbu Qgb QBh QX4 Qs7 QfB QaZ QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QIY.
Import Q4G QT QN QU QZ QQ Qa7 Qap Qaa.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww Qa2 Qa3.
Import ProtectedGlobal.
Import QaH Qaf QG Qah QP5 QnC.
Import Qbu QiN Qac QgY Qbh Qa9 QE1.
Import QtL FrameIterationWork.
Import Qgb QJ Qby QaR QiF QaZ Qbe QgI QaQ QzD QbFZ QP6 QFc QVS Qmi Qs7 Qey Q9Y QfB QT QN QU QkO QbX QtK QmZ Qap Qa7.
Import MessageFields Qaa.
Import QIY QQ Qad QaD QZ Qab QaJ Qau Qat QaT Qae.
Open Scope N_scope.
Import QbFZ QTX QzD Qbt Qfv Qec Qf8.
Local Opaque Yi guestAst evaluate.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Example optional_decl_k:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YMw input ctxt initial k root scope s t ret(R:state 64 HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n YG<=w2n hp<=w2n Yy) -> (forall u v hp next,R u ->table_heap_frame u v hp next ->R v) -> (forall en last v,reached root scope(Yh guestFn_get_account_optional)en ->Yj en=Yj s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->R en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start Root Visit Tables Same Heap Transfer Optional Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Visit))as Ms.
rewrite YxI in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yed _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:R mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:R b)by exact(Same mid b eq_refl Tm).
destruct(YaG empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached root scope Yg7 b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YrW Yg7 panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(Heap b Tb)as(hp&Ptr&Align&Low&High).
destruct(returning_empty_account_heap_frame start b u hp Map(Qaw.Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Root At)Ptr Align High Low Empty)as(next&Alloc&_).
exact(Transfer b u hp next Tb Alloc).
Qed.
Theorem tri_account_tables_k input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root scope(fun u=>RM u/\RO u/\frozen owns bs s u) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns bs s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YMw input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\frozen owns bs s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycu u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(YhE u v bs tx msg fence first owns E B)(frozen_frame owns bs s u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YIP u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YuI u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A&B&C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yi7 s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(tri_optional_account_tables root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem Y7G input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true s tx key ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Cs.
destruct(Yd8B input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YxI in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If YrW Yg7 panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YxI;exact(reached_root _ _)).
destruct(YMU _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yed _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(account_key_phase_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(QY.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(YfYo input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
Theorem YQF input ctxt initial k en z ret lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfv en bs key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros D start At U P Run Low N(Lx& (owns&Rt&Res) &Ox)RM Sponge key Kp Kb Ka Sp SpLo SpRec.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst initial D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YrV en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
assert(High:forall a,w2n sp<=w2n a ->memory z a=memory en a)by(intros a A;exact(Y7G input ctxt initial k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp A ltac:(lia)U P Run Low)).
pose proof RM as(hp0&old&fresh&warm&H0&Al0&Hi0&BsTx&TxF&Fence&Msg&First&_).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YD b len a ->memory z a=memory en a).
{ intros b len a Ob Mb Cw;apply Fz;split;[unfold YD in Cw;lia|exists b,len;split;[left;exact Ob|exact Cw]]. }
pose proof Lx as(Sx&Px&_).
pose proof Px as(Act&Tl&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r/\YEa en p r).
{ intros p r[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(YfC en ev rec Act))).
- destruct(Ymh _ _ _ _ _ N p r I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(YfC en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,Yl en p 136=panSem.Word tab ->w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite T in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&E);lia. }
destruct(YUC en ev rec tail Px)as(hp&Hp).
  assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yua en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YK9 en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
split.
- apply(YfYl en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+intros low A;exact(YfYp en z low ret(proj1 Men)A Run).
+intros a A;destruct(YAd en ev rec hp a(YfC en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
*destruct(YLi en ev rec hp a(YfC en ev rec Act)Fe Hp A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r b len I Rs a Cw;destruct(Res p r(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
- split.
+exists O;split;[exact ROz|].
intros p r I b len Rsz.
destruct(Frames p r I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yl en p 136=panSem.Word tab)by(unfold Yl in*;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YDb en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob&Mb);exact(conj(or_introl Ob)Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yq by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
  Lemma Ygo {F}(s:state 64 F)bs tx key:Yb0 s bs tx ->Yet s bs tx key ->account_key_phase true s tx key/\Yfv s bs key.
Proof.
intros(Ar&Bi)[(Hi&Fit)|(Ha&Hb)];split.
- left;exact(conj Ar(conj Hi Fit)).
- left;exact(conj Bi(conj Hi Fit)).
- right;exact Ha.
- right;exact Hb.
Qed.
End Qjr.
Module Qhr.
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
Import list.
Import extra.
Import Parameters.
Import Qbq Qqp QzR QT Qag Qaw QZl Qav QaW Qah Qdc Qa6 Qaxd Qbd Qbs QaY QcB QcW QQ Qac Qaf Qaq QJ Qg8 QaS QbG QbW QY Qaxc QkH QN QG Qmo QfE Qdi Qae Qak QaA Qar QaoM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YfYq(p:prog 64):=match p with|panLang.Call(Some(Some(Global,k),None))f _=>bool_decide(k=strlit "ws" /\f=strlit "alloc") |_=>false end.
Example ws_key_marks:forallb(YaD YfYq Y5C)(functions guestAst)=true/\ forallb(YaD YfYq writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfYr {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YT6,s)=(None,t) ->reached YGq t p u ->YfYq p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeJJ s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Yom YGq t(w2n key+128)Ct _ YfYq(proj2 ws_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaR _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma YfYs {F} p q(e u:state 64 F)target:code e=Yi ->excludes_site YfYq Y5C p=true ->YfYq target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 ws_key_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma YfYt {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YfYq Y5C a&&arena_check YA8 a)xs=true ->mapped e ->YZ e ->YfYq p=true ->reached(YS1 xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\ FLOOKUP(globals(YVV e(List.app xs[YT6])))YeE=Some(ValWord key) /\ FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YfYs YT6 YGq e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(YfYr e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YVV;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yaf _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YfYs a(YS1 rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YI _ _ _ _ Run M)(YwS YA8 YK5 _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YVV;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem YfYu {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YfYq p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y7U start))YeE=Some(ValWord key) /\ FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgO(YS1 YeJL))en p u)in Tail.
destruct(YfYs YgO _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(YfYt YeJL mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yzy en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y7U,YVV;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
Import SourceSemantics.
Import Ast.
Import Parameters.
Local Transparent Yi.
Example ws_pointer_after_init:forallb(Qag.entry_ok(strlit "ws")YdE)(functions guestAst)=true/\keeps_key(strlit "ws")YdE Yev=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfYv input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->exists kb ws,FLOOKUP(globals st)YeE=Some(ValWord kb) /\ FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws) /\w2n kb+128<=w2n ws.
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:Yev<>discard "state_init" YFS)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
pose proof(YN _ _(proj1 M)_ _ P)as C.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkD _ _ _ _ Returned). }
destruct(Ydsv(set_locals ls(dec_clock pre))last v(path_mapped _ _ _ _ M At) (YbLb input ctxt s0 k D _ At)Run)as(hp&ws&bs&item&Ptr&Bound&Low&Named&Older&Incoming&Own).
assert(Alloc:reached QG.entry_call start(Ymm(strlit "ws")40)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[exact At|apply seq_left_run]. }
destruct(YfYu start _(Ymm(strlit "ws")40)M(Yaa _ _ _ D)eq_refl Alloc)as(kb&_&_&_&Key&base&H&BoundKey&_).
unfold Yn in Incoming;rewrite Incoming in H;injection H as<-.
exists kb,ws;split;[|exact(conj(proj1 Own)BoundKey)].
change(FLOOKUP(globals last)YeE=Some(ValWord kb)).
rewrite(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yh guestFn_state_init,set_locals ls(dec_clock pre)) (proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run).
exact Key.
Qed.
Theorem YfYw input ctxt s0 k sys p s kb ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n kb+128<=w2n ws.
Proof.
intros D start Root Path Key World.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YN _ _ C _ _ Reach)as Cs.
pose proof(reached_trans _ _ _ _ _ _ From Path)as Site.
destruct(YfYv input ctxt s0 k st D Reach)as(key&world&Key' &World' &Room).
rewrite(proj2(Yaf _ _(proj1(proj2(proj2 evm_startup_checks)))Yev st p s Cs eq_refl Site)),Key' in Key.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ st p s Cs(proj2 ws_pointer_after_init)Site)),World' in World.
injection Key as<-;injection World as<-;exact Room.
Qed.
End Qhr.
Module QbFa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QQ Qar Qax Qsg QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qar Qlg Qa0x QaNX Qo8 Qbq Qc6 Qae.
Import alignment.
Import QaNY QjR.
Theorem YfYx {F} (s t:state 64 F)hp fp sp v:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->exists stop,Yn t stop/\ aligned 3 stop/\ w2n hp<=w2n stop<=scratchStart.
Proof.
intros M P O E.
destruct(YcRa s t hp fp sp v M P O E)as(stop&Ptr&Bound).
exists stop;split;[exact Ptr|split;[|exact Bound]].
assert(Global:YDl(globals t));[|destruct Global as(other&Eq&Al);rewrite Ptr in Eq;now injection Eq as<-].
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&empty&z&u&Args&L&Run&Rest& ->).
rewrite(proj1 M)in L.
assert(Pre:QtU.framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(YaFd _ _ _ _ L s _ z hp fp sp empty Pre Run)as Post.
destruct(Y8F _(panLang.Return(panLang.Const(n2w 0)))_ _ _ _ eq_refl Rest)as[Early|DB].
- rewrite evaluate_eqn in Early;cbn[evaluate_body eval]in Early;destruct(_<=?_)in Early;try discriminate Early;injection Early as _<-.
exists hp;split;[destruct Post as(_&_& (Hz&_) &_);exact Hz|exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))].
- destruct(Ybd _ _ _ _ _ _ _ _ DB)as(vs1&pc1&ls1&rt1&r&looked&u1&A1&L1&R1&Next& ->).
cbn[set_var set_locals code]in L1;rewrite(proj1(proj1 Post))in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(YaFf _ _ _ _ L1 s entry looked hp fp sp r Post R1)as PostDB end.
destruct PostDB as(M1&O1&P1&Below&High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _(proj1 M1)Next)as Decode end.
destruct(Ybd _ _ _ _ _ _ _ _ Decode)as(vs2&pc2&ls2&rt2&nd&parsed&u2&A2&L2&R2&Cache& ->).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L2;cbn[set_var set_locals code]in L2;rewrite(proj1 M1),D in L2;destruct(_&&_)%bool;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry)in R2 end.
destruct(YaeA node_entry parsed hp fp sp _ M1 P1 O1 R2)as(h&Pt&Ot).
match type of Cache with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Al:YDl(globals start)).
{ exists h;split;[exact(proj1 Pt)|destruct Ot as(_&_&_&_&_&A&_);exact A]. }
assert(Env:@YtF YDl F YbdS).
{ exact(Yp4 YrI(@YtF YDl F) (@YE3 YDl Ybl1 F)_ _ Ybl2). }
exact(Yqo _ Ybl1 _ Env(Seq YcRX(panLang.Return(Var Local(strlit "nd"))))eq_refl start u2 _(YI _ node_entry _ _ R2 M1)Al Cache Logic.I).
Qed.
End QbFa.
Module QbFb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ Qeh.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS QbO Qc2 Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY QcM QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae Qef Qeh.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qad Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz QaD Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab QaD Qb3 Qc2 QbO QcF.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QTA QTc QaQ QT9 QTH QTu QTn Qyg QaT QDW QO7 Qve QUx QUy QjJ QCJ QRY Qb07 Qb06 QQy Qau Qbh Qwr QnT QaE.
Import QUe QZD QTo QBm Qat Qb16 Qko Qb9w QS1 Qb9x Qb5j Qb08 Qb15 QxH Qca QcK.
Local Opaque Yi guestAst evaluate.
Section CacheKeep.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64) (rn:word 64)(prior L:list table_instance)(hp:word 64)(old fresh warm:list table_instance)(stop:word 64).
Let G:=L++(old++fresh)++warm.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis W:Yeta s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm.
Hypothesis Pt:Yn t stop.
Hypothesis At:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Hypothesis Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts").
Hypothesis Kj:FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Hypothesis Kl:FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal").
Hypothesis Kc:FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap").
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall b len x,Yetb bs tx log fence first G b len ->YD b len x ->memory t x=memory s x.
Lemma YfYy b len:Yetb bs tx log fence first G b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
pose proof W as(N&Cap&D&Tg&Lay&O&E&Cv).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
intros[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&Iq&Sg)]]]].
- exact(Bnd bs 80 ltac:(unfold YS,Yai,YdP,YbE;left;left;left;split;reflexivity)).
- exact(Bnd tx 72 ltac:(unfold YS,Yai,YdP,YbE;left;right;split;reflexivity)).
- exact(Bnd fence(w2n first-w2n fence)ltac:(unfold YS,Yai,YdP,YbE;right;split;reflexivity)).
- exact(Bnd log YP ltac:(unfold YS,Yai,YdP,YbE,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity)).
- destruct(proj1(proj1 Gr q Iq))as(Bq&Wq&Wide&Rep);exact(YcE s hp _ _ _ _ Rep Bq Wide b len Sg).
Qed.
Lemma YfYz:Yeta t bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L stop old fresh warm.
Proof.
pose proof W as(N&Cap&D&Tg&Lay&O&E&Cv).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(KG:forall q b len x,List.In q G ->YV q b len ->YD b len x ->memory t x=memory s x).
{ intros q b len x Iq Sg C;exact(Keep b len x(or_intror(or_intror(or_intror(or_intror(ex_intro _ q(conj Iq Sg))))))C). }
assert(Kfix:forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/(b=log/\len=YP)) ->YD b len x ->memory t x=memory s x).
{ intros b len x Rg C;apply(Keep b len x);[|exact C].
destruct Rg as[E0|[E0|[E0|E0]]];[left;exact E0|right;left;exact E0|right;right;left;exact E0|right;right;right;left;exact E0]. }
destruct(Yetc s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L stop Lay Gr Ne Pt At Span Gbs Gts Dom Byt ltac:(intros b len x Rg C;destruct Rg as[E0|[E0|[E0|(q&Iq&Sg)]]]; [exact(Kfix b len x(or_introl E0)C)|exact(Kfix b len x(or_intror(or_introl E0))C)|exact(Kfix b len x(or_intror(or_intror(or_introl E0)))C)|exact(KG q b len x Iq Sg C)]))as(Lay' &E').
apply(Yetd s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp stop prior L H Pt At Span Dom Byt)with(rn:=rn)(o2:=old)(f2:=fresh)(w2:=warm); [| | |exact N|exact Cap|exact D|exact Tg|exact(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))|exact O|exact Cv|exact Lay'|exact E' |exact Kj|exact Kl|exact Kc|exact Gbs|exact Gts|exact Before|exact After].
- intros a[C|[C|[C|C]]].
+exact(Kfix bs 80 a(or_introl(conj eq_refl eq_refl))C).
+exact(Kfix tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C).
+apply(Kfix fence(w2n first-w2n fence)a(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YD in*;lia.
+exact(Kfix log YP a(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))C).
- intros off q b len a Io Gc Trq Sg C.
apply(KG q b len a);[apply in_or_app;right;exact(YecI s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off q Lay ltac:(cbn in Io|-*;tauto)Gc(proj1 Trq))|exact Sg|exact C].
- intros outer rws q b len a Reg Id Dir Iq Sg C.
pose proof Dir as(_&Slot&_&_&H0&_&_&_&Sd&_).
pose proof(Ydo s hp _ H H0)as E0;subst.
destruct Sd as(TrO&_&Rws&_).
destruct Iq as[->|Iq].
+apply(KG outer b len a);[apply in_or_app;right;exact(YecI s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 outer Lay ltac:(cbn;tauto)(proj2 Slot)(proj1 TrO))|exact Sg|exact C].
+destruct(Rws q Iq)as(Trq& (Wq&_) &_&_).
assert(Rgq:YgF prior(Yo q))by(apply Reg;exists q;auto).
destruct(Cv _ Rgq)as(q' &Iq' &Eq').
assert(Iq'G:List.In q' G)by(apply in_or_app;left;exact Iq').
pose proof(Yba s hp hp q q'(proj1 Trq)(proj1(proj1 Gr q' Iq'G))(eq_sym Eq'))as Eqq;subst q'.
exact(KG q b len a Iq'G Sg C).
Qed.
End CacheKeep.
Fixpoint dcone_of(k:nat)(acc:list funname):list funname:=match k with Datatypes.O=>acc|Datatypes.S k=>dcone_of k(List.fold_left(fun a f=>List.fold_left(fun b g=>if existsb(fun h=>bool_decide(h=g))b then b else g::b)(Qca.callees(Ypj f))a)acc acc)end.
  End QbFb.
Module QbFc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qaj Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN Qbe QbX Qbf Qaj QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QTA Qaj QTc QaQ QT9 QTH QTu QTn QaT QDW QO7 Qve QUx QUy QjJ QCJ QRY Qb07 Qb06 QQy Qwr.
Import QUe QZD QTo QBm Qat Qb16 Qko Qb9w Qcr QS1 Qb9x Qb5j Qb08 Qb15 QbFb Qa9.
Local Opaque Yi guestAst evaluate.
Lemma cache_transfer {F}(x y:state 64 F)hp ws item:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YbY x hp ws item ->YbY y hp ws item.
Proof.
intros E D B(Binding& (Domain&WordAt) &Size&Older&Ready).
pose proof(f_equal fst E)as Mm;pose proof(f_equal snd E)as Gg;cbn in Mm,Gg.
split;[rewrite Gg;exact Binding|split].
- split;[rewrite D;exact Domain|unfold Yl in*;rewrite Mm;exact WordAt].
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ygu x y hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)Width eq_refl D B _).
intros b len a _ _;rewrite Mm;reflexivity.
Qed.
Import FirstDirectRows Qaj Qjy QcK.
Lemma ws_slot_eval {F}(e:state 64 F)hp ws item:YbY e hp ws item ->eval e(panLang.Load One(Op asm.Add[Var Global(strlit "ws");panLang.Const(n2w 32)]))=Some(ValWord(Yo item)).
Proof.
intros(Binding& (Domain&WordAt) &_).
cbn. rewrite Binding. cbn.
assert(Z:(n2w 32+n2w 0)%w=(n2w 32:word 64))by(vm_compute;reflexivity). rewrite Z.
unfold Yl in WordAt. destruct(classical_dec _)as[_|No];[rewrite WordAt;reflexivity|exfalso;exact(No Domain)].
Qed.
Example trie_tables:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)) /\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)) /\ arithmetic_reader 8(strlit "htab_get")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.
End QbFc.
Module QcD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QZ QT Qag QU Qav QbFc Qaa QQ Qaj Qs2 QaJ QN Qau Qat QsA Qo3 Qae Qa9 Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
  Definition YoH ws item b n:= (b=ws/\n=40) \/YV item b n.
Definition Yay {F}(s:state 64 F)ws item:=exists hp,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ sourceBase<=w2n ws/\YbY s hp ws item.
Lemma Ypm {F}(s t:state 64 F)ws item:Yay s ws item ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yay t ws item.
Proof.
intros(hp&H&A&Cap&Low&Ready)E D B.
exists hp;split;[unfold Yn;rewrite(f_equal snd E:globals t=globals s);exact H|].
exact(conj A(conj Cap(conj Low(cache_transfer s t hp ws item E D B Ready)))).
Qed.
Lemma Yl7 {F}(s:state 64 F)hp ws item:sourceBase<=w2n ws ->YbY s hp ws item ->forall b len,YoH ws item b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros Low(_&_&_&Earlier&Base&Width&Wide&Contents).
pose proof(Yh1 s hp _ _ _ _ Contents Base Wide)as Bounds.
intros b len[(-> & ->)|Seg];[|exact(Bounds b len Seg)].
destruct(Bounds(Yo item)88(or_introl(conj eq_refl eq_refl)))as(_&_&Room).
unfold sourceBase in Low;lia.
Qed.
Lemma Yjd {F}(s t:state 64 F)hp stop ws item:YbY s hp ws item ->w2n hp<=w2n stop ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall b len a,YoH ws item b len ->YD b len a ->memory t a=memory s a) ->YbY t stop ws item.
Proof.
intros(Binding& (Domain&WordAt) &Size&Older&Base&Width&Wide&Contents)Grow G D B Keep.
split;[now rewrite G|split].
- split;[now rewrite D|unfold Yl in*;rewrite(Keep ws 40 _(or_introl(conj eq_refl eq_refl)));[exact WordAt|]].
unfold YD;rewrite Yq by(pose proof(w2n_lt(Yo item));lia);lia.
- split;[exact Size|split;[exact Older|]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ygu s t hp stop _ _ _(table_lanes item)_ Contents Grow Width eq_refl D B _).
intros b len a Seg C;exact(Keep b len a(or_intror Seg)C).
Qed.
Local Example setter_ws:keeps_key(strlit "ws")YmX(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfZ0 {F}(s t:state 64 F)hp ws item r key value ret:Yay s ws item ->Yn s hp ->Ybl s hp r ->Yau(YoH ws item)r ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yay t ws item.
Proof.
intros(h&H&A&Cap&Low&Cache)Ptr Ready Apart M T K V Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(YqA s t hp ret M Ptr A Cap Run)as(_&stop&P&Al&Grow&Lim).
exists stop;split;[exact P|split;[exact Al|split;[exact Lim|split;[exact Low|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yjd s t hp stop ws item Cache Grow _ D B _).
- exact(Yao _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a R C;destruct(Yl7 s hp ws item Low Cache b len R)as(L&Size&Fit).
exact(Ylk s t hp r key value ret Ready Ptr Cap M T K V Run b len a L Size Fit(proj1(YfV _ _)Apart b len R)C).
Qed.
End QcD.
Module QbFd.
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
Import QeG Qdx.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qdx.
Section Restore.
Context {F:Type}(P:state 64 F->Prop).
Hypothesis transport:forall(s t:state 64 F),memory t=memory s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k(List.map strlit["cur_cont";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->P s ->P t.
End Restore.
End QbFd.
Module QbFe.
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
Import QT QN QJ QU Qad QcK Qm5 Qa9 Qk2 Qbh QaJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfZ1 {F}(s t:state 64 F)hp row ret a:Ybl s hp row ->w2n hp<=w2n Yy ->panSem.code s=Yi ->Ya s(strlit "t")(Yo row) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Ready Limit C T Run High;apply(Ywu s t row hp ret Ready C T Run).
intros(b&n&Seg&L&H);destruct Ready as(Base&Width&Wide&Contents).
pose proof(YcE s hp _ _ _ _ Contents Base Wide b n Seg)as(_&_&Bound);lia.
Qed.
End QbFe.
Module QbFf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QZ QT QbFe Qb0k QU QaE QQ Qac Qab QJ QDU QJr QaJ QWB Qat QaT Qa0.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
  Lemma YfZ2 {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value(Map:mapped start) (Layout:Yak s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros V Visit Run a High.
destruct(YeVg root start s t bs pl rows n bo arr tx log builder msg fence first tab key value ret Map Layout Before After Log Cap T K V Visit Run)as(en&last&v&Seen&Eval&End&Live&Table&Key&Value&Old&Older).
destruct(YAZ en bs pl rows n bo arr tx log builder msg fence first spec tab Live Member(eq_trans(Old _(transaction_field_fits spec Member))Field))as(hp&row&Hp&Hi&Address&_&Ready&_).
subst tab;change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YOh en last hp row key value v Ready Hp Hi(path_mapped _ _ _ _ Map Seen)Table Key Value Eval a High).
exact(Older a High).
Qed.
Lemma YfZ3 {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret(Map:mapped start) (Layout:Yak s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Visit Run a High.
destruct(YebT root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&Older)].
- exact(f_equal(fun z=>fst z a)Early).
- destruct(YAZ en bs pl rows n bo arr tx log builder msg fence first spec tab Live Member(eq_trans(Old _(transaction_field_fits spec Member))Field))as(hp&row&Hp&Hi&Address&_&Ready&_).
subst tab;change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YfZ1 en last hp row v a Ready Hi(proj1(path_mapped _ _ _ _ Map Seen))Table Eval High).
exact(Older a High).
Qed.
End QbFf.
Module QbFg.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbFf Qwr QME FirstDirectRows QgJ QzW Qk2 QJ QT QQ QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example journal_parameters:sget(Qk2.params(strlit "jset"))(strlit "key")=Some One/\ sget(Qk2.params(strlit "jset"))(strlit "value")=Some One/\ sget(Qk2.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfZ4 {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret:YeVy u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory u a.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run.
destruct(YeVt u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QzW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(YgW u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QME.YeVv)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(YfZ2 _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run).
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QME.YeVw)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(YfZ3 _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run).
Qed.
End QbFg.
Module QbFh.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbFg Qwr SiteTracker Qaq QdF Qf2 QaV Qaz Qbz Qba Qk2 QJ QT QQ QaJ QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YfZ5 {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yh guestFn_set_transient_storage)e q u ->YJ q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yah r ->forall a,scratchStart<=w2n a ->memory t a=memory u a.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow.
pose proof(YeW0 e u q g args bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeU g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcD u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(YfZ4 u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret Owner Before After Kind Enter Run).
Qed.
End QbFh.
Module QbFi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qwr SiteTracker Qaz Qbz Qba Qk2 QJ QT QQ QaJ QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import QbFh QwW QaA QanS QaC.
Import ListNotations.
Lemma Yxm {F} root(e s t:state 64 F)k sh f args q ret:lreach root e(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists b ls rt val z last,QJ.entry_call s f args b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ lreach root e q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=YcX s last k.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:D;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Body;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Run;injection E as<- <-.
assert(En:QJ.entry_call s f args b ls rt)by(exists vs;auto).
exists b,ls,rt,v,z,last;split;[exact En|split;[exact Body|]].
split;[eapply lrs;[exact L|eapply l_cont;eassumption]|auto].
Qed.
Definition YAC:=Yh guestFn_set_transient_storage.
Definition YfZ6 {F}(e:state 64 F):=forall u t g args ret,lreach YAC e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory u a.
Lemma YfZ7 {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->YfZ6 e.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Call))). }
exact(YfZ5 e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I).
Qed.
End QbFi.
Module QbFj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qwr SiteTracker Qaz Qbz Qba Qk2 QJ QT QQ QaJ QaT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import QwW QaA QanS.
Import ListNotations.
Import QbFi Qac Qavh QPm Qeu Qad QDU QgJ QzW QFl FirstDirectRows Qap Qb2 Qas.
Local Example mark_shapes:sget(Qk2.params(strlit "htab_set"))(strlit "key")=Some One/\ sget(Qk2.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfZ8 {F}(x z:state 64 F)args b ls rt v lo buf:mapped x ->QJ.entry_call x(strlit "htab_set")args b ls rt ->QPm.builder_table_at(set_locals ls(dec_clock x))lo buf ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M En(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&o&row&tab&R&Member&Slot&T&_)Run.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QwW.YeXI)as ->.
pose proof(QzW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct(YeEc _ bs pl rows n bo arr tx log builder msg fence first o row tab R Member Slot)as(hp&r&H&Limit& <- &Ready&_).
exact(YOh _ z hp r key value v Ready H Limit M T K V Run).
Qed.
  Lemma YfZ9 {F}(s t:state 64 F)sk inputs args tail ret lo buf:let call:=panLang.Call(Some(None,None))(strlit "htab_set")args in let root:=DecCall(strlit "k")One(strlit "sk_make")inputs(Seq call tail)in mapped s ->FLOOKUP(globals s)sk_key=Some(ValWord sk) ->w2n sk+52<=scratchStart -> (forall x b ls rt,lreach root s call x ->QJ.entry_call x(strlit "htab_set")args b ls rt ->QPm.builder_table_at(set_locals ls(dec_clock x))lo buf) ->evaluate(root,s)=(Some(panSem.Return ret),t) ->exists mid last,lreach root s tail mid/\evaluate(tail,mid)=(Some(panSem.Return ret),last) /\ memory t=memory last/\ (forall a,scratchStart<=w2n a ->memory mid a=memory s a).
Proof.
intros call root M Sk Fit Ready Run.
destruct(Yxm root s s t _ _ _ _ _ ret(lr0 _ _)Run)as(b&ls&rt&v&z&last&En&Body&L&Post& ->).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YCn)as ->.
destruct(YjU(set_locals ls(dec_clock s))z sk v(proj1 M)Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Body)as(_&Words).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in*.
destruct(seq_call_ret _ _ _ _ _ _ Post)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|]]].
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Site))as Mx.
destruct(YbP _ _ x mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
assert(Enter:QJ.entry_call x(strlit "htab_set")args b2 ls2 rt2).
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Mark))). }
intros a High;exact(eq_trans(YfZ8 x y args b2 ls2 rt2 rv lo buf Mx Enter(Ready _ _ _ _ Site Enter)E a High) (Words a(or_intror(N.le_trans _ _ _ Fit High)))).
Qed.
Theorem YfZA {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->Ybi s ev msg ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->evaluate(Yh guestFn_warm_storage_key,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M R Ev Fr Links Sk Order Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(YfZ9 s t _ _ _ _ ret(builder_base builder)(YqB builder tx)M Sk Fit ltac:(intros x b ls rt Site En;exact(YeWX s x _ _ _ b ls rt ev bs pl rows n bo arr tx log builder msg fence first _ _ M R Ev Fr Links Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)En))Run)as(mid&last&_&End&Same&High).
rewrite Same,(proj1(YeXJ _ _ _ _ End));exact High.
Qed.
End QbFj.
Module QbFk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qwr SiteTracker Qaq QdF Qf2 Qaz Qbz Qba Qk2 QJ QT QQ QaJ QaT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import QwW.
Import ListNotations.
Import Qac Qad FirstDirectRows Qap Qas.
Import Qaj QbFj QbCY Qdx Qfz Qbf.
Definition Ygf:=Yh guestFn_get_storage.
Definition YDz:prog 64:=match Ygf with|DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Definition YfZB f:=f=strlit "record_pre_state_read" \/f=strlit "ws_get_storage".
Definition YfZC f:=arithmetic_reader 8 f||bool_decide(f=strlit "record_pre_state_read") ||bool_decide(f=strlit "ws_get_storage").
Example storage_read_checked:Yfm Yqe YfZC YDz=true.
Proof. vm_compute;reflexivity. Qed.
  Definition storage_read_frames {F}(s:state 64 F) (floor:N):=forall site x f args b ls rt z v,lreach Ygf s site x ->YJ site f args ->YfZB f ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall a,floor<=w2n a ->memory z a=memory x a.
Lemma YfZD {F}(s mid last:state 64 F)floor ret:mapped s ->storage_read_frames s floor ->lreach Ygf s YDz mid ->evaluate(YDz,mid)=(Some(panSem.Return ret),last) ->forall a,floor<=w2n a ->memory last a=memory mid a.
Proof.
intros M Frames Reach Run.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Reach))as Mm.
set(P:=fun x:state 64 F=>forall a,floor<=w2n a ->memory x a=memory mid a).
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y D _ _ H a A;rewrite(f_equal fst D:memory y=memory x);exact(H a A). }
refine(YfIB YDz mid P Same YfZC _ Mm storage_read_checked _ last(fun _ _=>eq_refl)Run Logic.I).
intros site f args Allowed Here x b ls rt r z At H En Body Flow a High.
assert(Full:lreach Ygf s site x).
{ clear -Reach At;induction At;[exact Reach|eapply lrs;eassumption]. }
pose proof(Ydb _ _ _ _(proj1 M)Full)as C.
unfold YfZC in Allowed.
assert(Cases:arithmetic_reader 8 f=true \/YfZB f).
{ apply orb_true_iff in Allowed as[A|A];[apply orb_true_iff in A as[A|A];[now left|right;left]|right;right];now apply bool_decide_spec in A. }
rewrite<-(H a High).
destruct Cases as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- assert(Quiet:YeU f=true)by(destruct Writer as[->| ->];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
exact(Frames site x f args b ls rt z v Full Here Writer En Body a High).
Qed.
Theorem YfZE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first floor ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->scratchStart<=floor ->storage_read_frames s floor ->evaluate(Ygf,s)=(Some(panSem.Return ret),t) ->forall a,floor<=w2n a ->memory t a=memory s a.
Proof.
intros M R Sk Order Low Frames Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
cbn[Ygf Yh guestFn_get_storage body]in Run.
destruct(YfZ9 s t _ _ _ _ ret(builder_base builder)(YqB builder tx)M Sk Fit ltac:(intros x b ls rt Site En;exact(YeWH s x _ _ _ b ls rt bs pl rows n bo arr tx log builder msg fence first _ _ M R Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)En))Run)as(mid&last&Site&End&Same&High).
intros a A;rewrite Same,(YfZD s mid last floor ret M Frames Site End a A).
exact(High a(N.le_trans _ _ _ Low A)).
Qed.
End QbFk.
Module Q1K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD Qbf QcD QbFk Qbm QZ QT QU Qjy Qeu FirstDirectRows Qb9v QCJ QwW Qaa QgJ QeR QQ Qba Qbe Qac Qkm Qk2 Qaq Qaj Qpl Qs2 QjJ Qbh QaJ QN Qau Qat QsA QzW SiteTracker Qaz Qbz QaT Qae QgM QbE Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
Section Cache.
Variables(ws:word 64)(item:table_instance).
Definition YfZF old fresh:=forall r,List.In r(old++fresh) ->Yau(YoH ws item)r.
Definition YfZG {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yay s ws item/\ exists hp old fresh warm,Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ YfZF old fresh.
Definition YfZH {F}(s:state 64 F):=Yay s ws item/\ exists hp bs q,Yau(YoH ws item)q/\Yn s hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ Yl s bs 72=Word(Yo q) /\table_stride q=24/\Ybl s hp q.
Lemma YfZI {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:YfZG s bs pl rows n bo arr tx log builder msg fence first ->Yl s tx 24=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfZH t.
Proof.
intros(Cache&hp&old&fresh&warm& (H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds) &Sep)Slot M T K V Run.
destruct(Ybv _ _ _ _ YaL Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_&Str).
destruct(Ybv _ _ _ _(Build_record_table 24 52 56 32)Tx ltac:(right;right;now left))as(us&r&vs&Er& (_&Cell) &_).
change(Yl s tx 24=Word(Yo r))in Cell;rewrite Cell in Slot;injection Slot as<-.
change(Yl s bs 72=Word(Yo q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:Yo r<>Yo q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite<-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready&Apart).
destruct(Items q Q)as((Low&Width&Wide&Rep) &_).
destruct(YqA s t hp ret M H Al Lim Run)as(Keys&stop&P&_&Grow&Cap).
split;[exact(YfZ0 s t hp ws item r key value ret Cache H Ready(Sep r(in_or_app _ _ _(or_intror Ir)))M T K V Run)|].
exists stop,bs,q;split;[exact(Sep q(in_or_app _ _ _(or_introl Iq)))|].
split;[exact P|split;[exact Cap|]].
split;[rewrite(Keys _(or_introl eq_refl:List.In(strlit "bs")Yx7));exact Bs|].
pose proof(Ylk s t hp r key value ret Ready H Lim M T K V Run)as Keep.
split.
- assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
destruct(Bounds _ _ Own)as(A&B&C).
unfold Yl in*;rewrite(Keep bs 80 _ A B C(proj1(YfV _ _)Apart bs 80 Own));[exact Field|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split;[exact Low|split;[exact Width|split;[exact Wide|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Ymt s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(YcE s hp _ _ _ _ Rep Low Wide base len Seg)as(L&Len&Top).
exact(Keep base len cell L Len Top(proj1(YfV _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.
Local Example mark_shapes:sget(Qk2.params(strlit "htab_set"))(strlit "key")=Some One/\ sget(Qk2.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfZJ {F}(s t:state 64 F):YfZH s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YfZH t.
Proof.
intros(Cache&hp&bs&q&Sep&H&L&B&G&Str&Low&Width&Wide&Rep)Mem Gl D End.
split;[apply(Ypm s t ws item Cache);[unfold Yx;now rewrite Mem,Gl|exact D|exact End]|].
exists hp,bs,q;split;[exact Sep|];unfold Yn,Yl in*;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Ymt s t hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str D End _).
intros;now rewrite Mem.
Qed.
Lemma YfZK {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped x ->YfZG x bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yf43,x)=(None,z) ->YfZH z.
Proof.
intros M R Run.
pose proof R as(Cache&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ts&_).
destruct(call_none _ _ x z Run)as(b&ls&rt&v&y&En&Body& ->).
destruct(YeWC x _(strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab&T&Slot).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QwW.YeXI)as ->.
pose proof(QzW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
assert(R':YfZG(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact(Ypm x(set_locals ls(dec_clock x))ws item Cache eq_refl eq_refl eq_refl)|].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Cap&_).
exact(Ysg x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout P Al(conj(N.le_refl _)Cap)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
refine(YfZJ y(set_locals(locals x)y) (YfZI(set_locals ls(dec_clock x))y bs pl rows n bo arr tx log builder msg fence first tab key value v R' Slot M T K V Body)eq_refl eq_refl eq_refl eq_refl).
Qed.
Lemma YfZL {F}(x z:state 64 F)v:mapped x ->YfZH x ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->Yay z ws item.
Proof.
intros M(Cache&hp&bs&q&Sep&H&L&Bs&Cell&Str&Ready)Run.
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
destruct(YeXJ _ _ _ _ End)as(Mem&Gl&Dom&Byte&_).
apply(Ypm mid z ws item);[|unfold Yx;now rewrite Mem,Gl|exact Dom|exact Byte].
destruct(call_none _ _ x mid Mark)as(b&ls&rt&rv&y&En&Body& ->).
destruct(YeWC x _(strlit "bs")bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab&T&Slot).
rewrite Cell in Slot;injection Slot as<-.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QwW.YeXI)as ->.
pose proof(QzW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct Ready as(Low&Width&Wide&Rep).
assert(R:Ybl(set_locals ls(dec_clock x))hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Ymt x(set_locals ls(dec_clock x))hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str eq_refl eq_refl _).
intros;reflexivity. }
refine(Ypm y(set_locals(locals x)y)ws item _ eq_refl eq_refl eq_refl).
exact(YfZ0(set_locals ls(dec_clock x))y hp ws item q key value rv(Ypm x(set_locals ls(dec_clock x))ws item Cache eq_refl eq_refl eq_refl)H R Sep M T K V Body).
Qed.
Lemma YfZM {F}(x y:state 64 F)p:code x=Yi ->YfZH x ->YmY(arithmetic_reader 8)p=true ->evaluate(p,x)=(None,y) ->code y=Yi/\YfZH y.
Proof.
intros C Ready Check Run.
pose proof(YgH _(Yb3 8)p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(YfZJ x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma YfZN {F}(x y:state 64 F)dst args:code x=Yi ->YfZH x ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->code y=Yi/\YfZH y.
Proof.
intros C Ready Run.
destruct(YqI _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&A&L&E& ->).
rewrite C in L.
pose proof(Yb3 8(strlit "stor_lookup")ltac:(vm_compute;reflexivity)vs pc ls sh L(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(YfZJ x(set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
End Cache.
Definition YfZO ws item bs:=forall b len,YoH ws item b len ->YU b len(YE bs)64.
Lemma YfZP {F}(x y:state 64 F)ws item bs pl rows n bo arr tx log builder msg fence first:YfZG ws item x bs pl rows n bo arr tx log builder msg fence first ->YfZO ws item bs ->Yaj bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Yeh x y(w2n(YE bs))52 ->YfZG ws item y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h&H&A&Cap&Low&Ready) &hp&old&fresh&warm&Layout&Sep)Clear(Lo&Hi)G D B W.
split.
- exists h;split;[unfold Yn;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(Yjd x y h h ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a R C;specialize(Clear b len R);unfold YD,YU in*;apply W;lia.
- exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Lim&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
assert(Py:Yn y hp)by(unfold Yn;rewrite G;exact P).
refine(Ysg x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YD in C;try lia.
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away;unfold YU in Away;lia.
Qed.
Theorem YfZQ {F}(s y:state 64 F)ws item bs pl rows n bo arr tx log builder msg fence first p args:mapped s ->YfZO ws item bs ->YfZG ws item s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->lreach Ygf s p y ->YJ p(strlit "ws_get_storage")args ->Yay y ws item.
Proof.
intros M Clear R Sk Order L Here.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ L))as My.
cbn[Ygf Yh guestFn_get_storage body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b&ls&rt&v&z&En&Body&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YCn)as ->.
destruct(YjU(set_locals ls(dec_clock s))z(YE bs)v(proj1 M)Sk ltac:(pose proof(w2n_lt tx);destruct Order;lia)Body)as(Gkey&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dkey&_&Bkey&_).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in L.
pose proof(YfZP s x ws item bs pl rows n bo arr tx log builder msg fence first R Clear Order Gkey Dkey Bkey Words)as Rx.
assert(Mx:mapped x)by exact(YI _ _ _ _ Body M).
apply YdW in L;destruct L as[[E0 _]|[L|(u&Mark&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply Yjh;[|exact L|exact Here];vm_compute;reflexivity. }
pose proof(YfZK ws item x u bs pl rows n bo arr tx log builder msg fence first Mx Rx Mark)as U.
pose proof(proj1(YI _ _ _ _ Mark Mx))as Cu.
apply Yfy in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Body2&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(FirstDirectRows.reader_entry u z2(strlit "stor_lookup")_ _ _ _ _ Cu ltac:(vm_compute;reflexivity)En2 Body2)as(Me&Gl&D&B&C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(YfZJ ws item u x2 U Me Gl D B)as U2.
change(code x2=Yi)in C.
do 3(apply YdW in L;destruct L as[[E0 _]|[L|(next&Run&L)]]; [rewrite E0 in Here;contradiction|exfalso;eapply Yjh;[|exact L|exact Here];vm_compute;reflexivity|match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(YfZN ws item _ _ _ _ C U2 Run)as(C' &U') |evaluate(?prog,_)=_=>destruct(YfZM ws item _ _ prog C U2 ltac:(vm_compute;reflexivity)Run)as(C' &U')end;clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
apply YdW in L;destruct L as[[E0 _]|[L|(after&Mark2&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply Yjh;[|exact L|exact Here];vm_compute;reflexivity. }
apply Yfy in L;destruct L as[[_ ->]|(br&lr&rr&vr&zr&_&_&_&_&Last)].
2:{ exfalso;eapply Yjh;[|exact Last|exact Here];vm_compute;reflexivity. }
destruct(call_none _ _ x2 after Mark2)as(b3&ls3&rt3&rv&fin&En3&E& ->).
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En3 Fn)as ->.
assert(M2:mapped x2).
{ split;[exact C|].
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_).
exact(eq_trans(eq_sym(Dom:memaddrs fin=memaddrs x2))(proj2 My)). }
refine(Ypm fin(set_locals(locals x2)fin)ws item _ eq_refl eq_refl eq_refl).
exact(YfZL ws item(set_locals ls3(dec_clock x2))fin rv M2(YfZJ ws item x2(set_locals ls3(dec_clock x2))U2 eq_refl eq_refl eq_refl eq_refl)E).
Qed.
End Q1K.
Module Qju.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD Q1K QcD Qbm Qdq QT QU QeR QQ Qba Qbi QTb Qpl Qs2 Qb8x Qbh QaJ QN Qau Qat QsA Qaz Qae QbE Qa0 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
  Theorem YfZR {F}(s t:state 64 F)ws item bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yay s ws item ->YfZF ws item old fresh ->List.In r warm ->Yau(YoH ws item)r ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first ->YfZG ws item t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds)Cache Sep In Apart M T K V Run Post.
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(Items r R)as(Ready&Regions).
split;[exact(YfZ0 s t hp ws item r key value ret Cache H Ready Apart M T K V Run)|].
destruct Post as(stop&olds&freshs&warms&Layout).
pose proof Layout as(P&_&_&_&_&_&_&_&_&_&Bl' &Tx' &_&Gr&_).
exists stop,olds,freshs,warms;split;[exact Layout|].
destruct(YqA s t hp ret M H Al Lim Run)as(_&stop' &Pt&_&Grow&_).
unfold Yn in Pt,P;rewrite P in Pt;injection Pt as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(Ylk s t hp r key value ret Ready H Lim M T K V Run)as Keep.
assert(Words:forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len O a C;destruct(Bounds b len O)as(L&Size&Fit).
exact(Keep b len a L Size Fit(proj1(YfV _ _)Regions b len O)C). }
assert(Ready':forall q,List.In q(old++fresh) ->Ybl t stop q).
{ intros q I.
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
destruct(Items q Q)as((Low&Width&Wide&Rep) &_).
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Ymt s t hp stop _ _ _(table_lanes q)_ Rep Grow Width eq_refl D B _).
intros b len cell S C.
destruct(YcE s hp _ _ _ _ Rep Low Wide b len S)as(L&Len&Top).
assert(Ne:Yo r<>Yo q)by(intro Eq;exact(Yf16 _ _ q r ND I In(eq_sym Eq))).
exact(Keep b len cell L Len Top(proj1(YfV _ _)(Pairs r q R Q Ne)b len S)C). }
assert(Bl2:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|exact(Words bs 80 ltac:(left;left;left;auto))]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tx2:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|exact(Words tx 72 ltac:(left;right;auto))]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Final:forall q,List.In q(olds++freshs) ->Ybl t stop q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))).
rewrite<-(Yxk t stop stop bs _ old olds Bl2 Bl' (fun q I=>Ready' q(in_or_app _ _ _(or_introl I)))(fun q I=>Final q(in_or_app _ _ _(or_introl I)))).
rewrite<-(Yxk t stop stop tx _ fresh freshs Tx2 Tx' (fun q I=>Ready' q(in_or_app _ _ _(or_intror I)))(fun q I=>Final q(in_or_app _ _ _(or_intror I)))).
exact Sep.
Qed.
Definition YbV {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:=Yay s ws item/\YfZO ws item bs/\ (forall b len,YoH ws item b len ->YU b len kb 32) /\ exists hp old fresh warm,Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ (forall r,List.In r((old++fresh)++warm) ->Yau(YoH ws item)r).
Lemma YfZS {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YfZG ws item s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(L&_&_&hp&old&fresh&warm&R&A).
split;[exact L|exists hp,old,fresh,warm;split;[exact R|]].
intros q I;apply A;apply in_or_app;now left.
Qed.
Lemma YfZT {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n a+8<=w2n Yy -> (w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a) ->YbV y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h&H&A&Cap&Low&Ready) &Clear&Buf&hp&old&fresh&warm&Layout&Sep)K88 Fit(Lo&Hi)G D B W.
split.
- exists h;split;[unfold Yn;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(Yjd x y h h ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a R C;specialize(Clear b len R);specialize(Buf b len R).
destruct(Yl7 x h ws item Low Ready b len R)as(_&_&End).
unfold YD,YU in*;apply W;lia.
- split;[exact Clear|split;[exact Buf|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Lim&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
assert(Py:Yn y hp)by(unfold Yn;rewrite G;exact P).
refine(Ysg x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a Cell;pose proof(YuH x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a Cell)as End.
destruct Cell as[C|[C|[C|(r&b&len&I&S&C)]]];unfold YD in C;try solve[apply W;lia].
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away.
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early S)as Before.
unfold YU in Away,Before;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia.
Qed.
End Qju.
Module QbFl.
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
Import QzU Qvo Qyg Qat.
Open Scope N_scope.
  Lemma YfZU prior(L:list table_instance):exists keep,forall q,List.In q keep<->List.In q L/\YgF prior(Yo q).
Proof.
induction L as[|q L[keep IH]].
- exists nil;cbn;tauto.
- destruct(classic(YgF prior(Yo q)))as[H|H].
+exists(q::keep)%list;intro r;cbn;rewrite IH;split.
*intros[<-|R];tauto.
*tauto.
+exists keep;intro r;rewrite IH;cbn;split;[tauto|].
intros([<-|I] &R);tauto.
Qed.
Lemma YfZV {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yks s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->exists L,YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\ (forall q,List.In q L ->lo<=w2n(Yo q) /\ exists prior,YsC s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\ YgF prior(Yo q)).
Proof.
intros(prior&State&Floor).
pose proof State as(rn&rows0&Key&Cap&Dir&Hist&RM&OH&Ext&Cover).
destruct(YfZU prior rows0)as(L&I).
exists L;split.
2:{ intros q InL;apply I in InL as(_&R);split;[exact(Floor _ R)|exists prior;auto]. }
exists prior;split;[exists rn|exact Floor].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
- intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(L++(old++fresh)++warm) ->List.In q(rows0++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
+intros q Hit;exact(Each q(Sub q Hit)).
+intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
+intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
- intros a R;destruct(Cover a R)as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
Qed.
End QbFl.
Module QbFm.
Import QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import QhW Qh9 Qc7 QmA.
Import alignment.
Import Qkt QhW Qh9 Qau QaJ QgY QbA7 QsA.
Local Opaque guestAst Yi evaluate.
Import QDE Qc6 QaS QbA5.
Theorem YfZW {scope:prog 64} input ctxt s0 k sys en st last target rv addr lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en block_lookup_tail st ->Yak st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->w2n fence<=w2n addr ->w2n addr+8<=w2n first ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Sys Active Site Tables Key Low End Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Active)as Root.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
destruct(YqK _ _ st last target rv Site(proj1 Ms)Key Run)as[Eq|(m&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(Ycu st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(Yj m));rewrite Entry;exact Ms).
pose proof(Yf4b m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YD;lia))as MarkHigh.
destruct(Yf4f m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&_).
assert(G:forall k,List.In k Yx7 ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yj before))key=FLOOKUP(globals(Yj st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(reached_trans _ _ _ _ _ _ Active AtW)as Wsys.
destruct(Ycvk input ctxt s0 k sys after_block_read before D Sys Wsys)as(owner&nib&B&Nib&Nlo).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&F0&F1&First&BG&_).
rewrite(G(strlit "bs") (or_introl eq_refl)),BG in B;injection B as<-.
pose proof(YaP _ _ _ _ Wsys)as Time;rewrite Read in Time;cbn[snd]in Time.
assert(Initial:YaJ(w2n first)(globals m)).
{ exists hp;split;[change(Yn(Yj m)hp);rewrite Entry;exact Hp|lia]. }
destruct(Yqo _(Yts(w2n first))_(YbWE(w2n first)) (Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)m fin _ Me Initial Mark Logic.I)as(h&H&Bound&Fit).
assert(Hb:Yn before h)by(change(Yn(Yj before)h);rewrite Next;exact H).
pose proof(reached_trans _ _ _ _ _ _ Root AtW)as All.
assert(W:memory done_ addr=memory before addr).
{ apply(YkW before done_ addr rv(YN _ _(proj1 M)_ _ All));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ h nib addr lower rv D All Hb Fit);assumption||lia. }
change(memory(Yj last)addr=memory(Yj st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(Yj before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
End QbFm.
Module QbFn.
Import Qai.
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
Import QQ QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import QeO.
Import alignment.
Import Qbj Qap QaJ QgY QO5.
Local Opaque guestAst Yi evaluate.
Import Q6t Qajq QbFm.
Theorem YfZX {scope:prog 64} input ctxt s0 k sys en mark after result target rv addr lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en(Yoe(Yh guestFn_get_account_optional))after ->Yak mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->mapped mark ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->w2n fence<=w2n addr ->w2n addr+8<=w2n first ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(Yoe(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->memory result addr=memory mark addr.
Proof.
intros D start Sys Active After R Phase M Key Mark Low End Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(Ydcf mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YD;lia))as H1.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(Ydcf m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YD;lia))as H2.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(YfZW input ctxt s0 k sys en z last target v addr lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Low End Floor U P Time Read)as Hb.
rewrite<-H1;change(memory(Yj result)addr=memory(Yj after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End QbFn.
Module QbFo.
Import Qai.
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
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import QeO.
Import alignment.
Import Qba Qbj Qap Qaz Qx1 Qul QgY QUw QO5 Qgo Q4W QRs Q1v QRI QajZ Qec QajY Qf8.
Local Opaque guestAst Yi evaluate.
Import Qaje QajZ QajY.
Theorem YfZY {scope:prog 64} input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->let buf:=YE bs in Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Yet ex bs tx target ->Yj mark=Yj ex ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->Ygz after tx buf ->reached scope ex(Yoe(Yh guestFn_get_account_optional))after ->evaluate(Yoe(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->Yd5 result bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor buf(Tables&C&Tx&Bx)Order Mode Entry Addr Mark Ca After Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct Mode as[(High&Fit)|(A&B)].
{ rename Tx into A,Bx into B.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(YdaL mark after bs pl rows n bo arr tx log builder msg fence first target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y6S ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Ydar mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Yov ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycu;[exact Hit|exact Ra]|exact(conj(Yj5 after result _ _ Hit Ca)(Yek after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdaL m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y6S after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y6R m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yj5 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ydar m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Yov after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(YdcC input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycu;[exact Final|exact Rf]|exact(conj(Yj5 last result _ _ Final Cf)(Yek last result _ _ Final Ifin))].
}
{
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(Ydb0 true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YJS true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(Ydaw mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YDU ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycu;[exact Hit|exact Ra]|exact(conj(Yj5 after result _ _ Hit Ca)(Yek after result _ _ Hit(conj(Ydc5 false after tx target Aa)(Ydc6 after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Ydb0 false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YJS false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y6R m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yj5 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ydaw m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YDU after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Ydc7 input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycu;[exact Final|exact Rf]|exact(conj(Yj5 last result _ _ Final Cf)(Yek last result _ _ Final Ifin))].
}
Qed.
End QbFo.
Module QbFp.
Import Qai Qaa.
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
Import QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import QhW Qh9 Qc7 QmA.
Import alignment.
Import QhW Qh9 QjU Qfu Qbv Qbh QcU Qap Q7q.
Theorem YfZZ {scope:prog 64} input ctxt s0 k sys dispatch en last lower bs child hp sp a b rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope dispatch ->reached scope dispatch after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yn en hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->w2n bs<=w2n(Yo a) ->w2n bs<=w2n(Yo b) ->YH child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YfF en hp child a b ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YfF last hp child a b.
Proof.
intros D start Sys Active Site U P Bs Heap Limit Floor LA LB Fr Sp Cap(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Run Time.
pose proof(reached_trans _ _ _ _ _ _ Active Site)as W;pose proof(reached_trans _ _ _ _ _ _ Sys W)as Root.
destruct(Ycvk input ctxt s0 k sys after_block_read en D Sys W)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Preserve:forall r,w2n bs<=w2n(Yo r) ->YaT en hp r ->YaT last hp r).
{ intros r Low R;apply(Yfc en last hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base&Width&Wide&Rep) &_).
pose proof Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
pose proof Lay as((HR&NR&OR) &KL&KN&_).
intros base len addr Seg(Lo&Hi);pose proof(YcE en hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&End).
assert(BsLo:w2n bs<=w2n addr)by(destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
apply(YkW en last addr rv(YN _ _ C _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib addr lower rv D Root Heap Limit ltac:(lia)Nib ltac:(lia)ltac:(lia)U P Run Time). }
assert(Slots:forall f,f=168 \/f=176 ->load_table(memory last)child f=load_table(memory en)child f).
{ intros f Fld;unfold load_table;f_equal.
assert(High:scratchStart<=w2n(child+n2w f)%w)by(destruct Fr as(Low&End&_);change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia).
pose proof Ra as((Base&Width&Wide&Rep) &_).
destruct(YcE en hp _ _ _ _ Rep Base Wide(Yo a)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
apply(Ydyt input ctxt s0 k en last rv nib _ hp sp lower D Root High Heap Limit Sp);[|exact U|exact P|exact Time|exact Nib|change(w2n hp<=scratchStart)in Limit;lia|exact Run].
destruct Fr as(Low&End&_);change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia. }
unfold YfF;rewrite !Slots by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Preserve a LA Ra)(conj(Preserve b LB Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbFp.
Module QbFq.
Import QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import Qc7.
Import alignment.
Import Qkt QaJ QgY QbA7 QsA.
Local Opaque guestAst Yi evaluate.
Import QDE Qc6 QaS Qx5 Qajr QBp QjU Qb2 Qap QbFp.
Theorem YfZa {scope:prog 64} input ctxt s0 k sys dispatch st last target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope dispatch ->reached scope dispatch block_lookup_tail st ->Yak st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YH child ->YfF st floor child a b ->Ybi st child msg ->w2n bs<=w2n(Yo a) ->w2n bs<=w2n(Yo b) ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->exists next,YfF last next child a b.
Proof.
intros D start Sys Active Site Tables Key Sp Cap Fr Rows Links LA LB Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)Active)Site)as Ms.
destruct(YqK _ _ st last target rv Site(proj1 Ms)Key Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exists floor;exact(Yi5 st last _ _ _ _ Eq Rows).
- pose proof(Ycu st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(YoC st en _ _(f_equal(@memory _ _)Entry)Links)as Le.
destruct(YGI en bs pl rows n bo arr tx log builder msg fence first child floor a b Re(Yi5 st en _ _ _ _ Entry Rows)(proj1 Le)(proj2 Le))as(hp&Hp&Al&Hi&Reb).
pose proof(YdBl en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Re Hp Fr Reb(proj1 Le)(proj2 Le)K Mark)as Rf.
assert(Initial:YaJ(w2n hp)(globals en))by(exists hp;exact(conj Hp(conj(N.le_refl _)Hi))).
destruct(Yqo _(Yts(w2n hp))_(YbWE(w2n hp)) (Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)en fin _ Me Initial Mark Logic.I)as(h&H&Bound&Fit).
assert(Hb:Yn before h)by(change(Yn(Yj before)h);rewrite Next;exact H).
destruct(Yf4f en fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&_).
assert(G:forall k,List.In k Yx7 ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yj before))key=FLOOKUP(globals(Yj st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&BG&_).
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold Yx7;cbn[List.map List.In];tauto]).
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Active AtW))as Time;rewrite Read in Time;cbn[snd]in Time.
pose proof(YfZZ input ctxt s0 k sys dispatch before done_ lower bs child h sp a b rv D Sys Active AtW U P(eq_trans(G _(or_introl eq_refl))BG)Hb Fit Floor LA LB Fr S Cap(Yi5 fin before _ _ _ _ Next(Ydcg fin hp h child a b Rf Bound))Read ltac:(lia))as Done.
exists h;exact(Yi5 done_ last _ _ _ _ Exit Done).
Qed.
End QbFq.
Module QbFr.
Import Qai.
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
Import QQ QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import QeO.
Import alignment.
Import Qbj Qap QjU Qb2 QBp Qx5 QaJ QgY QO5 Qaji QsA.
Local Opaque guestAst Yi evaluate.
Import Q6t Qx5 Qajr QBp QjU Qb2 Qap QbFq.
Theorem YfZb {scope:prog 64} input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en(Yoe(Yh guestFn_get_account_optional))after ->Yak mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->mapped mark ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YH child ->Ybi mark child msg ->YfF mark floor child a b ->w2n bs<=w2n(Yo a) ->w2n bs<=w2n(Yo b) ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(Yoe(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->exists next,YfF result next child a b.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Fr Links Rows LA LB Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
destruct(YGI mark bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows(proj1 Links)(proj2 Links))as(h&H&Al&Lim&Rm0).
set(row:=Build_record_table 8 20 24 32).
pose proof(YdBk mark after bs pl rows n bo arr tx log builder msg fence first h child a b row target "addr" M R H Fr Rm0(proj1 Links)(proj2 Links)(or_introl eq_refl)Key Mark)as RowA.
pose proof(Ydci mark after bs pl rows n bo arr tx log builder msg fence first row "addr" target child R(or_introl eq_refl)M Key Mark Fr Links)as LinkA.
pose proof(YdcH mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Yx7)by(unfold Yx7;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- exists h;exact(Yi5 after result _ _ _ _ Hit RowA).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(YoC after m _ _(f_equal(@memory _ _)Fm)LinkA)as Lm.
destruct(YGI m bs pl rows n bo arr tx log builder msg fence first child h a b Rm(Yi5 after m _ _ _ _ Fm RowA) (proj1 Lm)(proj2 Lm))as(hm&Hm&Am&Fitm&Rm').
pose proof(YdBk m z bs pl rows n bo arr tx log builder msg fence first hm child a b row target "addr" M2 Rm Hm Fr Rm' (proj1 Lm)(proj2 Lm)(or_introl eq_refl)K2 Write)as RowZ.
pose proof(Ydci m z bs pl rows n bo arr tx log builder msg fence first row "addr" target child Rm(or_introl eq_refl)M2 K2 Write Fr Lm)as Lz.
pose proof(YdcH m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yj m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
destruct(YfZa input ctxt s0 k sys en z last target v child hm a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Fr RowZ Lz LA LB Floor U P Time Read)as(next&RowsT).
exists next;exact(Yi5 last result _ _ _ _ Final RowsT).
Qed.
End QbFr.
Module Qlb.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QeR QUO Qw2 Qau QeU Qad Qae.
Open Scope N_scope.
  Lemma YKF {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a.
Proof.
intros(_&_&_&Block&Tx&Msg&_&_&_&_&_&_&_&Group&_)a[B|[T|[M|(r&b&len&I&Seg&W)]]];unfold YD in*;try lia.
destruct(proj1 Group r I)as(Ready&Apart).
pose proof(Ylb bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yerk s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
lia.
Qed.
Theorem YfZc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yff s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Ix H P Al Span BG TG D B Keep.
destruct(YCH s bs pl rows n bo arr tx log builder msg fence first Ix)as(h&old&fresh&warm&L).
pose proof(proj1 L)as Layout.
pose proof(proj1 Layout)as Ptr;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(proj2(Ydet s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P Al Span BG TG D B _)).
intros a Cell;apply Keep.
- exact(YKF s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
- exact(YuH s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.
End Qlb.
Module Qou.
Import QaD Qaa.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qap Qbv Qbe QaJ QadQ QjU QcU Qfu Qb2 Qbh Qa9 QBp Qw2.
Lemma YfZd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YfF s floor child a b ->Ybi s child msg ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr) -> (forall off,off=168 \/off=176 ->Yl t child off=Yl s child off) ->YfF t hp child a b/\Ybi t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(h&H&Al&Lim&R').
assert(h=hp)by(unfold Yn in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(YdBo s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(A&B).
pose proof G as(h&_&_&_&Ptr&_&_&BT&TF&Fence&Top&First&_).
assert(h=hp)by(change(Yn s h)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Ylb bs pl rows n bo arr tx log builder fence first)as Prefix.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(P:forall r,YaT s hp r ->Yau owns r ->YaT t hp r).
{ intros r Row Sep;apply(Yfc s t hp r Row Dom Byte);intros base len addr Seg(Start&End).
pose proof(proj1 Row)as Ready.
pose proof Row as((Base&Width&Wide&Rep) &_).
pose proof(YcE s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
pose proof(Yerk s hp r bs base len Ready Seg(Sep _ _ base len Prefix Seg)).
apply Keep;lia. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)child i=load_table(memory s)child i)by(intros i I;unfold load_table;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;f_equal;apply Keep;rewrite Off by lia;lia. }
destruct R' as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
split;[unfold YfF;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybi in*;rewrite !C,!M by auto;exact L.
Qed.
End Qou.
Module QbFs.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac Qaj.
Import Qan QaB Qab Qaz.
Import alignment.
Import QeO.
Import alignment.
Import Qba Qap Qb2 Qaz Qx1 Qf8.
Local Opaque guestAst Yi evaluate.
Import QbFo Qbv Qajt QyM QeU QbA9 QbFn QbFr QdJ.
Theorem YfZe input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account_optional in reached QG.entry_call start main sys ->reached main sys opt en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yff en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yet en bs tx target ->YH child ->Ydk en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->Yff t bs pl rows n bo arr tx log builder msg fence first/\ Ydk t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order(Ix&Handles)Key Mode Fr(_& (floor&Rows) &Links)Sp Cap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
pose proof Ix as(R&Cache&Ac&Bl).
assert(Phase:QbA9.account_key_phase true en tx target).
{ destruct Mode as[(Hi&Fit)|(Ar&Br)];[left;auto|now right]. }
unfold opt in Run;rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")_ _ _ _ eq_refl Run)as(after&Mark&Tail).
assert(A:reached opt en(Yoe opt)after).
{ unfold opt at 1;rewrite(proj1 installed_account_marks);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Mark)]. }
pose proof(Y6R en after bs pl rows n bo arr tx log builder msg fence first(YE bs) (Build_record_table 8 20 24 32) "addr" target R Cache(or_introl eq_refl)eq_refl Me Key Mark)as Ca.
pose proof(YfZY input ctxt s0 k sys en en after t rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode eq_refl Key Mark Ca A Tail)as It.
pose proof R as(hp&_&_&_&Hp&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
assert(W:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory en)msg off).
{ intros off Fit;unfold load_table;apply f_equal;apply(YfZX input ctxt s0 k sys en en after t target rv(msg+n2w off)%w lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark);try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Qajt.ordered_message_handles in*.
split;[split;[exact It|unfold Qajt.ordered_message_handles;rewrite !W by lia;exact Handles]|].
split;[exact(proj1 It)|split].
- apply(YfZb input ctxt s0 k sys en en after t target rv child floor rowA rowB sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark Sp Cap Fr Links Rows);try assumption.
+rewrite(proj1 Rows),(proj1 Links);exact(proj1 Handles).
+rewrite(proj1(proj2 Rows)),(proj2 Links);exact(proj2 Handles).
- assert(Keep:forall off,off<=176 ->load_table(memory t)child off=load_table(memory en)child off).
{ intros off Bound;unfold load_table;apply f_equal.
apply(Yf4h input ctxt s0 k sys en en after t target rv(child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark Sp);try assumption;destruct Fr as(F&B&_);change scratchEnd with 2965299200 in B;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ybi;rewrite !Keep by lia;rewrite !W by lia;exact Links.
Qed.
Import Qb2g QaB QT QU Qaw Qan Qah QQ Qac QbC Qab Qaj QJ Qfv Qic QY QN Qu2 QG Qby.
Open Scope N_scope.
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qbt QDV QRS Qlb Qou.
Theorem YfZf input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account in reached QG.entry_call start main sys ->reached main sys opt en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yff en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yet en bs tx target ->YH child ->Ydk en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->Yff t bs pl rows n bo arr tx log builder msg fence first/\ Ydk t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order Ix Key Mode Fr Links Sp Cap Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yd8B input ctxt s0 k en t rv D Root Run)as(args&ls0&result&z&A0&L0&Get0&HighK).
unfold opt in Site,Run;rewrite YxI in Site,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yed _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qda.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
destruct(YfZe input ctxt s0 k sys e z target result child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB D Sys Read U P Time Floor Order(lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)K(YC6 en e bs tx target Mode eq_refl eq_refl eq_refl)Fr(Ynt en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Links)Sp Cap Get0)as(Iz&G& (floor&Rows) &L).
pose proof G as(hp&_&_&_&Ptr&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
set(b:=set_var(strlit "a")result(set_locals(locals en)z))in*.
destruct(YaG empty_test final_account b last rv eq_refl Tail)as(u&Test&End).
assert(Eq:Yj t=Yj u)by exact(eq_trans Frame(Ykz _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame z u hp top).
{ destruct(YrC _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->].
2:{ exists hp;constructor;try assumption;try reflexivity;try(split;[lia|exact Lim]);intros;reflexivity. }
assert(At:reached main sys Yg7 b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YrW Yg7 panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(returning_empty_account_heap_frame start b u hp Map(Qaw.Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Sys At)Ptr Al Lim ltac:(lia)Empty)as(next&H&_).
exists next;destruct H;constructor;assumption. }
destruct Heap as(top&Hframe);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
pose proof(YfZc z u bs pl rows n bo arr tx log builder msg fence first hp top Iz Ptr Ht Align Span BG TG Dom Byte(fun a _=>Older a))as Iu.
pose proof(lookup_handles_data u t _ _ _ _ _ _ _ _ _ _ _ _ Iu(f_equal(@Yx HostMemory)Eq) (f_equal(@memaddrs 64 HostMemory)Eq)(f_equal(@be 64 HostMemory)Eq))as It.
split;[exact It|split;[exact(proj1(proj1 It))|]].
assert(Slots:forall off,off=168 \/off=176 ->Yl t child off=Yl z child off).
{ intros off Dis;unfold Yl;apply HighK;destruct Fr as(F&B&_);change scratchEnd with 2965299200 in B;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfZd z t bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB hp G Ptr Rows L(eq_trans(f_equal(@memaddrs 64 HostMemory)Eq)Dom)(eq_trans(f_equal(@be 64 HostMemory)Eq)Byte) (fun a _ Bound=>eq_trans(f_equal(fun x=>memory x a)Eq)(Older a Bound))Slots)as(Rt&Lt).
split;[exists hp;exact Rt|exact Lt].
Qed.
End QbFs.
Module QbFt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QN Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qak QbK Qaq Qac Qfa Qm7 Qob QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import QyM Qakv QrX.
Import Parameters SourceSemantics.
Lemma indexed_stack_writer {F} root(start:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped start ->YH ev ->forall site f args,YcN f=true ->YJ site f args ->YcR root start(fun x=>YeN x ev rec bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbM k 7 f((proj1(forallb_forall _ _))Ks f(YCc f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd9Q x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd9P(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd9O(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Ydej x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Ydek(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(Ydel(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.
Import Qb4x.
Definition blob_effect:=Qb4x.blob_effect.
Definition Yern:=Qb4x.Yern.
Local Opaque guestAst.
End QbFt.
Module QVo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf QbI Qbc QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ ProtectedGlobal.
Import Qam QZ.
Local Opaque Yi guestAst evaluate dispatcher.
Import lemmas.
Import QcO Qbr.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Definition YrS:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Const(n2w 5)].
Definition YfZg(e:exp 64):exp 64:=panLang.Load One(Op asm.Add[e;panLang.Const(n2w 32)]).
Definition YF3:=YfZg(Ybc(strlit "ev")112).
Definition balance_tail:prog 64:=match Yh guestFn_op_selfbalance with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example balance_shape:Yh guestFn_op_selfbalance=Seq YrS(DecCall(strlit "a")One(strlit "get_account")[YF3]balance_tail).
Proof. reflexivity. Qed.
Lemma YfZh {F}(s t:state 64 F)ev r addr:mapped s ->YF s ev ->(forall i,List.In i Yd3l ->addr<>(ev+n2w i)%w) ->evaluate(YrS,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Sep Run;destruct mark_slot_programs as(Calls&Globals).
pose proof(YDT YrS s ev(Ydz Yd3m)Yd3l addr(proj1 M)Ev(YA1 _ _ Globals) (Yx9 _ _ Calls)eq_refl Sep)as Safe.
exact(Yh0 YrS s addr(proj1 M)Safe(YrS,s)(reached_root _ _)eq_refl r t Run).
Qed.
Lemma YfZi {F}(s:state 64 F)ev msg target vs:mapped s ->YH ev ->YF s ev ->Yl s ev 112=Word msg ->Yl s msg 32=Word target ->extra.OPT_MMAP(eval s)[YF3]=Some vs ->vs=[ValWord target].
Proof.
intros M Fr Ev Ptr Field;pose proof(YOd s _ _ _(YdQ s _ ev 112 Ev)(Ycr s ev 112 M Fr ltac:(lia)eq_refl)Ptr)as Msg.
change(eval s(Ybc(strlit "ev")112)=Some(ValWord msg))in Msg.
unfold YF3,YfZg;cbn[extra.OPT_MMAP eval];rewrite Msg;cbn[extra.OPT_MMAP];change(match mem_load One(msg+(n2w 32+n2w 0))%w(memaddrs s) (memory s) (structs s)with Some v=>Some[v]|None=>None end=Some vs ->vs=[ValWord target]).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(memory s(msg+n2w 32)%w=Word target)in Field;rewrite Field;intros[= <-];reflexivity|discriminate].
Qed.
End QVo.
Module QbFu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qaa Qfx Qgu QaV Qfa Qbo.
Local Opaque Yi guestAst evaluate dispatcher.
Import QG QoG.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Import Qa7 QVo.
  Theorem YfZj {F} root(start s t:state 64 F)ev msg target r(P:state 64 F->Prop):reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YH ev ->w2n msg+40<=scratchStart ->Yl s ev 112=Word msg ->Yl s msg 32=Word target -> (forall x,P x ->YF x ev) -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall stmt x y o fuel,Yeo(effect_function YcN fuel)stmt=true ->mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaX o ->P y) -> (forall en z v,reached root start(Yh guestFn_get_account)en ->Ya en(strlit "addr")target ->P en ->evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yah r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YrS,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Phrase YrS s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good||contradiction. }
pose proof(Phrase YrS s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yl mid ev 112=Word msg).
{ unfold Yl;rewrite(YfZh s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid msg 32=Word target).
{ unfold Yl;rewrite(YfZh s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YF3]balance_tail)in*.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YF3])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZi mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YF3](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as<- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YI _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yip(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End QbFu.
Module QJ8.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qak.
Import Qkh QEx Qkz QPT Qj5 QaP Qa3 QR7 Qvr Qa7 QwK.
Import Qbe.
Import FrameIterationWork.
Import QBh Qbu Qgp Qa2 Qvj Qbp QG.
Import SourceSemantics.
Import QT QN QU QdS Qap Qab QdH.
Import asm.
Import QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap Qa7 QN QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qmv Qe0 Qjy SiteTracker Qvj Qqb.
Import Ql5 QwK Qgp Qab QT QN QU Qap Qa2 Qpy Qa7 QaM Qak QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qbu Qap Qwz QiK QbCI Qil QjF QN QT QJ.
Open Scope N_scope.
Import QbFQ QbF.
Import FrameIterationWork Qbc.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qak QU QJ QT QN Qab QDZ Q6z QCU QdS Qbc FrameIterationWork.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaQ QeG QaH Qby.
Import QEx Qkz QPT Qj5 QR7 Qvr.
Import Qbp.
Import QdS QdH QmZ.
Import QaP Qf0 QpE.
Import Qbe QnC Q4b QP5 QE1.
Import QV0 Qkh.
Import Qg2 QBh Qmv Qe0 Qjy Qvj Qqb QwK QU Qpy Qa7 QaM Qak QG.
Import ProtectedGlobal Qat Qa9.
Import Qbu Qap Qwz QiK QbCI Qil QjF QN QT QJ QbFQ QbF Qbc Qa2.
Import FrameIterationWork.
Import Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qpy Qat Qa9.
Import Qbc QeG QaH Qby.
Import Qak QPT Qj5 Qbp QG Qa3.
Import QaQ Qkz.
Import QCU.
Import QCu.
Import QbF Qwz QiK QbCI Qil QjF.
Import QEx.
Import QR7 Qvr.
Import FrameIterationWork.
Import QmD QQi.
Import QdS QdH QmZ.
Import QaP Qf0 QpE QJ.
Import QU Qap Qa7 QN QT QnC Q4b QP5 QE1 Qa2.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp Qab.
Import Qbe SiteTracker.
Import Qkh.
Import MessageFields.
Import QaM Qe0 Q0m.
Import QbFQ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qpy Qat Qa9.
Import QeG QaH Qby.
Import QPT Qj5 Qbp.
Import QaQ.
Import QCU.
Import QbF Qwz QiK QbCI Qil QjF.
Import QEx.
Import QR7 Qvr.
Import QmD QQi.
Import QdS QdH QmZ.
Import QaP Qf0 QpE.
Import Qa7 QnC Q4b QP5 QE1.
Import Qbu.
Import QV0.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp.
Import Qbe SiteTracker.
Import Qkh.
Import MessageFields.
Import QaM Qe0 Q0m QbFQ.
Import QN QT QJ QU QPP QG QQh Qow Quj QbX Qak QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import QDZ.
Import Qa9G Q6z Qa2 Qap QF7.
Import ProtectedGlobal Qa3C.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YBO {F} root(start s z:state 64 F)op fname hbody ret: (exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf(fname)))) ->FLOOKUP Yi(fname)=Some([], (hbody,One)) ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->exists en t value,reached root start(hbody)en/\ Yj en=Yj s/\evaluate(hbody,en)=(Some(panSem.Return value),t) /\Yj z=Yj t.
Proof.
intros Route Fn C O At Run.
destruct Route as(n&R).
pose proof(YH3 _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yl2 _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(YrT _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Tick:clock s<>0).
{ pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(fname)[](hbody)ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.
Lemma YBN {F} root(start s z:state 64 F)op fname hbody exn: (exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf(fname)))) ->FLOOKUP Yi(fname)=Some([], (hbody,One)) ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->exists en t,reached root start(hbody)en/\ Yj en=Yj s/\evaluate(hbody,en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t.
Proof.
intros Route Fn C O At Run.
destruct Route as(n&R).
pose proof(YH3 _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yl2 _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yi(fname) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Entry:QJ.entry_call s(fname)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=hbody).
{ assert(Look:lookup_code(code s)(fname)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yal _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(hbody,en))as[[res|]u]eqn:Body in Run; [destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+exact(conj eq_refl(conj Body eq_refl)).
Qed.
  Definition YDf:list N:=[71;49;59;63;60;84;93].
Definition YuP(op:N):decl 64:=match op with|71=>guestFn_op_selfbalance|49=>guestFn_op_balance|59=>guestFn_op_extcodesize|63=>guestFn_op_extcodehash|60=>guestFn_op_extcodecopy|84=>guestFn_op_sload|_=>guestFn_op_tstore end.
Definition YfZk(op:N):mlstring:=match op with|71=>strlit "op_selfbalance"|49=>strlit "op_balance"|59=>strlit "op_extcodesize"|63=>strlit "op_extcodehash" |60=>strlit "op_extcodecopy"|84=>strlit "op_sload"|_=>strlit "op_tstore" end.
Lemma YIc op:List.In op YDf ->exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf(YfZk op))).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];eexists;reflexivity. Qed.
Lemma YIb op:List.In op YDf ->FLOOKUP Yi(YfZk op)=Some([], (Yh(YuP op),One)).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.
    End QJ8.
Module QbFv.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf Qbc QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaa Qbo.
Import Qkh QaK QEx Qkz QPT Qj5 QaP Qa3 QR7 Qa7 QwK.
Import Qbe.
Import FrameIterationWork.
Import QBh Qbu Qgp Qa2 Qvj Qbp.
Import SourceSemantics.
Import QT QN Qap Qab QdH QaK.
Import asm.
Import QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QaK QaO Qap Qa7 Qaa QN QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qcf Qmv Qe0 Qjy SiteTracker Qbo Qvj Qqb.
Import Ql5 QwK Qgp Qab QT QN Qap Qa2 Qpy QaO QaK Qa7 QaM Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qbu Qap Qwz QiK Qil QjF QN QT QJ.
Open Scope N_scope.
Import QbFQ QtB QbF.
Import FrameIterationWork Qbc.
Local Opaque Yi guestAst evaluate dispatcher.
Import QJ QT QN Qab Q6z Qbc FrameIterationWork.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaQ QeG QaH Qby.
Import QEx Qkz QPT Qj5 QR7.
Import Qbp.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import Qbe QnC Q4b QP5 QE1.
Import QV0 Qkh.
Import Qg2 QBh Qmv Qe0 Qjy Qbo Qvj Qqb QwK Qpy QaO QaK Qa7 QaM Qaa.
Import ProtectedGlobal Qat Qa9.
Import Qbu Qap Qwz QiK Qil QjF QN QT QJ QbFQ QtB QbF Qbc Qcf Qa2.
Import FrameIterationWork.
Import Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qpy Qat Qa9.
Import Qbc QeG QaH Qby.
Import QPT Qj5 Qbp Qa3.
Import QaQ Qkz.
Import QCu.
Import QbF Qwz QiK Qil QjF.
Import QEx.
Import QR7.
Import FrameIterationWork.
Import QmD QQi.
Import QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qap Qa7 QN QT QnC Q4b QP5 QE1 Qa2.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qjy Qbo Qvj Qqb Qaa Ql5 QwK Qgp Qab QaK.
Import QaO Qbe SiteTracker.
Import Qkh.
Import MessageFields.
Import QaM Qcf Qe0 Q0m.
Import QbFQ QtB.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qpy Qat Qa9.
Import QeG QaH Qby.
Import QPT Qj5 Qbp.
Import QaQ.
Import QbF Qwz QiK Qil QjF.
Import QEx.
Import QR7.
Import QmD QQi.
Import QdH QmZ.
Import QaP Qf0 QpE.
Import Qa7 QnC Q4b QP5 QE1.
Import Qbu.
Import QV0.
Import Qg2 QBh Qmv Qjy Qvj Qqb Qaa Ql5 QwK Qgp.
Import QaO Qbe SiteTracker.
Import Qkh.
Import MessageFields.
Import QaM Qe0 Q0m QbFQ QtB.
Import QN QT QJ QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qbo Qa9G Q6z Qa2 Qcf Qap QaK QF7.
Import ProtectedGlobal Qa3C.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YfZl:list N:=[85;255].
Definition Ywi(op:N):decl 64:=match op with 85=>guestFn_op_sstore|_=>guestFn_op_selfdestruct end.
Definition YfZm(op:N):mlstring:=match op with 85=>strlit "op_sstore" |_=>strlit "op_selfdestruct" end.
Lemma YXW op:List.In op YfZl ->exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf(YfZm op))).
Proof. intros[<-|[<-|[]]];eexists;reflexivity. Qed.
Lemma YXV op:List.In op YfZl ->FLOOKUP Yi(YfZm op)=Some([], (Yh(Ywi op),One)).
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Lemma YfZn {F}(x z o:state 64 F)root stack ev rec tail l bs tx msg fence first a e r:YwN[96;104]a e=true ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros Sq N(Lx&Cx&Ox)Run Flow.
pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaK _ _ _ N)as((Fe&_) &_).
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B0&_).
refine(YfXJ x z o root stack ev rec tail l bs tx msg fence first N(proj2(Ybr _ _ _ _ Run))D B0 _ Lx Cx Ox).
intros addr Aw;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]]; [rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
  End QbFv.
Module QbFw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ Qag ProtectedGlobal Qae Qad QY.
Import QZ Qaa Qfx Qgu Qak QbK Qaq QaV Qac Qaf QgH QaF Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qadc Qdx QMy Qct QtD QwK Qvj Qgp.
Import SourceSemantics.
Import QbCT QeI Qah Qag.
  Import QbEY QbCW QbDO.
  Definition YfZo(f:mlstring):=division_boundary f||bool_decide(f=strlit "u256_addmod") ||bool_decide(f=strlit "calculate_blob_gas_price").
Definition YfZp op:=Yyl YfZo 5 op.
Import QbCW Qfp Qkh QbDI QdX QfP Qb1 QeI Qgz QDZ QaF.
  Lemma YfZq input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec a v ws site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YH ev ->w2n rec+104<=w2n ev ->Yna ev rec a ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n a ->YfZo f=true ->YJ site f args ->YcR Yz s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros D start Root Fr Gap Cls Ws Fa B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold YfZo,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Stack|Div]|Mul]|Add]|Blob].
- exact(YD9 Yz s ev rec a v Ms Fr Gap Cls site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_divmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k divide_words _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_mulmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k multiply_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_addmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k add_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yh guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_calculate_blob_gas_price)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k blob_price _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
Qed.
  Theorem YfZr input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a ws op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YfZp op=true ->eval s Yar=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->Yna ev rec a ->Yfq ev rec a ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n a ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Check Fetch Fr Gap Cls Hand Ws Fa Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Body Good.
unfold YfZp,Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yjn Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YH3 _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yl2 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(YvW Yz s P Transport _(Yqm _ _ P Transport YfZo(fun site f args B H=>YfZq input ctxt s0 k s ev rec a(memory s a)ws site f args D Root Fr Gap Cls Ws Fa B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Lemma YfZs input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec l ws site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->YfZo f=true ->YJ site f args ->YcR Yz s(fun x=>placeP x ev rec l)site f args.
Proof.
intros D start Root Fr Gap Ws B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold YfZo,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Stack|Div]|Mul]|Add]|Blob].
- exact(Y8o Yz s ev rec l Ms Fr Gap site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_divmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k divide_words _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YH8 x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_mulmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k multiply_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YH8 x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_addmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k add_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YH8 x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yh guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_calculate_blob_gas_price)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k blob_price _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YH8 x z ev Fr K 88 ltac:(lia));exact L88.
Qed.
Theorem YfZt input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l ws op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YfZp op=true ->eval s Yar=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Check Fetch Fr Gap Ws Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>placeP x ev rec l).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Body Good.
unfold YfZp,Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yjn Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YH3 _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yl2 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(YvW Yz s P Transport _(Yqm _ _ P Transport YfZo(fun site f args B H=>YfZs input ctxt s0 k s ev rec l ws site f args D Root Fr Gap Ws B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeG u t ev rec(f_equal(@Yx _)End)(YdzT entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import QAx Qlh QaR Qey QdM QeY Qbu QMI.
  Theorem YfZu input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfZp op=true ->Y1V op=true ->eval a Yar=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) -> (forall owns,Y7 a bs tx msg fence first owns ->Y7 out bs tx msg fence first owns) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call Tables C.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
destruct(Y99 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yy)with scratchStart in Hi.
apply(YfLL a out root stack ev rec tail l bs tx msg fence first N Live Tables).
- exact(proj2(YWI input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
exact(YfZr input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hand W ltac:(lia)(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
Import QeI QQ QG QN QT Qah QJ Qae Qad.
Import Parameters.
Import QQ7 QMy Qgu Qfx QtD Qct Qgz QZ Qap Qaa QbK Qac QY Qab Qaj Qao Qak QU Qag ProtectedGlobal QaG QaF FrameIterationWork Qaf QaV Qbc Qat Qaq.
  Theorem YfZv input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec op ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YfZp op=true ->eval s Yar=Some(ValWord op) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n ws+640<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Site Check Fetch Fr Rec Gap St Ws Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ye1x s t ev rec _(w2n ws+640)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(Yjn Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>Ye1v s x ev rec(w2n ws+640)).
intros z r Run Good.
refine(Yd94 Yz s P(fun x y D0 _ _=>Ye1w s x y ev rec(w2n ws+640)D0)YfZo _ Ms 5 op(Ya2 s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
unfold YfZo,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Basic|Div]|Mul]|Add]|Blob].
- destruct(YDF Yz s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached Yz s(Yh guestFn_u256_divmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfSm input ctxt s0 k divide_words en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yiu YNl Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yl u ev off=Yl x ev off).
{ intros off H;unfold Yl;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached Yz s(Yh guestFn_u256_mulmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfSm input ctxt s0 k multiply_mod en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yiu YNl Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yl u ev off=Yl x ev off).
{ intros off H;unfold Yl;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached Yz s(Yh guestFn_u256_addmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfSm input ctxt s0 k add_mod en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yiu YNl Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yl u ev off=Yl x ev off).
{ intros off H;unfold Yl;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yh guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached Yz s(Yh guestFn_calculate_blob_gas_price)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfSm input ctxt s0 k blob_price en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yiu YNl Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yl u ev off=Yl x ev off).
{ intros off H;unfold Yl;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.
Import QVS QBh QfB QV8 Qmi Qau Qgb.
  Theorem YfZw input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfZp op=true ->Y1V op=true ->eval a Yar=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
destruct(Y99 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yy)with scratchStart in Hi.
destruct(YfZt input ctxt s0 k a out ev rec l ws op D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfZv input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
pose proof(proj2(YWI input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YvG a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
  assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeY a p b len ->forall x,YD b len x ->w2n ws+640<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YEa a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YfC a ev rec Act)|exact(YfC a p r(Tl p r I))]).
destruct(YJt a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YD in Cw;split;lia. }
apply(YV8 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YAd a ev rec hp x(YfC a ev rec Act)Fe Hp A)as[X|X].
+destruct(YLi a ev rec hp x(YfC a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YVg a ev rec base(w2n cap)hp(YfC a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]]; [rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:Yna ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(YfZr input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.
Import Q4X QkM Q9Y Qbh.
  Lemma YfZx {F}(s t:state 64 F)bs tx msg fence first owns P lo:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->P(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall hp,Yn s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Low Kh BG TG Dom Be Keep.
pose proof(YrV s bs tx msg fence first owns P Ro Rp)as RU.
pose proof RU as(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Rest).
apply(Yen t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
apply(YexI s t bs tx msg fence first hp hp _ RU H); [unfold Yn in*;rewrite Kh;exact H|exact A|lia|exact BG|exact TG|exact Dom|exact Be|].
intros old fresh warm B T W Gr a[C|[C|[C|(r&b&len&I&S&Cell)]]];apply(Keep hp H);unfold YD in*;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Live);destruct(YcE s hp _ _ _ _ Live Base Stride b len S)as(L&Size&End);try lia.
all:pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len(or_intror Pfx)S)as Away;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
  Theorem YfZy input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfZp op=true ->Y1V op=true ->eval a Yar=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) -> (exists P,Y7 a bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88)) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P&Rp&Pfx)C.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
destruct(Y99 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
destruct(YfZv input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(YfZu input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first D Site Check Priced Fetch M N Live Call);[|exact C].
intros owns Ro.
pose proof Ro as(h&_&_&_&H&_&Hi&_).
change(w2n Yy)with scratchStart in Hi.
apply(YfZx a out bs tx msg fence first owns P(w2n ws+640)Ro Rp Pfx Fit); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros hp Hp x X Y;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Wint x X ltac:(lia)).
Qed.
End QbFw.
Module QbFx.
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
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qkh QEx Qkz QPT Qj5 QaP Qa3 QR7 Qa7 QwK.
Import Qbe.
Import FrameIterationWork.
Import QBh Qbu Qgp Qa2 Qvj Qbp.
Import SourceSemantics.
Import Qab QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QN QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qmv Qe0 Qjy SiteTracker Qvj Qqb.
Import Ql5 QwK Qgp Qab QT QN Qap Qa2 Qpy Qa7 QaM QJ.
Import SourceSemantics Parameters.
Import Qa9 Qwz QiK Qil QjF.
Import Q1E QfW Ql5 QXc.
Import QaQ Qa7.
Import QbF.
Import QE1 Q4b.
Import QmD QQi.
Import SiteTracker.
Import MessageFields.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3.
Import Qkz.
Import Qa9G Qa2 QF7 Qa3C.
Import QmZ QkO Qbe Qadc Qdx QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu QMI QN QT QJ.
Import Qap Qab ProtectedGlobal FrameIterationWork Qbc Qat.
Import QBh QbFw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YfZz:list N:=[8;74].
Lemma Yfa0(b:N):List.In b YfZz ->YfZp(n2w b)=true/\Y1V(n2w b)=true.
Proof. intros[<-|[<-|[]]];vm_compute;split;reflexivity. Qed.
End QbFx.
Module QbFy.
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
Import QAw Qam QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaH.
Import SourceSemantics.
Import QbCI QfB QwM Q4N QjF Qap QaS.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import extra.
Import option.
Import Qib QU QcI Qam.
Local Transparent evaluate.
  Lemma Yfa1 {F}(z x:state 64 F)rec w:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Ya z(strlit "snapshot")w ->evaluate(Yrm,z)=(None,x) ->globals x=globals z/\forall a,a<>(rec+n2w 24)%w ->memory x a=memory z a.
Proof.
intros Cur Snap E;unfold Yrm in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[eval ?u(YfP _ _)]=>rewrite(YdQ u _ _ 24 Cur)in E end.
cbn[eval]in E;unfold Ya in Snap;rewrite Snap in E;cbn[ValWord flatten]in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem)as[m|]eqn:Store end;[|discriminate E].
injection E as<-.
split;[reflexivity|intros addr Sep];apply(YEB addr(rec+n2w 24)%w[Word w] (memaddrs z) (memory z)m);[split;[exact Sep|exact I]|exact Store].
Qed.
Local Opaque evaluate.
  Theorem Yfa2 {F}(z x:state 64 F)ev rec w:mapped z ->mapped x ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Ya z(strlit "snapshot")w ->evaluate(Yrm,z)=(None,x) ->YH ev ->w2n rec+104<=w2n ev ->YcG z ev rec -> (forall a,YeP z ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n ev)) ->YcG x ev rec/\(forall a,YeP x ev a ->YeP z ev a) /\ forall j,(j=8 \/j=88 \/j=232) ->memory x(ev+n2w j)%w=memory z(ev+n2w j)%w.
Proof.
intros Mz Mx Cur Snap Run Fr Gap Pk Where.
destruct(Yfa1 z x rec w Cur Snap Run)as(G&Keep).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R24:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,YeP z ev a ->memory x a=memory z a).
{ intros a A;apply Keep;intro E;subst a;destruct(Where _ A)as[E|[E|(Lo&_)]]; [apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by lia;lia|apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by lia;lia|rewrite R24 in Lo;lia]. }
split;[|split].
- apply(YoF z x ev rec Pk(YCh z x Mz Mx));[intros low L;unfold YaJ in*;rewrite G;exact L|exact Kp].
- intros a A;exact(YfHB z x ev rec a Pk Kp A).
- intros j J;apply Keep;intro E;apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by(destruct J as[->|[->| ->]];lia);destruct J as[->|[->| ->]];lia.
Qed.
End QbFy.
Module QbFz.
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
Import QU QQ QZ Qjf Qc9 Qap Qa2 Qpy Qa7 QJ QaM Qaj Qbr.
Import alignment.
Import Qbv Qco QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa9.
Import Qab Qaj QMs QaM QKr Qqq Qhl QaT Qat Qbj QaB QCk QaeB QR6 Qajt Q0Q QZK.
Theorem Yfa3 {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:YH child ->YH root ->mapped s ->Ygs s child rec root bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->Ya s(strlit "addr")addr ->YdF8 s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->ordered_message_handles t bs msg.
Proof.
intros Fr Root M Live Handles Addr Supported Run.
pose proof Live as(_&_&_&_&aa&bb&R&_).
pose proof(YdF9 s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Supported Run)as(_&_&_&_&a0&b0&Rt&_).
set(tab:=load_table(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycr s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybx s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Ygs en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Ype s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yl en msg 152=Word tab)by(change(Yl s msg 152=Word tab);change(load_table(memory s)child 168=load_table(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybx).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
apply(Yddu fin t bs msg(f_equal(@Yx _)FrT)).
exact(Yde0 en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Handles Field M eq_refl eq_refl eq_refl SetCall).
Qed.
End QbFz.
Module QbG0.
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
Import SourceSemantics Parameters.
Import Qaa QN QT QJ QaM Qdc.
Import QU ProtectedGlobal.
Import QQ Qak Qaj QaX Qad QaT QhI QbY Qab Qat QfS Qa9 Qbj Qap Qa2 Qpy Qa7 QMs Qqq QKr QaeB QCO Q1c QGG Qf8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM Qqq QKr QaeB.
Import QGG Qbj Qa7 QCO Q1c QIP Qap QZK QzY Qak9 QbFz.
Lemma Yfa4 {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->Ylj s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s name(ev+n2w 240)%w ->evaluate(YdFd name,s)=(None,t) ->Ylj t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Root(Live&Ix&Handles)Word E.
pose proof(YdFe s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(YdFF s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:Ygs en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(Ype s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
pose proof(YdFA en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr)as W.
assert(K:Yet en bs tx(ev+n2w 240)%w).
{ left;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart;lia. }
pose proof(YddK en z ev rec root bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w rv Fr Root M Pen(YiX s en bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)K Addr W Run)as(Iz&_).
pose proof(Yfa3 en z ev rec root bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w rv Fr Root M Pen Handles Addr W Run)as Hz.
split;[exact Pt|split;[exact(YiX z t bs pl rows n bo arr tx log builder msg fence first Iz(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))|exact(Yddu z t bs msg(f_equal(@Yx _)Frame)Hz)]].
Qed.
End QbG0.
Module QbG1.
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
Import SourceSemantics Parameters.
Import QN QT QJ QaM Qdc.
Import ProtectedGlobal Qav.
Import QaX QaT QhI Qbl QbY Qab Qat QfS Qa9 Qap Qa2 Qpy Qa7 QMs QjM QKr Qbf QCO Q1c.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM QKr Qbf.
Import Qa7 QCO Q1c QIP QWA Ql1 Qbl.
Definition price_site(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost")|_=>false end.
Definition price_callees:=Eval vm_compute in grow_preparation 18(source_callees(Yo5 244)++source_callees(Yo5 250)).
Definition Yfa5 f:=existsb(fun g=>bool_decide(f=g))price_callees.
Example price_spine_checked:forallb(YaD price_site Yfa5)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition price_prefix op:=before_mark price_site(Yo5 op).
Definition Yfa6 op(p:prog 64):=arithmetic_read_only(arithmetic_reader 5)p||match p with|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=YdFd(YhS op)) |_=>false end.
Definition Yfa7 f:=arithmetic_reader 12 f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2").
Example price_prefix_checked op:op=244 \/op=250 ->checked_binding_spine price_site Yfa5(Yo5 op)=true/\ fallthrough_check(Yfa6 op)Yfa7(price_prefix op)=true/\ keeps_operand_on_descent(YhS op)(Yfa6 op)(price_prefix op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
End QbG1.
Module QbG2.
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
Import SourceSemantics Parameters.
Import QN QT QJ Qaf QaM Qdc.
Import QU ProtectedGlobal.
Import QQ Qaj QaX Qac QaT QhI QbY Qab Qat QfS Qa9 Qap Qa2 Qpy Qa7 QMs QKr Qbf QCO Q1c.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM QKr.
Import Qa7 QCO Q1c QIP Qap QzY QbG0 QbG1 Qbf.
Theorem Yfa8 {F} op(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let J:=fun x=>Ylj x ev rec root bs pl rows n bo arr tx log builder msg fence first in J s ->Ya s(YhS op)(ev+n2w 240)%w ->evaluate(price_prefix op,s)=(None,t) ->J t.
Proof.
intros Op M Fr Root Geo J Js Word Run.
assert(Same:forall x y:state 64 F,Yj y=Yj x ->J x ->J y).
{ intros x y E;apply(YnQ x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
destruct(price_prefix_checked op Op)as(_&Checked&Keeps).
refine(YdFE(price_prefix op)s J(YhS op)(ev+n2w 240)%w Same(Yfa6 op)Yfa7 _ _ _ Checked Keeps s t(reached_root _ _)Js Word Run).
- intros q Q x y At Px Key E;apply orb_true_iff in Q as[Read|Warm].
+pose proof(YdJ _(Yb3 5)q Read x y None(YN _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(YnQ x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+assert(Orig:q=YdFd(YhS op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;exact(Yfa4 x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E).
- intros site f args Q Here x body ls rt rv y At Px Key Enter E.
unfold Yfa7 in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+destruct Enter as(vs&_&Look&_);pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(Yb3 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(YnQ x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+apply bool_decide_spec in Charge;eapply Yddn;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+apply bool_decide_spec in Cost;eapply Yddn;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
End QbG2.
Module QbG3.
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
Import SourceSemantics Parameters.
Import QN QT QJ QaM Qdc.
Import QU ProtectedGlobal.
Import QQ QaX Qac QaT QhI QcA QbY Qab Qat QfS Qa9 Qap Qa2 Qpy Qa7 Qbk QMs QjM QKr QCO Q1c.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbk ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM QKr.
Import Qa7 QCO Q1c Qap QzY QbG1 QbG2 QcA QWA QUd.
Theorem Yfa9 {F} op(s x:state 64 F)goal ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ylj s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(YhS op)(ev+n2w 240)%w ->reached(Yo5 op)s goal x ->price_site goal=true ->Ylj x ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site Yfa5 price_spine_checked _(proj1(price_prefix_checked op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfS _ _ _ _ _ Path)as(t&Run&Mem).
pose proof(Yfa8 op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YnQ t x ev rec root bs pl rows n bo arr tx log builder msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QUd.reached_byte_order _ _ _ _ At)|exact Jt].
Qed.
End QbG3.
Module QbG4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qgk QaH QJ Qkd Qa3 FrameIterationWork Qb7 Qao Qay QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qap FrameIterationWork.
Import Parameters.
Import QvL Qct Qbp QTa QnA QeU.
Theorem YfaA {F}(s t:state 64 F)rv lower bs pl rows n bo arr tx log builder msg fence first:let L:=fun u=>YdfB u bs pl rows n bo arr tx log builder msg fence first in let G:=fun u=>Yff u bs pl rows n bo arr tx log builder msg fence first in mapped s ->L s -> (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->~YdD3 a ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> (~Ydf7 a op) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall x,driver_prefix s x ->reached driver s Yce x/\ G x/\(Yam Yap x=true ->L(dec_clock x)).
Proof.
intros L G M Start Finish Other Run Time x Past.
assert(Lf:forall u v:state 64 F,Yj v=Yj u ->L u ->L v).
{ intros u v E(R&ev&rec&Fr&Low&Gap&Stack);split.
- exact(YNW u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya9(Yj v)ev rec);now rewrite E]]]. }
induction Past as[|u v Past IH On Iter].
- split;[apply Yaxn|];split.
+exact(YNW s(Ydf s)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1 Start)).
+intros _;exact(Lf s(dec_clock(Ydf s))eq_refl Start).
- destruct IH as(At&R&Live);destruct(Yfo u On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YDr _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Yaz YA YR(dec_clock u))as(j&W).
destruct(YdfD s lower bs pl rows n bo arr tx log builder msg fence first M Finish Other _ _ j Inside Iter W ltac:(lia) (Live On))as(Gv&Lv).
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
split;[exact Gv|intro Next;exact(Lf v(dec_clock v)eq_refl(Lv Next))].
Qed.
End QbG4.
Module QbG5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qaa Qak.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaM Qg0 QQ QQR QK4 Qon QdU QbD.
Lemma YfaB {F}(s t:state 64 F)key f args ev cost:Ytk f=Some cost ->mapped s ->YH ev ->YF s ev ->Yzo s t key f args ->Yad s ev ->Yad t ev.
Proof.
intros Price M Fr Ev(vs&p&ls&sh&val&z&Args&Look&Run& ->)B.
set(en:=set_locals ls(dec_clock s))in*.
change(Yad z ev).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold Ytk in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(YdcK en z ev _ M Fr Ev Run Logic.I B).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxy en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yl z ev i=Yl s ev i)by(intros;unfold Yl;apply Mem;left;rewrite Yq by lia;lia).
apply(YjP s z ev);[now rewrite Gl|intros j J;apply Header;unfold Yn8 in J;intuition lia|exact B].
Qed.
End QbG5.
Module QbG6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa QdE QaM QQ QQR QK4 Qon QSo Qax Qer QCO QbG5 QbD.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem YfaC {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->Yad s ev ->Ygl s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s -> (bound=true ->Ya s operand_name(ev+n2w 240)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ Yad u ev/\Ygl u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Yp3 s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac Y0L Scan s t:=injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- Y0L Scan s t.
- destruct p;try solve[Y0L Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(Ytk f)as[cost|]eqn:Price;[|Y0L Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yzo s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(Y1I s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by exact(YI _ _ _ _ Call M).
pose proof(YdEU operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfaB s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind Buf)as Bmid.
destruct(IH rest mid last q consumed _ Next Mid Fr Bmid New At NextTo Body)as(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.
End BufferedTracking.
End QbG6.
Module QbG7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa QdE Qft QjM QaM QQ QQR QK4 Qon QSo Qax Qer QCO QbG5 QbD QeU.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem YfaD {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev -> (Yad s ev/\Yff s bs pl rows count bo arr tx log builder msg fence first) ->Ygl s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s -> (bound=true ->Ya s operand_name(ev+n2w 240)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ (Yad u ev/\Yff u bs pl rows count bo arr tx log builder msg fence first) /\Ygl u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Yp3 s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac Y0L Scan s t:=injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- Y0L Scan s t.
- destruct p;try solve[Y0L Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(Ytk f)as[cost|]eqn:Price;[|Y0L Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yzo s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(Y1I s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by exact(YI _ _ _ _ Call M).
pose proof(YdEU operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfaB s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(Y3L s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.
End BufferedTracking.
Theorem YfaE {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YH ev ->(Yad s ev/\Yff s bs pl rows n bo arr tx log builder msg fence first) ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yh(Yax op),s)=(Some(panSem.Return ret),t) ->exists u last,reached(Yh(Yax op))s(YpE op)u/\ evaluate(YpE op,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ (Yad u ev/\Yff u bs pl rows n bo arr tx log builder msg fence first) /\Ygl u ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yp3 s u ev/\globals u=globals s/\Ya u(YhS op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold YpE,YcNI.
destruct(scan_message_operands 8(Yh(Yax op)))as[q price]eqn:Cut;cbn.
destruct(YfaD(YhS op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as(u&last&R&E&Frame&Bu&G&Hi&Gl&Key).
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QbG7.
Module QbG8.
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
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM QmC Qbr.
Import alignment.
Import Qar QJ.
Import SourceSemantics Parameters.
Import Qct QHG QdJ Qb2 ProtectedGlobal Qat Qa9.
Import Qoa Qab QMs QjM Qft QCO QbG6 QbD QeU QbG7.
Theorem YfaF {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YZ s ->child_arena s rec ->Ykn ev rec tail ->YH root -> (root=ev \/w2n ev+280<=w2n root) ->Ya9 s ev rec ->(Yad s ev/\Yff s bs pl rows n bo arr tx log builder msg fence first) ->Ybi s ev msg ->Ydk s bs pl rows n bo arr tx log builder msg fence first root a b ->evaluate(Yh(Yax op),s)=(Some(panSem.Return ret),t) ->exists u last,reached(Yh(Yax op))s(YpE op)u/\ evaluate(YpE op,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ Ya u(YhS op)(ev+n2w 240)%w/\(Yad u ev/\Yff u bs pl rows n bo arr tx log builder msg fence first) /\YZ u/\child_arena u rec/\Ya9 u ev rec/\Ybi u ev msg/\ Ydk u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(YdDb s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(YfaE op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)as(u&last&R&Body&Eq&Bu& (St&New) &High&Gl&Key).
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h&f&top&Ptr&Ord);exists h,f,top;split;[unfold YaH in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdE1 s u ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybi u root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybi;split;congruence. }
exact(YdDb u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QbG8.
Module QbG9.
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
Import Qj6 QeU.
Lemma YfaG {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:reached root start YnP s ->mapped s ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya9 s child rec ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first child a b ->Yiz s(strlit "csnap"::YfL) ->evaluate(YnP,s)=(Some(panSem.Return ret),t) ->exists en last out,reached root start(Yh guestFn_frame_start)en/\mapped en/\ Ya9 en child rec/\(Yff en bs pl rows n bo arr tx log builder msg fence first/\Ydk en bs pl rows n bo arr tx log builder msg fence first child a b) /\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return out),last) /\Yx t=Yx last/\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap(Ev&Cur&Empty&Stack)Ix G Keys Run.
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
exists en,last,out;split;[exact R|split;[exact Me|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]].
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
End QbG9.
Module QbGA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap QZ Qgk QaG QaH QJ Qa3 FrameIterationWork QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qac FrameIterationWork Qaj.
Import Parameters.
Import QeG Qam Qcs QaV Qjc QcG Qby QAP QUz QbK Qbf Qdx Qaq QcK QdI QaRZ QaN.
Definition YfaH(f:funname):=bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Local Example transfer_prefix_checked:Yfm(arithmetic_read_only prologue_reads) (fun f=>prologue_reads f||YfaH f)Ywq=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfaI {F}(en z:state 64 F)ev msg r(P:state 64 F->Prop):mapped en ->YF en ev ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=Word msg -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall x,P x ->Yl x msg 104=Word(n2w 0)) -> (forall site f args,YfaH f=true ->YJ site f args ->YcR Ywq(YFh en msg)P site f args) ->P en ->evaluate(prologue,en)=(r,z) ->Yah r ->P z.
Proof.
intros M Active Dom Link Move Code Actions Init Run Good.
pose proof(Y0w en ev msg Active Dom Link)as Read.
set(st:=YFh en msg).
assert(Plan:Yez Ywq st P Ywq).
{ refine(Y3E Ywq st P _ _ Ywq M Move _ _ transfer_prefix_checked).
- intros q Q x o y Here Px Ex Flow;pose proof(path_mapped _ _ _ _(M:mapped st)Here)as Mx.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(YdJ prologue_reads(@YbNM F)q Q x y o(proj1 Mx)Ex).
- intros site f args K Here;apply orb_true_iff in K as[ReadFn|Write];[|exact(Actions site f args Write Here)].
intros x b ls rt o y Visit Px Enter Ex Flow.
pose proof(path_mapped _ _ _ _(M:mapped st)Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(YbNM f ReadFn vs b ls rt L(set_locals ls(dec_clock x))y o(proj1 Mx)Ex). }
assert(Pst:P st)by(exact(Move en st M eq_refl eq_refl eq_refl Init)).
rewrite evaluate_eqn in Run;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;unfold Ybc,YfP in Read;rewrite Read in Run.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in Run.
change(match evaluate(Seq Ywq Yly,st)with|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals en)(strlit "msg")))u)end=(r,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ywq,st))as[[out|]mid]eqn:Prefix.
- injection Run as<- <-;pose proof(Plan st _ mid(reached_root _ _)Pst Prefix Good)as Pmid.
eapply(Move mid);[exact(YI _ st _ _ Prefix M)|reflexivity|reflexivity|reflexivity|exact Pmid].
- pose proof(Plan st _ mid(reached_root _ _)Pst Prefix Logic.I)as Pmid.
destruct(evaluate(Yly,mid))as[o last]eqn:Tail;injection Run as -> <-.
assert(Named:Ya mid(strlit "msg")msg)by(exact(Ybg(strlit "msg")Ywq eq_refl st mid _ Prefix Logic.I)).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
eapply(Move mid);[exact(YI _ st _ _ Prefix M)|exact(YcbW mid last msg r Named(Code mid Pmid)Tail)|exact D|exact B|exact Pmid].
Qed.
End QbGA.
Module QbGB.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QbBR Qgw QZ Qae.
Open Scope N_scope.
Theorem YfaJ {F}(s t:state 64 F)ev l hp stop(P Q:word 64->Prop):YHI s ev l hp P ->Yn t stop ->w2n hp<=w2n stop<=scratchStart -> (forall a,Q a ->P a) -> (forall off,off=0 \/off=8 \/off=16 ->Yl t l off=Yl s l off) ->YHI t ev l stop Q.
Proof.
intros(data&n&cap&_&_& (Data&Len&Cap) &Shape&Bound&Low&High&End&Sep)Heap Room Sub Header.
exists data,n,cap;split;[exact Heap|split;[lia|split]].
- unfold YeR;rewrite !Header by lia;auto.
- split;[exact Shape|split;[exact Bound|split;[exact Low|split;[exact High|split;[exact End|]]]]];intros a Own;specialize(Sep a(Sub a Own));lia.
Qed.
End QbGB.
Module QbGC.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qap QQ QN QT QU QZ Qsh Qaa Qh6 QdX Qch QbQ QA9 QaQ Qbr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2I Qgw.
Lemma YfaK {F}(s t:state 64 F)ev rec:YH ev ->Y4o s ev(w2n rec+104) -> (forall a,Yfq ev rec a ->memory t a=memory s a) ->Y4o t ev(w2n rec+104).
Proof.
intros Fr(l&data&n&cap&Field&Vec&Pos&Fit&Before&Span&End)Out.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(K:forall base off,(base=ev/\off=88) \/(base=l/\off<=16) ->Yl t base off=Yl s base off).
{ intros base off Case;unfold Yl;apply Out;split.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Case as[(-> & ->)|(-> &Off)];cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Case as[(-> & ->)|(-> &Off)];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists l,data,n,cap;rewrite(K ev 88 ltac:(auto));split;[exact Field|].
split;[unfold YeR;rewrite !K by(right;split;[reflexivity|lia]);exact Vec|].
exact(conj Pos(conj Fit(conj Before(conj Span End)))).
Qed.
Theorem YfaL {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Y4o s ev(w2n rec+104) ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->Y4o t ev(w2n rec+104).
Proof.
intros M Empty Fr Ev Cur Live Err Run;apply(YfaK s t ev rec Fr Live);intros a Safe.
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 M);apply(Ycr s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
destruct Live as(l&data&n&cap&_&_&_&_&Lo&Span&End).
exact(proj2(proj2(YczP s t ev rec err rv a _ M Empty(conj Ev(conj Cur eq_refl))ltac:(lia)Cells Safe Err Run))).
Qed.
Theorem YfaM {F}(s t:state 64 F)ev rec rv:YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Y4o s ev(w2n rec+104) ->evaluate(Y8V,s)=(Some(panSem.Return rv),t) ->Y4o t ev(w2n rec+104).
Proof.
intros Fr Cur Live Run;apply(YfaK s t ev rec Fr Live);intros a Safe.
destruct(YLE s t rec rv Cur Run)as(_& [Equal|(_&Keep)]); [now rewrite Equal|exact(Keep a(proj2 Safe))].
Qed.
End QbGC.
Module QbGD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap Qaa QbQ QZ Qgk QaG QaH QJ QY Qa3 FrameIterationWork QaP Qbr Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaa Qac FrameIterationWork Qaj.
Import Parameters.
Import QY QeG Qam Qcs QaV Qjc QcG QkS Qby Qae QaU Q6P Q9m QbB4 Qj9 QA9 QAP Qh6 QUz QbK Qbf Qdx Qaq QcK QgH QbP QT5 QdI QbGA QMz QfP QdX Qkj Q2I QbGC Qa7.
Definition YfaN(child a:word 64):=YeuJ child a \/a=(child+n2w 112)%w.
Lemma YfaO child rec a:YH child ->w2n rec+104<=w2n child ->YfaN child a ->Yfq child rec a/\w2n child<=w2n a.
Proof.
intros Fr Gap[Field| ->];[exact(YeuK child rec a Fr Gap Field)|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
split;[split|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i In Eq;apply(f_equal w2n)in Eq;cbn[List.In]in In;repeat destruct In as[<-|In];try contradiction;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section RegisteredStart.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbK F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:= (Yera bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YfaP(s:state 64 F)lower:=forall en,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->forall site f args x body ls rt r z,YIC f=true ->YJ site f args ->reached prologue en site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->lower<=clock z ->step x z.
Definition YfaQ(s:state 64 F)lower:=forall en,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->lower<=clock(snd(evaluate(prologue,en))) ->reg en ->forall site f args x body ls rt r z,YfaH f=true ->YJ site f args ->reached Ywq(YFh en msg)site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->lower<=clock z ->reg x -> (reg z/\forall a,watch a ->memory z a=memory x a) /\ forall owner rec,YF en owner ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y4o z owner(w2n rec+104).
Theorem YfaR(track:Prop)(s t:state 64 F)child rec ret lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet \/YfaN child a) ->YF s child ->YH child ->empty_word s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->((YfaP s lower/\ ~track) \/ (watch(msg+n2w 104)%w/\Yl s msg 104=Word(n2w 0) /\Yl s child 112=Word msg/\YfaQ s lower)) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s -> (track ->Y4o s child(w2n rec+104)) ->reg t/\ (forall a,watch a ->memory t a=memory s a) /\ (track ->Y4o t child(w2n rec+104)).
Proof.
intros M Owned Room Before Active Fr Empty Cur Low Gap Sites Run Time Init Seed.
assert(Scratch:forall q(x y:state 64 F)r,mapped x ->Yetp x y ->evaluate(q,x)=(r,y) -> (forall w,YfaN child w ->memory y w=memory x w) ->step x y).
{ intros q x y r Mx Foot Ex High R.
destruct(Yetx q x y r bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun w=>w2n w+8<=w2n packet)Mx Owned Room(fun _ H=>H)Foot Ex R)as(Ry&Words).
split;[exact Ry|intros w W;destruct(Before w W)as[B|B];[exact(Words w B)|exact(High w B)]]. }
set(Live:=fun x:state 64 F=>track ->Y4o x child(w2n rec+104)).
set(G:=fun x:state 64 F=>reg x/\ (forall a,watch a ->memory x a=memory s a) /\ Live x).
assert(Initial:G s)by(split;[exact Init|split;[reflexivity|exact Seed]]).
assert(Same:forall x y,Yj y=Yj x ->G x ->G y).
{ intros x y E(R&W&V);split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|intro T;exact(Yf7j x y child _(f_equal memory E)(V T))]. }
assert(Pass:forall x y,step x y ->(Live x ->Live y) ->G x ->G y).
{ intros x y Step Copy(R&W&V);destruct(Step R)as(End&Move);split;[exact End|split;[intros a A;exact(eq_trans(Move a A)(W a A))|exact(Copy V)]]. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->G x ->G y).
{ intros x y Mx Eq Dom Byte(R&W&V);pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
injection Eq as Mem Gl.
assert(H:table_heap_frame x y h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mx R Owned Room H _ _);now rewrite Gl|split;[intros;now rewrite Mem;apply W|intro T;exact(Yf7j x y child _ Mem(V T))]]. }
destruct(YW9 s t ret(proj1 M)Run)as(en&z&before&last&Entry&C&At&Path&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Men.
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->Yah r ->G z).
{ intros r Ev Good;destruct Sites as[(Sites&Off)|(Watched&Zero&Link&Sites)].
2:{ assert(LinkEn:Yl en child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yl z child 112)Entry)Link)).
assert(Aen:YF en child)by(change(YF(Yj en)child);now rewrite Entry).
assert(Den:memaddrs en(child+n2w 112)%w)by(exact(Ycr en child 112 Men Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Ywq Yly)(YFh en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(Y0w en child msg Aen Den LinkEn)|reflexivity]]. }
assert(Pre:reached prologue en Ywq(YFh en msg))by(eapply reached_child;[exact Both|constructor]).
refine(YfaI en z child msg r G Men Aen Den LinkEn Move _ _(Same s en Entry Initial)Ev Good).
- intros x(_&W&_);unfold Yl;rewrite(W _ Watched);exact Zero.
- intros site f args Q Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(YaP _ _ _ _ At)as PrologueTime;rewrite Run in PrologueTime;cbn[snd]in PrologueTime.
pose proof(proj1 Px:reg x)as Rx.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Pre(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)))as Nested.
pose proof(YaP _ _ _ _ Nested)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx)as((Ry&Keep) &Logs).
split;[exact Ry|split;[intros a A;exact(eq_trans(Keep a A)(proj1(proj2 Px)a A))|]].
intros _;apply(Logs child rec Aen);rewrite(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur. }
assert(Check:Yez prologue en G prologue).
{ refine(Y3E prologue en G _ _ prologue Men Move _ _ reflected_prologue).
- intros q Q x o y Here Px Ex Flow;pose proof(path_mapped _ _ _ _ Men Here)as Mx.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(YdJ prologue_reads(@YbNM F)q Q x y o(proj1 Mx)Ex).
- intros site f args K Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(path_mapped _ _ _ _ Men Visit)as Mx;apply orb_true_iff in K as[Read|Write].
+pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(YbNM f Read vs b ls rt L(set_locals ls(dec_clock x))y o(proj1 Mx)Ex).
+apply(Pass x y);[|intros _ T;contradiction|exact Px]. apply(Sites en At Entry site f args x b ls rt o y Write Here Visit Enter Ex Flow).
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ At(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)))as T.
rewrite Run,Ex in T;cbn[snd]in T;lia. }
apply(Check en r z(reached_root _ _) (Same s en Entry Initial)Ev);destruct r;[exact Good|contradiction]. }
assert(Work:G before/\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before).
{ destruct Path as[(v&Ev&Done&E)|(err&handler&Ev&Err&E&Hcode&Catch)].
- split;[exact(Same z before E(Body _ Ev Logic.I))|].
split;[rewrite(f_equal(@globals _ _)E:globals before=globals z),(proj2(YczM en z _ C Ev)),(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur|].
change(mapped(Yj before));rewrite E;exact(YI _ _ _ _ Ev Men).
- destruct(Yiv handler before err Hcode Err Catch)as(v&ls&u&rv&_&Arg&Hand&Res).
set(h:=set_locals ls(dec_clock handler))in*.
assert(Eh:Yj h=Yj z)by exact E.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite Eh;exact(YI _ _ _ _ Ev Men)).
pose proof(YczM en z _ C Ev)as(A&K).
assert(Ah:YF h child)by(unfold YF;rewrite(f_equal(@globals _ _)Eh:globals h=globals z),A,(f_equal(@globals _ _)Entry:globals en=globals s);exact Active).
assert(Kh:FLOOKUP(globals h)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eh:globals h=globals z),K,(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur).
assert(Em:empty_word h)by(change(empty_word(Yj h));rewrite Eh;refine(Yuv _ en z _ _ _ Ev);change(empty_word(Yj en));now rewrite Entry).
pose proof(Yetw h u child rec v rv Mh Em Ah Kh Fr Low Gap Arg Hand)as Foot.
pose proof(proj2(Ypr h u child rec v rv Ysi handler_catalog_keys Mh Em Ah Kh Fr Gap Arg Hand))as Keep.
split;[apply(Same u before Res);apply(Pass h u);[exact(Scratch _ h u _ Mh Foot Hand(fun w W=>Keep w(proj1(YfaO child rec w Fr Gap W))))|intros V H;exact(YfaL h u child rec v rv Mh Em Fr Ah Kh(V H)Arg Hand)|exact(Same z h Eh(Body _ Ev eq_refl))]|].
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YNU h u child rec rv(proj1 Mh)Ah Kh Hand)))|].
change(mapped(Yj before));rewrite Res;exact(YI _ _ _ _ Hand Mh). }
destruct Work as(Gb&Kb&Mb);apply(Same last t End);apply(Pass before last);[|intros V H;exact(YfaM before last child rec ret Fr Kb(V H)Tail)|exact Gb].
destruct(YLE before last rec ret Kb Tail)as(Gl&Stores).
apply(Scratch Y8V before last(Some(panSem.Return ret))Mb);[|exact Tail|].
- split;[intros;now rewrite Gl|].
intros a LowA;destruct Stores as[E|(_&Writes)];[now rewrite E|apply Writes;intro Eq;subst a].
destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top.
rewrite Yq in LowA by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros w W;destruct Stores as[E|(_&Keep)];[now rewrite E|exact(Keep w(proj2(proj1(YfaO child rec w Fr Gap W))))].
Qed.
End RegisteredStart.
End QbGD.
Module QbGE.
Import Qkj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QmR QT QcS Qav QiZ Qlc QnH QQ Qeh Qf7 QJ QN Qqa QG Qmo.
Open Scope N_scope.
Import Q1X Qcc Qai Qar Qct QaG QbP QbQ Qap Qab Qj9 Qag Qk0 Qb4 QaH QZ.
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Example driver_arenas_checked:forallb(YaD driver_mark Ynx)(functions guestAst)=true/\ forallb(YaD driver_mark Ykd)(functions guestAst)=true/\ excludes_site driver_mark Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example startup_checked:excludes_site YFp neutral startup=true/\check_live false startup=true/\YrL startup/\ keeps_key(strlit "ev")Yb6g startup=true/\keeps_key(strlit "cur_cont")Yb6g startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Lemma YfaS {F}(en mid:state 64 F)child rv:mapped en ->YF en child ->evaluate(startup,en)=(Some(panSem.Return rv),mid) ->YF mid child.
Proof.
intros M A Run;destruct startup_checked as(_&_&_&Key&_).
exact(eq_trans(Yao _ _(proj1 closed_active_frame)(startup,en)(proj1 M)Key _ _ Run)A).
Qed.
Lemma YfaT {F}(en mid:state 64 F)rec rv:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(startup,en)=(Some(panSem.Return rv),mid) ->FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros M Cur Run;destruct startup_checked as(_&_&_&_&Key).
exact(eq_trans(Yao _ _(proj2 closed_active_frame)(startup,en)(proj1 M)Key _ _ Run)Cur).
Qed.
Theorem YfaU {F}(start en mid head:state 64 F)lower child rec rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->lower<=clock head ->Yj head=Yj mid ->mapped en ->Ya9 en child rec ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->evaluate(startup,en)=(Some(panSem.Return rv),mid) -> (forall a,YeuJ child a ->memory mid a=memory en a) ->Ycs head.
Proof.
intros M Base U P Head Cut Frame Me(Active&Cur&Empty&base&sp&cap&fp&top&B&S&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&Hi)Fr Low Gap Run Cells.
destruct driver_arenas_checked as(A&I&Init).
destruct(Yld driver_mark start head driver lower A I eq_refl eq_refl Init ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)M Base U P eq_refl Head Cut)as(h&fp1&top1& (_&Fp1&_) &Arenas).
destruct startup_checked as(No&Marks&Safe&Ke&Kc).
assert(Start:YeK(w2n child)(globals en))by(exists fp,top;auto).
destruct(Y2Q startup en mid(w2n child)_(proj1 Me)No Marks Safe Start Run Logic.I)as(fp2&top2&Fp2&Top2&Ordered).
pose proof(f_equal(@globals 64 F)Frame:globals head=globals mid)as G.
rewrite G in Fp1;rewrite Fp2 in Fp1;injection Fp1 as<-.
assert(Em:empty_word mid)by(exact(Yuv _ en mid _ _ Empty Run)).
assert(W:forall i,List.In i[8;16;232] ->Yl mid child i=Yl en child i).
{ intros i In;apply Cells;exists i;auto. }
exists child,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(Ya9(Yj head)child rec);rewrite Frame;change(Ya9 mid child rec).
split;[unfold YF;rewrite(Yao _ _(proj1 closed_active_frame)(startup,en)(proj1 Me)Ke _ _ Run);exact Active|].
split;[rewrite(Yao _ _(proj2 closed_active_frame)(startup,en)(proj1 Me)Kc _ _ Run);exact Cur|split;[exact Em|]].
exists base,sp,cap,fp2,top2;rewrite !W by(cbn;auto);unfold YbD in Arenas;intuition lia.
Qed.
End QbGE.
Module QbGF.
Import Qkj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QmR QT QcS Qav QiZ Qlc QnH QQ Qeh QJ QN Qqa QG.
Open Scope N_scope.
Import Qct QaG QbP Qap Qab Qk0 QaH QY QZ Qk1 QSx QbGE QmD QQi QiX Qco Qbv.
Local Opaque evaluate Yi guestAst.
Local Example child_start_cap:excludes_site YFp neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\YrL(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YfaV input ctxt s0 k head last child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)head ->mapped head ->Ya9 head child rec ->YH child ->w2n rec+104<=w2n child ->YiP head(load_table(memory head)child 112) ->evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->Ya9 last child rec.
Proof.
intros D Root M(Ev&Cur&Em&Placed)Fr Gap Quiet Run.
split;[exact(YfaS head last child ret M Ev Run)|split].
- exact(YfaT head last rec ret M Cur Run).
- split;[exact(Yuv _ head last _ _ Em Run)|].
apply(YfA2 head last child Placed).
+intros a Field.
destruct(YeuK child rec a Fr Gap Field)as(Away&High).
refine(proj2(Y4x head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
set(msg:=Qbv.load_table(memory head)child 112)in*.
assert(Ptr:Yl en child 112=panSem.Word msg).
{ change(Yl(Yj en)child 112=panSem.Word msg);rewrite Frame;exact(Qco.Ybx head child 112). }
assert(Q:YiP en msg)by(change(YiP(Yj en)msg);now rewrite Frame).
refine(YfXb input ctxt s0 k en child msg a r t D(reached_trans _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
*exact(N.le_trans _ _ _(proj1 Fr)High).
*destruct Field as(i&Off&Eq);right;exists i;split;[right|exact Eq].
destruct Off as[<-|[<-|[<-|[]]]];auto.
+destruct Placed as(base&height&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&Hi).
destruct child_start_cap as(Ex&Live&CapSafe).
assert(Init:YeK(w2n child)(globals head))by(exists fp,top;auto).
destruct(Y2Q _ head last _ _(proj1 M)Ex Live CapSafe Init Run Logic.I)as(f&sp&Fptr&Sp&Range).
pose proof Fptr as Fpost.
change(FLOOKUP(globals last)Y1x=Some(ValWord f))in Fptr.
rewrite(Yb6h(Yh guestFn_frame_start)head last _(proj1 M)eq_refl Run)in Fptr.
unfold Y1x in Fptr;rewrite Fp in Fptr;injection Fptr as<-.
exists fp,sp;intuition lia.
Qed.
End QbGF.
Module QbGG.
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
Import QdE QUA Qq8 QiX QbEO QbG9 QTa QeU.
Theorem YfaW input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->Yff s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydk s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists head last out child cr,reached Ybn s(Yh guestFn_frame_start)head/\ YH child/\w2n child+280<=w2n ev/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Yff head bs pl rows n bo arr tx log builder rootmsg fence first/\Ygl head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\ evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yx t=Yx last/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(Ymc s ->YiP head(load_table(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run.
destruct(YfRh input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(en&opened&child&_&_&Open&Active&Fr&SeparatedRanges&_&_& (cr&Low&Gap&Stack) & (Io&Rows) &ready&endcall&rv&After&AF&Scalars&Resumed&Last&HighReady&cm&Ptr&Csep&Room&Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YgQ opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF(conj Stack Rows))as(St&Gr).
destruct(YfaG Ybn s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site After))Fr Low Gap St(YNW opened ready bs pl rows n bo arr tx log builder rootmsg fence first AF Io)Gr Scalars Resumed)as(head&last&out&R&Map&S& (Ihead&Gout) &Body&End&HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj SeparatedRanges(conj Low(conj Gap(conj Ihead(conj(conj S Gout)(conj Body(conj(eq_trans Last End)_))))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:load_table(memory head)child 112=cm).
{ unfold load_table;rewrite HighHead.
- unfold Yl in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(YdDf ready head cm(w2n child)Room ltac:(lia));[rewrite(YbH _ _ _ _ R),(YbH _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End QbGG.
Module QbGH.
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
Import QT QN QG QJ Qap.
Open Scope N_scope.
Import QQ Qah Qaf Qaw Qaq QbH Qce Qcw Qfd Qe3 Qav QhB Qci Qae Qdf Qy0 Qag Qlb QeU QUO Qan.
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Example start_heap_checks:check_marks[]startup=true/\Yg8 startup=true/\ excludes_site Ynb Yno startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YfaX input ctxt s0 k head last out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)startup head ->Yff head bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->evaluate(startup,head)=(Some(panSem.Return out),last) -> (forall hp,Yn head hp ->w2n hp<=scratchStart ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory head a) ->Yff last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D Site Ix Floor Run Words.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(YCH head bs pl rows n bo arr tx log builder msg fence first Ix)as(hp&old&fresh&warm& (H&Al&Lim&BT&TF&FM&Top&End&_) &_).
destruct start_heap_checks as(Marks&Pure&No).
destruct(Yie startup head last(w2n hp)out C Marks Pure No(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(stop&Ptr&Span).
assert(Range:YgZ head).
{ exists hp;split;[exact H|split;[|exact(conj Lim Al)]].
change(w2n YG)with 2701132496 in Floor;unfold sourceBase;lia. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base) (startup,head)Site Pure _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite Ptr in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YfZc head last bs pl rows n bo arr tx log builder msg fence first hp stop Ix H Ptr Align Span _ _ Dom Byte(Words hp H Lim)).
- exact(Yao _ _(proj1 Qdf.block_pointer_after_init)(startup,head)C eq_refl _ _ Run).
- exact(Yao _ _(proj1 Qy0.message_transaction_pointer)(startup,head)C eq_refl _ _ Run).
Qed.
End QbGH.
Module QbGI.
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
Import QQ Qap Qa2 Qpy Qa7 QJ Qlk QaM Qaj QmC Qbr Qbb.
Import alignment.
Import Qac QY Qar Qbv Qah QG QJ.
Import SourceSemantics Parameters.
Import Qct Qbk QdJ ProtectedGlobal Qat Qa9.
Import QdE Qq8 QiX QTa QeU QbGF QbGG QyM.
  Theorem YfaY input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->Yff s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydk s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ymc s ->exists head last out child cr,reached Ybn s(Yh guestFn_frame_start)head/\ YH child/\w2n child+280<=w2n ev/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Yff head bs pl rows n bo arr tx log builder rootmsg fence first/\ Ygl head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\ YiP head(load_table(memory head)child 112) /\ evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\ Yx t=Yx last/\ Ya9 t child cr/\ (Yff last bs pl rows n bo arr tx log builder rootmsg fence first ->YdfB t bs pl rows n bo arr tx log builder rootmsg fence first).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run Q.
destruct(YfaW input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(head&last&out&child&cr&R&Fr&Sep&Low&Gap&Ih&Live&Body&End&_&Quiet).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
pose proof(YfaV input ctxt s0 k head last child cr out D At(path_mapped _ _ _ _ M At) (proj1 Live)Fr Gap(Quiet Q)Body)as Placed.
pose proof(YiU last t child cr End Placed)as St.
exists head,last,out,child,cr.
split;[exact R|split;[exact Fr|split;[exact Sep|split;[exact Low|split;[exact Gap|]]]]].
split;[exact Ih|split;[exact Live|split;[exact(Quiet Q)|split;[exact Body|split;[exact End|split;[exact St|]]]]]].
intro Il;split;[|exists child,cr;auto].
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
pose proof(evaluate_invariants _ _ _ _ Body)as(Dl&_&Bl&_).
apply(lookup_handles_data last t bs pl rows n bo arr tx log builder rootmsg fence first Il End).
- rewrite Dl,Dt,(YbH _ _ _ _ R);reflexivity.
- rewrite Bl,Bt,(reached_byte_order _ _ _ _ R);reflexivity.
Qed.
End QbGI.
Module QbGJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT Qav Qeh QdI Qaj Qaf Qaq Qaci QJ QN.
Local Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qeh.callees Yly).
Local Definition YfaZ f:=existsb(fun k=>bool_decide(f=k))dispatch_callees.
Local Example dispatch_before_run_checked:forallb(YaD run_site YfaZ)(functions guestAst)=true/\ reached_prefix_check run_site YfaZ(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)Yly=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yfaa {F}(en caller:state 64 F)site args:code en=Yi ->reached Yly en site caller ->YJ site(strlit "run_precompile")args ->Yx caller=Yx en.
Proof.
intros Code Visit Called.
assert(Mark:run_site site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct dispatch_before_run_checked as(Closed&Prefix).
refine(reached_prefix_sound run_site YfaZ(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)Yly en(fun s=>Yx s=Yx en) (fun s t Same Prior=>eq_trans Same Prior)_ _ Closed Yly Prefix en site caller Code(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
rewrite(YdJ _(@Yb3 F 3)p Pure u t outcome(YN _ _ Code _ _ At)Run);exact Prior.
- intros p f args0 Pure Called0 u body ls rt outcome t At Prior(vs&Args&Lookup&Tick)Run Flow.
pose proof(YN _ _ Code _ _ At)as Cu;rewrite Cu in Lookup.
change(Yx t=Yx en).
rewrite(Yb3 3 f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
exact Prior.
Qed.
End QbGJ.
Module QbGK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qak Qdx QbK Qaj QdI QZZ QG QJ Qaf QN QT Qaq QY QaV Qbo Qf5 QVF Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qam QiX QZ Q8R QbGJ Qab Qk1 QaG QQ QbQ QdX.
  Definition Yfab {F} (head:state 64 F) (a:word 64) :=forall site s args ls rt r t,reached(Yh guestFn_frame_start)head site s ->YJ site(strlit "run_precompile")args ->QJ.entry_call s(strlit "run_precompile")args Yia ls rt ->Yx s=Yx head ->evaluate(Yia,set_locals ls(dec_clock s))=(r,t) ->Yah r ->memory t a=memory s a.
Lemma Yfac {F}(head mid last:state 64 F)a r:code mid=Yi ->reached(Yh guestFn_frame_start)head Yly mid ->Yx mid=Yx head ->Yfab head a ->evaluate(Yly,mid)=(r,last) ->YaX r ->memory last a=memory mid a.
Proof.
intros C Site Data Word Run Flow.
set(P:=fun s:state 64 F=>memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;now rewrite(f_equal fst E:memory t=memory s). }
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
pose proof(Yfaa mid s p args C At Here)as Before.
unfold P in*. rewrite(Word p s args ls rt rr t(reached_trans _ _ _ _ _ _ Site At)Here Enter(eq_trans Before Data)Body Good);exact H. }
exact(Keep mid r last(reached_root _ _)eq_refl Run Flow).
Qed.
Theorem Yfad {F}(head last:state 64 F)child rec ret a:mapped head ->empty_word head ->YF head child ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->Yfq child rec a ->YiP head(Qbv.load_table(memory head)child 112) ->Yfab head a ->evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->memory last a=memory head a.
Proof.
intros M Em Ev Cur Fr Gap Away Quiet Word Run.
refine(proj2(Y4x head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
assert(Active:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
set(msg:=Qbv.load_table(memory head)child 112)in*.
assert(Ptr:Yl en child 112=panSem.Word msg).
{ change(Yl(Yj en)child 112=panSem.Word msg);rewrite Frame;exact(Qco.Ybx head child 112). }
assert(Q:YiP en msg)by(change(YiP(Yj en)msg);now rewrite Frame).
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd8k en t child msg r C Active Ptr Q Good Body)as[(_&Same)|(mid&final&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(YazM en t child msg r Active Ptr Body Good)as(Domain&_).
pose proof(Y0w en child msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Ywq Yly)(YFh en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached(Yh guestFn_frame_start)head Yly mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory final).
rewrite(Yfac head mid final a r(YN _ _(proj1 M)_ _ Actual)Actual(eq_trans Same(f_equal(@Yx _)Frame))Word Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End QbGK.
Module QbGL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qav Qeh Qaq Qaci QJ QN.
Import Qf5 Qta Qbs QbN.
Local Definition names:=Eval vm_compute in call_closure 5000[](Qeh.callees Yia).
Local Definition allow f:=existsb(fun k=>bool_decide(f=k))names.
Local Definition off:=excludes_site YO3 allow.
  Local Definition guarded(p:prog 64):bool:=match p with If _(Seq _(panLang.Return(panLang.Const _)))panLang.Skip=>true|_=>false end.
Local Fixpoint spine(p:prog 64):bool:=if off p then true else match p with|Seq a b=>spine a&&spine b&& (off b||guarded a) |If _ a b=>spine a&&spine b|Call(Some(_,None))f _=>allow f|_=>false end.
Local Example checked:forallb(YaD YO3 allow)(functions guestAst)=true/\ spine Yia=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma unchanged {F} p(s t:state 64 F):guarded p=true ->evaluate(p,s)=(None,t) ->t=s.
Proof.
intros G E;unfold guarded in G.
repeat match type of G with context[match ?x with _=>_ end]=>destruct x;try discriminate G end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval _ _)as[[[guardWord]| | ]|]in E;try discriminate E.
destruct(negb _)in E.
- rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(_,_))as[[outcome|]after]in E;try discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;congruence.
Qed.
Local Lemma origin {F} p:spine p=true ->forall(s:state 64 F)q t,code s=Yi ->reached p s q t ->YO3 q=true ->t=s.
Proof.
pose proof(proj1 checked)as Closed.
induction p;intros Check st site fin C At Mark;cbn[spine]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaR _ _ Closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya3 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try reflexivity;pose proof(YfE _ _ _ _ C Edge)as Cu;repeat rewrite andb_true_iff in Check.
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+rewrite(IHp2 R _ _ _ Cu Tail Mark).
apply orb_true_iff in Prefix as[Bad|Good].
*pose proof(YaR _ _ Closed _ _ _ _ Cu Bad Tail);congruence.
*eapply unchanged;eassumption.
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ Closed _ _ _ _ _ _ C E Check)as No end.
pose proof(YaR _ _ Closed _ _ _ _ Cu No Tail);congruence.
Qed.
Theorem Yfae {F}(en s:state 64 F)site f args:code en=Yi ->reached Yia en site s ->YJ site f args ->Yqy f=true ->s=en.
Proof.
intros Code Visit Called Name.
refine(origin _(proj2 checked)en site s Code Visit _).
destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[->_];exact Name.
Qed.
End QbGL.
Module QbGM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 QsK Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QFE Qk2.
Import QFt LinRel Qjy SiteTracker QbEy.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
      Definition sg:exp 64:=Cmp asm.NotLower(kv "len")(Op asm.Add[kv "i";panLang.Const(n2w 64)]).
Definition SP {F}(nw:word 64)(u:state 64 F):= (forall v,FLOOKUP(locals u)(strlit "i")=Some v ->exists w,v=ValWord w/\w2n w<=w2n nw) /\ (forall v,FLOOKUP(locals u)(strlit "rem")=Some v ->exists w,v=ValWord w/\w2n w<64) /\ (forall v,FLOOKUP(locals u)(strlit "total")=Some v ->v=ValWord(n2w 64) \/v=ValWord(n2w 128)) /\ FLOOKUP(locals u)(strlit "len")=Some(ValWord nw).
Lemma SP_locals {F} nw(s u:state 64 F):locals u=locals s ->SP nw s ->SP nw u.
Proof. intros L;unfold SP;rewrite L;exact(fun x=>x). Qed.
Definition SI {F} nw(q:prog 64)(u:state 64 F):=SP nw u/\(is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+64).
Example s_decl:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_sha256,One)).
Proof. vm_compute;reflexivity. Qed.
  End QbGM.
Module QbGN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN QG QJ Qap.
Open Scope N_scope.
Import Qab QQ.
Import QaQ QzX QaV.
Import QaST Qayw QC4 QDf Qan QbGM QbEy Qf2 QU SiteTracker QKJ Qk2 QFE.
Local Opaque evaluate Yi.
Local Example quiet_sha:YeU(strlit "sha256")=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yfaf {F}(s:state 64 F)src len dst body ls rt out a:mapped s ->YMC s YSj YUX ->QJ.entry_call s(strlit "sha256")[src;len;dst]body ls rt ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->w2n YG<=w2n a ->w2n a+8<=w2n out ->YpO a s body ls.
Proof.
intros M G Call D Fit Above Below r t Run Flow.
pose proof(YsZ _ _ _ _ _ _(proj1 M)Call quiet_sha)as Free.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yah]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(YjH(body,set_locals ls(dec_clock s))(proj1 M)Free _ _ Run payload eq_refl). }
pose proof Call as(vs&Args&_).
destruct(QbEy.entry3 s _ _ _ _ _ _ _ _ _ _(proj1 M)s_decl Args Call)as(p&n&o& -> & -> & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval s src)in Args;[|discriminate Args];destruct(eval s len)in Args;[|discriminate Args].
injection Args as _ _ Eq;subst o.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
assert(L:Ya en(strlit "len")n)by reflexivity.
pose proof(YeS5 en t n ret L Run)as Bound.
assert(N:Ya en(strlit "len")(n2w(w2n n)))by(rewrite n2w_w2n;exact L).
destruct(YceA en t YSj YUX out(w2n n)ret M G eq_refl N Bound ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Fit Run)as(_&Frame).
apply Frame;destruct sha_buffers_before_sponge as(A&B).
unfold Yce0,outside_bytes;repeat split;[right;lia|right;lia|left;exact Below].
Qed.
End QbGN.
Module QbGO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN QG QJ Qap.
Open Scope N_scope.
Import Qab.
Import QaQ Qaq Qaf Qae Qca.
Import QU Qad SiteTracker QKJ Qk2 QFE.
Local Opaque evaluate Yi.
Import QjJ Qkm QeS.
Local Definition pre_sha:=Yh guestFn_pre_sha256.
Definition Yfag {F}(en:state 64 F)low:Prop:=forall z y sh xs tail,reached pre_sha en(DecCall y sh(strlit "alloc")xs tail)z ->exists hp,Yn z hp/\ low<=w2n hp<=scratchStart.
Lemma Yfah {F}(s t:state 64 F)body ls rt v hp:code s=Yi ->Yn s hp ->w2n hp<=scratchStart ->QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 32)]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->v=ValWord hp/\w2n hp+32<=dimword 64.
Proof.
intros C Ptr High(vs& [= <-] &L&_)E.
assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
destruct(Yd8 entry t(n2w 32)v C eq_refl E)as(p&P&Size&Fit&V&_).
change(Yn s p)in P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
split;[exact V|assert(Room:scratchStart+32<=dimword 64)by(vm_compute;discriminate);lia].
Qed.
Theorem Yfai {F}(en s:state 64 F)low site args:code en=Yi ->Yfag en low ->lreach pre_sha en site s ->YJ site(strlit "sha256")args ->exists out,Ya s(strlit "out")out/\low<=w2n out/\w2n out+32<=dimword 64.
Proof.
intros C Floor R Here.
destruct(Ymr _ _ _ _ _ _ _ R)as[(-> &_)|(v&E&Sh&A)];[contradiction|].
destruct(Ymr _ _ _ _ _ _ _ A)as[(-> &_)|(v1&E1&Sh1&B)];[contradiction|].
destruct(Yfy _ _ _ _ _ _ _ _ B)as[(-> &_)|(bd&ls&rt&val&u&Enter&Run&Sv&Sr&SeqAt)];[destruct Here as[Bad _];discriminate Bad|].
destruct(YdW _ _ _ _ _ SeqAt)as[(-> &_)|[Left|(m&Pay&Alloc)]];[contradiction| |].
{ pose proof(lreach_sub _ _ _ _ Left)as[<-|[]];destruct Here as[Bad _];discriminate Bad. }
assert(Seen:reached pre_sha en(DecCall(strlit "out")One(strlit "alloc")[panLang.Const(n2w 32)] (match Yh guestFn_pre_sha256 with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ rest))))=>rest|_=>panLang.Skip end))m).
{ apply Y8;eapply lrs;[|apply l_seqr;exact Pay].
eapply lrs;[|eapply l_cont;[exact Enter|exact Run|exact Sv|exact Sr]].
eapply lrs;[|eapply l_dec;[exact E1|exact Sh1]].
eapply lrs;[apply lr0|eapply l_dec;[exact E|exact Sh]]. }
destruct(Floor _ _ _ _ _ Seen)as(hp&Ptr&Low&High).
destruct(Yfy _ _ _ _ _ _ _ _ Alloc)as[(-> &_)|(ab&al&ar&ret&fin&Ent&Eval&_&_&Tail)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(Yfah m fin ab al ar ret hp(YN _ _ C _ _ Seen)Ptr High Ent Eval)as(-> &Fit).
exists hp;split;[|auto].
unfold Ya;lazymatch type of Tail with lreach ?root _ _ _=>rewrite(YjI(strlit "out")root _ _ _ ltac:(vm_compute;reflexivity)Tail)end;reflexivity.
Qed.
End QbGO.
Module QbGP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN QG QJ Qap.
Open Scope N_scope.
Import QaG Qab Qac QQ.
Import QaQ Qta QzX Qaq Qca.
Import QC4 QDf Qan QbI SiteTracker QKJ Qk2 QFE QG0 Qaa.
Local Opaque evaluate Yi.
Import QjJ Qkm QsR Qbf QbGN QbGO.
Local Definition pre_sha:=Yh guestFn_pre_sha256.
Local Lemma direct {F} root(start:state 64 F)b en p s:act(fun _=>true)root start b en p s ->lreach root start p s.
Proof. induction 1;[assumption|discriminate]. Qed.
Theorem Yfaj {F}(caller:state 64 F)args ls rt ev a low:mapped caller ->YMC caller YSj YUX ->QJ.entry_call caller(strlit "pre_sha256")args pre_sha ls rt ->YF caller ev ->YH ev ->w2n a<w2n ev ->w2n YG<=w2n a ->w2n a+8<=low ->Yfag(set_locals ls(dec_clock caller))low ->YpO a caller pre_sha ls.
Proof.
intros M G Enter Active Fr Below Above Bound Floor r t Run Flow.
pose proof(proj1 M)as C.
assert(Name:Yqy(strlit "pre_sha256")=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller))in*.
refine(YeR3(fun _=>true)pre_sha en a C(checked_callee _ _ _ _ _ _ C Enter) (YeR7 _ _ _ _ _ _ C Name Enter)_ _ r t Run _).
- intros b be p s At.
pose proof(lreach_sub _ _ _ _(direct _ _ _ _ _ _ At))as I.
cbn[pre_sha Yh guestFn_pre_sha256 body subs app]in I.
repeat(destruct I as[<-|I];[try exact Logic.I|]);[..|destruct I].
all:intros dst v Addr Value;refine(YeR9 caller s _ _ _ _ _ _ _ _ dst v ev a C Name Enter Active(Yk1 _ _ _ _ _ _ _ At)Fr(or_introl Below)_ Addr Value);reflexivity.
- intros b be p s f actual bd als art At Called _ Invoke.
pose proof(direct _ _ _ _ _ _ At)as R.
pose proof(Ydb pre_sha en _ _ C R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I.
cbn[pre_sha Yh guestFn_pre_sha256 body subs app]in I.
repeat(destruct I as[<-|I];[cbn[YJ]in Called;try contradiction|]);[..|destruct I].
all:pose proof Called as Site;destruct Called as[<- <-].
+intros res last Eval _;destruct Invoke as(vs&_&L&_);rewrite Cs in L.
exact(f_equal(fun x=>fst x a)(Yb3 3(strlit "words_of")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals als(dec_clock s))last res Cs Eval)).
+pose proof(YEF _ _ _ _ _ _ ev C Name Enter Active _ _(Yk1 _ _ _ _ _ _ _ At))as Current.
intros res last Eval Kind.
refine(YeRK s last _ bd als art res ev Cs Current Invoke Eval Kind a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(destruct Fr as(_&Roof&_);unfold scratchEnd in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+intros res last Eval _;exact(YeRJ s last(strlit "alloc")_ _ _ _ _ Cs ltac:(vm_compute;reflexivity)Invoke Eval a).
+destruct(Yfai en s low _ _ C Floor R(conj eq_refl eq_refl))as(out&L&Low&Fit).
refine(Yfaf s _ _ _ bd als art out a(path_mapped pre_sha en _ _ M(Y8 _ _ _ _ R))_ Invoke L Fit Above ltac:(lia)).
destruct G as(Gs&Gp);split.
*rewrite(YdOF(strlit "sha_st")12 pre_sha en _ _ C ltac:(vm_compute;reflexivity)R);exact Gs.
*rewrite(YdOF(strlit "sha_pad")12 pre_sha en _ _ C ltac:(vm_compute;reflexivity)R);exact Gp.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbGP.
Module QbGQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaa.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qfe QaY QaQ Qqf Qbe Qq3 CoreSites3 Qa1 QaB Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QaHw Qda QU QaY QaB Qa1 QaZ QaA Qd0 QbC Qep Qbe Qre Qjy QJI Qaa Qfe Qayv.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMH.
  Theorem Yfak {F}(s t:state 64 F)o i:code s=Yi ->Ya s(strlit "out")o ->Ya s(strlit "i")(n2w i) ->i<=5 ->w2n o+20<=dimword 64 ->evaluate(YeRo,s)=(None,t) ->forall a:word 64,(w2n a+8<=w2n o \/w2n o+20<=w2n a) ->memory t a=memory s a.
Proof.
remember(5-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i ->C O I Le Fit E.
assert(G:eval s(Cmp asm.Less(loc "i")(Const(n2w 5)))=Some(ValWord(if i<?5 then n2w 1 else n2w 0))).
{ cbn[eval loc];unfold Ya in I;rewrite I;cbn[asm.word_cmp ValWord];rewrite YeRy by lia;destruct(i<?5);reflexivity. }
unfold YeRo in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(N.ltb_spec i 5)as[More|Done].
2:{ injection E as<-;intros a _;reflexivity. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YeRn,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfU YeRn eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya5 _ _ _ _ Row)as(v&Call&Inc).
assert(D:eval s(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w)).
{ unfold Ya in O,I;cbn[eval loc extra.OPT_MMAP];rewrite O,I;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(W4:w2n(o+(n2w i*n2w 4))%w=w2n o+4*i).
{ assert(Mi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd;rewrite Y00;rewrite ?Mi;change(w2n(n2w 4:word 64))with 4;try lia. }
destruct(Yc4V _ _ _ _ _ little_word_decl ltac:(discriminate)Yc4W F(dec_clock s)v _ _ _ C(D:eval(dec_clock s)(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w))ltac:(rewrite W4;lia)Call)as(L&Wv).
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(Yc5 _ _ _ _ Inc)as(y&Add& ->);rewrite(Ybj _ _ _ _ Iv),word_add_n2w in Add;injection Add as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))v)in*.
assert(On:Ya next(strlit "out")o)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _)as[Q|_];[discriminate Q|exact O]).
pose proof(IH(5-(i+1))ltac:(lia)next(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)On eq_refl ltac:(lia)Fit E)as Wt.
intros a Ba;change(memory t a=memory s a);rewrite(Wt a Ba);change(memory v a=memory(dec_clock s)a);apply Wv;rewrite W4;lia.
Qed.
Definition Yfal(a h x pad o:word 64):=w2n h+40<=w2n a/\w2n x+128<=w2n a/\w2n pad+128<=w2n a/\(w2n a+8<=w2n o \/w2n o+20<=w2n a).
Lemma Yfam {F}(s t:state 64 F)h x pad o total ret:code s=Yi ->YGg s h x pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")o -> (total=64 \/total=128) ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(YeRq,s)=(Some(panSem.Return ret),t) ->forall a,Yfal a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Tot O Size PadFit OutFit Run a(Ah&Ax&Ap&Ao).
pose proof RG as(Gh&Gx&Gp).
destruct(YaG(discard "st_le64" _)_ s t ret eq_refl Run)as(u&St&R).
assert(D:eval s(Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)])=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold Ya in Tot;cbn[eval extra.OPT_MMAP loc rg];rewrite Gp,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yq;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(Yc4V _ _ _ _ _ st64_decl ltac:(discriminate)Yc4Y F s u _ _ _ C D ltac:(rewrite P;lia)St)as(Lu&Wu).
assert(RGu:YGg u h x pad)by exact(keep3(discard "st_le64"[Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)];panLang.Shift ast.Lsl(loc "n")(Const(n2w 3))])s u None h x pad C ltac:(vm_compute;reflexivity)St RG).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ St);exact C).
destruct(YaG(YeRp(rg "rmd_pad"))_ u t ret eq_refl R)as(v&First&More).
destruct(YeRv u v _ h x Cu(proj1 RGu)(proj1(proj2 RGu))First)as(Lv&Wv).
assert(RGv:YGg v h x pad)by exact(keep3(YeRp(rg "rmd_pad"))u v None h x pad Cu ltac:(vm_compute;reflexivity)First RGu).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
destruct(YaG(If(Cmp asm.Equal(loc "total")(Const(n2w 128)))(YeRp(Op asm.Add[rg "rmd_pad";Const(n2w 64)]))panLang.Skip)_ v t ret eq_refl More)as(z&Second&Tail).
assert(SF:locals z=locals v/\code z=Yi/\memory z a=memory v a).
{ destruct(YrC _ _ _ _ Second)as[(w&_&_&Call)| ->];[|split;[reflexivity|split;[exact Cv|reflexivity]]].
destruct(YeRv v z _ h x Cv(proj1 RGv)(proj1(proj2 RGv))Call)as(Lz&Wz).
split;[exact Lz|split;[rewrite(evaluate_code_invariant _ _ _ _ Call);exact Cv|exact(Wz a Ah Ax)]]. }
destruct SF as(Lz&Cz&Wz).
destruct(YaG(Assign Local(strlit "i")(Const(n2w 0)))_ z t ret eq_refl Tail)as(y&As&Tail2).
destruct(Yc5 _ _ _ _ As)as(val&Ev& ->);cbn[eval]in Ev;injection Ev as<-.
destruct(QaA.YdO YeRo _ _ t ret(fun x0 y0 v0 X=>YfU YeRo eq_refl x0 y0 _ X)Tail2)as(w&Out&Ret).
assert(Oy:Ya(set_var(strlit "i")(ValWord(n2w 0))z)(strlit "out")o).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Lz,Lv,Lu;exact O. }
pose proof(Yfak(set_var(strlit "i")(ValWord(n2w 0))z)w o 0 Cz Oy eq_refl ltac:(lia)OutFit Out a Ao)as Ww.
rewrite(Yqg _ _ _ Ret);change(memory w a=memory s a);rewrite Ww;change(memory z a=memory s a);rewrite Wz,(Wv a Ah Ax).
apply Wu;rewrite P;lia.
Qed.
Lemma Yfan {F}(s t:state 64 F)h x pad o r ret:code s=Yi ->YGg s h x pad ->Ya s(strlit "rem")(n2w r) ->r<64 ->Ya s(strlit "out")o ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(YeRr,s)=(Some(panSem.Return ret),t) ->forall a,Yfal a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Rem Small O PadFit OutFit E a Ab.
pose proof RG as(Gh&Gx&Gp).
destruct(YaG(discard "memzero" _)_ s t ret eq_refl E)as(u&Zero&R).
destruct(YRw s u(rg "rmd_pad")(Const(n2w 128))pad 128 C Gp eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu&Gu&Wu).
set(copy:=discard "memcpy"[rg "rmd_pad";Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaG copy _ u t ret eq_refl R)as(v&Copy&R2).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact C).
assert(RGu:YGg u h x pad)by(unfold YGg;rewrite Gu;exact RG).
assert(Pu:eval u(rg "rmd_pad")=Some(ValWord pad))by exact(proj2(proj2 RGu)).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w r)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w r)));rewrite Lu;exact Rem).
pose proof(Qfe.copy_call_range u v(rg "rmd_pad")(Op asm.Add[loc "p";loc "i"])(loc "rem")pad r Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(RGv:YGg v h x pad)by exact(keep3 copy u v None h x pad Cu ltac:(vm_compute;reflexivity)Copy RGu).
pose proof(Yil _ _ _ _ Copy)as Lv.
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
destruct(Yb9Y _ _ _ _ _ _ R2)as(z&Tag&R3).
assert(TagAddr:eval v(Op asm.Add[rg "rmd_pad";loc "rem"])=Some(ValWord(pad+n2w r)%w)).
{ cbn[eval extra.OPT_MMAP rg loc];rewrite(proj2(proj2 RGv));change(FLOOKUP(locals v)(strlit "rem"))with(FLOOKUP(locals v)(strlit "rem"));rewrite Lv,Lu,Rem.
change(Some(ValWord(pad+(n2w r+n2w 0))%w)=Some(ValWord(pad+n2w r)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w r)%w=w2n pad+r)by(apply Yq;lia).
destruct(YG3 _(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz&Gz&Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value&fin& [= <-] &R4& ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaG(If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))(Assign Local(strlit "total")(Const(n2w 128)))panLang.Skip)YeRq head fin ret eq_refl R4)as(q&Test&End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z/\memory q=memory z/\Ya q(strlit "out")o).
{ destruct(YrC _ _ _ _ Test)as[(w&_&_&A)| ->].
- destruct(Yc5 _ _ _ _ A)as(y& [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total&Sz&Tq&Gq&Mq&Oq).
assert(Cq:code q=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Tag);exact Cv).
assert(RGq:YGg q h x pad)by(unfold YGg;rewrite Gq,Gz;exact RGv).
pose proof(Yfam q fin h x pad o total ret Cq RGq Tq Oq Sz PadFit OutFit End a Ab)as Wf.
destruct Ab as(_&_&Ap&_).
change(memory fin a=memory s a);rewrite Wf,Mq.
rewrite Wz by lia;rewrite Wv by lia;apply Wu;lia.
Qed.
Theorem Yfao {F}(s t:state 64 F)h x pad o n ret:code s=Yi ->YGg s h x pad ->Ya s(strlit "out")o ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->w2n h+40<=dimword 64 ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(Yh guestFn_ripemd160,s)=(Some(panSem.Return ret),t) ->forall a,Yfal a h x pad o ->memory t a=memory s a.
Proof.
intros C RG O N Width HFit PadFit OutFit E a Ab.
pose proof RG as(Gh&Gx&Gp).
destruct rmd_shape as(c0&c1&c2&c3&c4&Sh);rewrite Sh in E.
pose proof Ab as(Ah&_&_&_).
assert(Wk:forall k,k+8<=40 ->w2n(h+n2w k)%w=w2n h+k)by(intros k K;apply Yq;lia).
destruct(YeRt s _(rg "rmd_h")_ _ _ h(w2n h+40)C(Gh:eval s(rg "rmd_h")=Some(ValWord h))ltac:(lia)E)as(u1&E1&L1&G1&C1&W1).
destruct(YeRt u1 _ _ _ _ _ _(w2n h+40)C1(YeRu u1(rg "rmd_h")h(n2w 8)ltac:(change(FLOOKUP(globals u1)(strlit "rmd_h")=Some(ValWord h));rewrite G1;exact Gh))ltac:(rewrite(Wk 8)by lia;lia)E1)as(u2&E2&L2&G2&C2&W2).
destruct(YeRt u2 _ _ _ _ _ _(w2n h+40)C2(YeRu u2(rg "rmd_h")h(n2w 16)ltac:(change(FLOOKUP(globals u2)(strlit "rmd_h")=Some(ValWord h));rewrite G2,G1;exact Gh))ltac:(rewrite(Wk 16)by lia;lia)E2)as(u3&E3&L3&G3&C3&W3).
destruct(YeRt u3 _ _ _ _ _ _(w2n h+40)C3(YeRu u3(rg "rmd_h")h(n2w 24)ltac:(change(FLOOKUP(globals u3)(strlit "rmd_h")=Some(ValWord h));rewrite G3,G2,G1;exact Gh))ltac:(rewrite(Wk 24)by lia;lia)E3)as(u4&E4&L4&G4&C4&W4).
destruct(YeRt u4 _ _ _ _ _ _(w2n h+40)C4(YeRu u4(rg "rmd_h")h(n2w 32)ltac:(change(FLOOKUP(globals u4)(strlit "rmd_h")=Some(ValWord h));rewrite G4,G3,G2,G1;exact Gh))ltac:(rewrite(Wk 32)by lia;lia)E4)as(u5&E5&L5&G5&C5&W5).
assert(RG5:YGg u5 h x pad)by(unfold YGg;rewrite G5,G4,G3,G2,G1;exact RG).
assert(Lk:forall k,FLOOKUP(locals u5)k=FLOOKUP(locals s)k)by(intro k;rewrite L5,L4,L3,L2,L1;reflexivity).
assert(M5:memory u5 a=memory s a)by(rewrite W5,W4,W3,W2,W1 by lia;reflexivity).
unfold YeRs in E5.
destruct(returned_decl _ _ _ _ _ _ _ E5)as(v0&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(QaA.YdO YeRm _ head fin ret(fun x0 y v X=>YfU YeRm eq_refl x0 y _ X)Phase)as(z&Blocks&After).
assert(Nh:Ya head(strlit "n")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact N).
pose proof(YeRk head z(strlit "n")(strlit "ripemd160_block") [rg "rmd_h";Op asm.Add[loc "p";loc "i"]](n2w n)0 ltac:(discriminate)Nh eq_refl Blocks)as Small.
rewrite w2n_n2w,N.mod_small in Small by exact Width.
destruct(YeRx head z h x pad n 0 C5 RG5 Nh eq_refl ltac:(lia)Small Blocks)as(j&Iz&Le&R&RGz&Keys&Wz).
assert(Nz:Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact Nh).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value&last&V&Body& ->).
unfold Ya in Iz,Nz;cbn[eval extra.OPT_MMAP loc]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;rewrite<-n2w_sub in V by lia;injection V as<-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Ob:Ya b(strlit "out")o).
{ unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact O. }
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Blocks);exact C5).
pose proof(Yfan b last h x pad o(n-j)ret Cz RGz eq_refl R Ob PadFit OutFit Body a Ab)as Wt.
destruct Ab as(_&Ax&_&_).
change(memory last a=memory s a);rewrite Wt;change(memory z a=memory s a);rewrite Wz by lia;exact M5.
Qed.
End QbGQ.
Module QbGR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QFE Qk2.
Import QFt LinRel Qjy SiteTracker QbEy.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate dispatcher.
Definition rS:=[strlit "rmd_f";strlit "rmd_k";strlit "rmd_kp"].
    Definition rh:exp 64:=Var Global(strlit "rmd_h").
Definition rpad:exp 64:=Var Global(strlit "rmd_pad").
Definition rg1:exp 64:=Cmp asm.NotLower(kv "n")(Op asm.Add[kv "i";panLang.Const(n2w 64)]).
Definition rLb:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;Op asm.Add[kv "p";kv "i"]]) (Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 64)])).
Definition rW1:prog 64:=While rg1 rLb.
Definition rg2:exp 64:=Cmp asm.Less(kv "i")(panLang.Const(n2w 5)).
Definition rL2:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "st_le32")[Op asm.Add[kv "out";Panop Mul[kv "i";panLang.Const(n2w 4)]];panLang.Load One(Op asm.Add[rh;Panop Mul[kv "i";panLang.Const(n2w 8)]])]) (Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 1)])).
Definition rW2:prog 64:=While rg2 rL2.
Definition rIt:prog 64:=If(Cmp asm.NotLower(kv "rem")(panLang.Const(n2w 56)))(Assign Local(strlit "total")(panLang.Const(n2w 128)))panLang.Skip.
Definition rT:prog 64:=Seq rIt(Seq(panLang.Call(Some(None,None))(strlit "st_le64")[Op asm.Sub[Op asm.Add[rpad;kv "total"];panLang.Const(n2w 8)];panLang.Shift ast.Lsl(kv "n")(panLang.Const(n2w 3))]) (Seq(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;rpad]) (Seq(If(Cmp asm.Equal(kv "total")(panLang.Const(n2w 128)))(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;Op asm.Add[rpad;panLang.Const(n2w 64)]])panLang.Skip) (Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq rW2(panLang.Return(panLang.Const(n2w 0)))))))).
Definition rR:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "memzero")[rpad;panLang.Const(n2w 128)]) (Seq(panLang.Call(Some(None,None))(strlit "memcpy")[rpad;Op asm.Add[kv "p";kv "i"];kv "rem"]) (Seq(StoreByte(Op asm.Add[rpad;kv "rem"])(panLang.Const(n2w 128)))(Dec(strlit "total")One(panLang.Const(n2w 64))rT))).
Definition rB:prog 64:=Seq(panLang.Store rh(panLang.Const(n2w 1732584193))) (Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 8)])(panLang.Const(n2w 4023233417))) (Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 16)])(panLang.Const(n2w 2562383102))) (Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 24)])(panLang.Const(n2w 271733878))) (Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 32)])(panLang.Const(n2w 3285377520))) (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq rW1(Dec(strlit "rem")One(Op asm.Sub[kv "n";kv "i"])rR))))))).
Definition RP {F}(nw:word 64)(u:state 64 F):= (forall v,FLOOKUP(locals u)(strlit "rem")=Some v ->exists w,v=ValWord w/\w2n w<64) /\ (forall v,FLOOKUP(locals u)(strlit "total")=Some v ->v=ValWord(n2w 64) \/v=ValWord(n2w 128)) /\ FLOOKUP(locals u)(strlit "n")=Some(ValWord nw).
Definition Pi {F}(nw:word 64)(u:state 64 F):=forall v,FLOOKUP(locals u)(strlit "i")=Some v ->exists w,v=ValWord w/\w2n w<=w2n nw.
Definition rcls(q:prog 64):nat:=match q with|Seq(While(Cmp asm.Less _ _)_)_=>1|While(Cmp asm.Less _ _)_=>1|Seq(panLang.Call _ f _)(Assign _ _ _)=>if bool_decide(f=strlit "st_le32")then 2 else 0|panLang.Call _ f _=>if bool_decide(f=strlit "st_le32")then 2 else 0|Assign _ _(Op asm.Add[_;panLang.Const k])=>if w2n k=?1 then 3 else 0|panLang.Return _=>3|_=>0 end.
Definition RI {F} nw(q:prog 64)(u:state 64 F):=RP nw u/\(rcls q=0%nat ->Pi nw u) /\ (rcls q=1%nat ->exists w,FLOOKUP(locals u)(strlit "i")=Some(ValWord w) /\w2n w<=5) /\ (rcls q=2%nat ->exists w,FLOOKUP(locals u)(strlit "i")=Some(ValWord w) /\w2n w<5) /\ (is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+64).
Lemma w2n_mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
Example r_decl:FLOOKUP Yi(strlit "ripemd160")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_ripemd160,One)).
Proof. vm_compute;reflexivity. Qed.
  End QbGR.
Module QbGS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN QG QJ Qap.
Open Scope N_scope.
Import Qab.
Import QaQ QzX QaV.
Import QbEy Qf2 QU QbI SiteTracker QKJ Qk2 QFE.
Local Opaque evaluate Yi.
Import QMH QbGQ QbGR QadA.
Local Example quiet_rmd:YeU(strlit "ripemd160")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfap {F}(s:state 64 F)src len dst body ls rt out a h x pad:code s=Yi ->YGg s h x pad ->QJ.entry_call s(strlit "ripemd160")[src;len;dst]body ls rt ->eval s dst=Some(ValWord out) ->w2n out+20<=dimword 64 ->w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=w2n out ->YpO a s body ls.
Proof.
intros M G Call D Fit H X P Below r t Run Flow.
pose proof(YsZ _ _ _ _ _ _ M Call quiet_rmd)as Free.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yah]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(YjH(body,set_locals ls(dec_clock s))M Free _ _ Run payload eq_refl). }
pose proof Call as(vs&Args&_).
destruct(QbEy.entry3 s _ _ _ _ _ _ _ _ _ _ M r_decl Args Call)as(p&n&o& -> & -> & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval s src)in Args;[|discriminate Args];destruct(eval s len)in Args;[|discriminate Args].
injection Args as _ _ Eq;subst o.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
assert(L:Ya en(strlit "n")n)by reflexivity.
assert(N:Ya en(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;exact L).
refine(Yfao en t h x pad out(w2n n)ret M G eq_refl N(w2n_lt n)_ _ Fit Run a _);[lia|lia|].
unfold Yfal;auto.
Qed.
Lemma Yfaq {F}(s:state 64 F)body ls rt out a:code s=Yi ->Ya s(strlit "out")out ->QJ.entry_call s(strlit "memzero")[Var Local(strlit "out");panLang.Const(n2w 12)]body ls rt ->w2n out+32<=dimword 64 ->w2n a+8<=w2n out ->YpO a s body ls.
Proof.
intros C O Entry Fit Before r t Run _.
pose proof(checked_callee _ _ _ _ _ _ C Entry)as Ch.
destruct Entry as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in O;rewrite O in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
exact(Yh0 _ en a C(YdAh en out 12 a eq_refl eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)(or_introl Before)) (_,en)(reached_root _ _)Ch r t Run).
Qed.
End QbGS.
Module QbGT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN QG QJ Qap.
Open Scope N_scope.
Import QaG Qab.
Import QaQ Qta QzX Qaq Qaf Qae Qca.
Import QU QbI SiteTracker QKJ Qk2 QFE QG0 Qaa.
Local Opaque evaluate Yi.
Import QjJ Qkm QeS QsR Qbf QbGO QMH QbGS.
Local Definition Yfar:=Yh guestFn_pre_ripemd160.
Definition Yfas {F}(en:state 64 F)low:Prop:=forall z y sh xs tail,reached Yfar en(DecCall y sh(strlit "alloc")xs tail)z ->exists hp,Yn z hp/\ low<=w2n hp<=scratchStart.
Theorem Yfat {F}(en s:state 64 F)low site args name:code en=Yi ->Yfas en low ->lreach Yfar en site s ->YJ site name args ->(name=strlit "memzero" \/name=strlit "ripemd160") ->exists out,Ya s(strlit "out")out/\low<=w2n out/\w2n out+32<=dimword 64.
Proof.
intros C Floor R Here Kind.
destruct(Ymr _ _ _ _ _ _ _ R)as[(-> &_)|(v&E&Sh&A)];[contradiction|].
destruct(Ymr _ _ _ _ _ _ _ A)as[(-> &_)|(v1&E1&Sh1&B)];[contradiction|].
destruct(Yfy _ _ _ _ _ _ _ _ B)as[(-> &_)|(bd&ls&rt&val&u&Enter&Run&Sv&Sr&SeqAt)];[destruct Here as[Bad _];destruct Kind;congruence|].
destruct(YdW _ _ _ _ _ SeqAt)as[(-> &_)|[Left|(m&Pay&Alloc)]];[contradiction| |].
{ pose proof(lreach_sub _ _ _ _ Left)as[<-|[]];destruct Here as[Bad _];destruct Kind;congruence. }
assert(Seen:reached Yfar en(DecCall(strlit "out")One(strlit "alloc")[panLang.Const(n2w 32)] (match Yh guestFn_pre_ripemd160 with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ rest))))=>rest|_=>panLang.Skip end))m).
{ apply Y8;eapply lrs;[|apply l_seqr;exact Pay].
eapply lrs;[|eapply l_cont;[exact Enter|exact Run|exact Sv|exact Sr]].
eapply lrs;[|eapply l_dec;[exact E1|exact Sh1]].
eapply lrs;[apply lr0|eapply l_dec;[exact E|exact Sh]]. }
destruct(Floor _ _ _ _ _ Seen)as(hp&Ptr&Low&High).
destruct(Yfy _ _ _ _ _ _ _ _ Alloc)as[(-> &_)|(ab&al&ar&ret&fin&Ent&Eval&_&_&Tail)].
{ destruct Here as[Bad _];destruct Kind;congruence. }
destruct(Yfah m fin ab al ar ret hp(YN _ _ C _ _ Seen)Ptr High Ent Eval)as(-> &Fit).
exists hp;split;[|auto].
unfold Ya;lazymatch type of Tail with lreach ?root _ _ _=>rewrite(YjI(strlit "out")root _ _ _ ltac:(vm_compute;reflexivity)Tail)end;reflexivity.
Qed.
Local Lemma direct {F} root(start:state 64 F)b en p s:act(fun _=>true)root start b en p s ->lreach root start p s.
Proof. induction 1;[assumption|discriminate]. Qed.
Theorem Yfau {F}(caller:state 64 F)args ls rt ev a low h x pad:code caller=Yi ->YGg caller h x pad ->QJ.entry_call caller(strlit "pre_ripemd160")args Yfar ls rt ->YF caller ev ->YH ev ->w2n a<w2n ev ->w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=low ->Yfas(set_locals ls(dec_clock caller))low ->YpO a caller Yfar ls.
Proof.
intros C G Enter Active Fr Below H X P Bound Floor r t Run Flow.
assert(Name:Yqy(strlit "pre_ripemd160")=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller))in*.
refine(YeR3(fun _=>true)Yfar en a C(checked_callee _ _ _ _ _ _ C Enter) (YeR7 _ _ _ _ _ _ C Name Enter)_ _ r t Run _).
- intros b be p s At.
pose proof(lreach_sub _ _ _ _(direct _ _ _ _ _ _ At))as I.
cbn[Yfar Yh guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[try exact Logic.I|]);[..|destruct I].
all:intros dst v Addr Value;refine(YeR9 caller s _ _ _ _ _ _ _ _ dst v ev a C Name Enter Active(Yk1 _ _ _ _ _ _ _ At)Fr(or_introl Below)_ Addr Value);reflexivity.
- intros b be p s f actual bd als art At Called _ Invoke.
pose proof(direct _ _ _ _ _ _ At)as R.
pose proof(Ydb Yfar en _ _ C R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I.
cbn[Yfar Yh guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[cbn[YJ]in Called;try contradiction|]);[..|destruct I].
all:pose proof Called as Site;destruct Called as[<- <-].
+intros res last Eval _;destruct Invoke as(vs&_&L&_);rewrite Cs in L.
exact(f_equal(fun x=>fst x a)(Yb3 3(strlit "words_of")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals als(dec_clock s))last res Cs Eval)).
+pose proof(YEF _ _ _ _ _ _ ev C Name Enter Active _ _(Yk1 _ _ _ _ _ _ _ At))as Current.
intros res last Eval Kind.
refine(YeRK s last _ bd als art res ev Cs Current Invoke Eval Kind a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(destruct Fr as(_&Roof&_);unfold scratchEnd in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+intros res last Eval _;exact(YeRJ s last(strlit "alloc")_ _ _ _ _ Cs ltac:(vm_compute;reflexivity)Invoke Eval a).
+destruct(Yfat en s low _ _(strlit "memzero")C Floor R(conj eq_refl eq_refl)(or_introl eq_refl))as(out&L&Low&Fit).
exact(Yfaq s bd als art out a Cs L Invoke Fit ltac:(lia)).
+destruct(Yfat en s low _ _(strlit "ripemd160")C Floor R(conj eq_refl eq_refl)(or_intror eq_refl))as(out&L&Low&Fit).
assert(Add:w2n(out+n2w 12)%w=w2n out+12)by(apply Yq;lia).
refine(Yfap s _ _ _ bd als art(out+n2w 12)%w a h x pad Cs _ Invoke _ ltac:(lia)H X P ltac:(lia)).
*destruct G as(Gh&Gx&Gp);split;[|split].
-- rewrite(YdOF(strlit "rmd_h")12 Yfar en _ _ C ltac:(vm_compute;reflexivity)R);exact Gh.
-- rewrite(YdOF(strlit "rmd_x")12 Yfar en _ _ C ltac:(vm_compute;reflexivity)R);exact Gx.
-- rewrite(YdOF(strlit "rmd_pad")12 Yfar en _ _ C ltac:(vm_compute;reflexivity)R);exact Gp.
*unfold Ya in L;cbn[eval extra.OPT_MMAP];rewrite L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbGT.
Module QbGU.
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
Import QT QN QJ Qap.
Open Scope N_scope.
Import Qab.
Import QaQ.
Import Qk2 QMH.
Local Opaque evaluate.
Import Qv3 Qag.
  Definition YJe {F}(s:state 64 F)(limit:N):Prop:=forall g c v,List.In(g,c) [(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->FLOOKUP(globals s)g=Some(ValWord v) ->w2n v+c<=limit.
Local Lemma Yfav g c:List.In(g,c)[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->List.In(g,c)statT.
Proof. unfold statT;cbn[List.In];tauto. Qed.
Theorem Yfaw {F} root(start:state 64 F)p s lo hi:code start=Yi ->root_keeps root=true ->reached root start p s ->YJe start lo ->lo<=hi ->YJe s hi.
Proof.
intros C Keeps R Buffers Le g c v I G.
pose proof(Yfav g c I)as Member.
unfold root_keeps in Keeps;rewrite forallb_forall in Keeps.
rewrite(proj2(Yaf _ _(YIS g c Member)_ _ _ _ C(Keeps(g,c)Member)R))in G.
exact(N.le_trans _ _ _(Buffers g c v I G)Le).
Qed.
Lemma Yfax {F}(s:state 64 F) (a:word 64)h x pad:YJe s(w2n a) ->YGg s h x pad ->w2n h+40<=w2n a/\ w2n x+128<=w2n a/\ w2n pad+128<=w2n a.
Proof.
intros Rooms(H&X&P);split;[|split].
- exact(Rooms _ 40 _(or_intror(or_introl eq_refl))H).
- exact(Rooms _ 128 _(or_introl eq_refl)X).
- exact(Rooms _ 128 _(or_intror(or_intror(or_introl eq_refl)))P).
Qed.
End QbGU.
Module QbGV.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG1 Qk2 Qag Qdx Qaj Qbo QJ Qaf QN QT QcB Qad Qae Qf2 QaV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma allocated_statement_has_no_return {F}(s t:state 64 F)key span value:evaluate(Ymm key span,s)<>(Some(panSem.Return value),t).
Proof.
intro Run;unfold Ymm in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[out|]z]in Run;[destruct out|];try discriminate Run.
destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);discriminate Run.
Qed.
  Definition Yfay {F}(s:state 64 F)key span floor:Prop:=exists hp,Yn s hp/\floor<=w2n hp<=w2n Yy/\ forall v,FLOOKUP(globals s)key=Some(ValWord v) ->w2n v+span<=w2n hp.
Local Definition no_calls(_:funname):=false.
Local Lemma Yfaz key:forallb(entry_ok key no_calls)(functions guestAst)=true.
Proof. apply forallb_forall;intros x _;reflexivity. Qed.
Definition cursor_leaf key span(q:prog 64):bool:= (keeps_key key no_calls q&&keeps_key(strlit "heap_ptr")no_calls q) ||match gapat q with|Some(g,Const n)=>bool_decide(g<>strlit "heap_ptr") && (bool_decide(g<>key) || (span<=?w2n n)) |_=>false end.
Theorem Yfb0 {F} p(s t:state 64 F)key span floor ret:key<>strlit "heap_ptr" ->code s=Yi ->Yfm(cursor_leaf key span)no_calls p=true ->Yfay s key span floor ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yfay t key span floor.
Proof.
intros Diff C Check Init Run.
assert(Same:forall(x y:state 64 F),Yx y=Yx x ->Yfay x key span floor ->Yfay y key span floor).
{ intros x y Eq;unfold Yfay,Yn;rewrite(f_equal snd Eq:globals y=globals x);auto. }
refine(YAr p s(fun st=>Yfay st key span floor)Same(cursor_leaf key span)no_calls _ _ p Check s _ t(reached_root _ _)Init Run Logic.I).
2:{ intros q f args Bad;discriminate Bad. }
intros q Leaf x o y At(hp&Ptr& (Low&High) &Old)E Flow.
pose proof(YN _ _ C _ _ At)as Cx.
unfold cursor_leaf in Leaf;apply orb_true_iff in Leaf as[Keep|Alloc].
- apply andb_true_iff in Keep as(K&H).
exists hp;unfold Yn;rewrite(Yao _ _(Yfaz _) (q,x)Cx H _ _ E), (Yao _ _(Yfaz _) (q,x)Cx K _ _ E);auto.
- destruct(gapat q)as[[g arg]|]eqn:A;[|discriminate Alloc].
destruct arg;try discriminate Alloc.
apply andb_true_iff in Alloc as(Fresh&Size);apply bool_decide_spec in Fresh.
pose proof(Ydi4 q g(Const w)A)as ->.
replace w with(n2w(w2n w):word 64)in E by apply n2w_w2n.
destruct o as[[| | | |value|tag exc|evt]|];cbn[YaX QaV.Yah]in Flow;try contradiction.
+exact(False_rect _(allocated_statement_has_no_return x y g(w2n w)value E)).
+subst tag;exfalso;exact(YjH(Ymm g(w2n w),x)Cx ltac:(vm_compute;reflexivity)_ _ E exc eq_refl).
+destruct(Ytu x y g(w2n w)hp Cx Ptr High(w2n_lt w)E)as(Grow&Max&_&G).
exists(Yac hp(n2w(w2n w)));split.
*unfold Yn;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
*split;[lia|];intros v Bind;rewrite G,!FLOOKUP_UPDATE in Bind.
destruct(decide(g=key))as[Eq|Ne].
-- injection Bind as<-;apply orb_true_iff in Size as[Bad|Fits].
++apply bool_decide_spec in Bad;congruence.
++apply N.leb_le in Fits;lia.
-- destruct(decide _);[congruence|];specialize(Old v Bind);lia.
Qed.
End QbGV.
Module QbGW.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qdx QJ QN QT Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbGV QbGU QaA.
Definition Y0f:= [(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)].
Definition Yfb1:prog 64:=Call(Some(None,None))(strlit "ripemd160_init")[].
Definition Yfb2:prog 64:=Call(Some(None,None))(strlit "blake2_init")[].
Local Definition checks p:=forallb(fun gc=>bool_decide(fst gc<>strlit "heap_ptr") &&Yfm(cursor_leaf(fst gc)(snd gc))(fun _=>false)p)Y0f.
Local Example init_checks:checks(Yh guestFn_ripemd160_init)=true/\ checks(Yh guestFn_blake2_init)=true/\ FLOOKUP Yi(strlit "ripemd160_init")=Some([],(Yh guestFn_ripemd160_init,One)) /\ FLOOKUP Yi(strlit "blake2_init")=Some([],(Yh guestFn_blake2_init,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yfb3 {F}(s:state 64 F)floor:Prop:=exists hp,Yn s hp/\floor<=w2n hp<=w2n Yy/\YJe s(w2n hp).
Lemma Yfb4 {F}(s:state 64 F)floor: (forall key span,In(key,span)Y0f ->Yfay s key span floor) ->Yfb3 s floor.
Proof.
intros All.
destruct(All _ _(or_introl eq_refl))as(hp&Ptr&Bound&_).
exists hp;split;[exact Ptr|split;[exact Bound|]].
intros key span v I G;destruct(All key span I)as(q&Hq&_&Keep).
unfold Yn in Ptr,Hq;rewrite Ptr in Hq;injection Hq as<-;exact(Keep v G).
Qed.
Local Lemma init_call {F}(s t:state 64 F)f p floor:code s=Yi ->checks p=true ->FLOOKUP Yi f=Some([],(p,One)) ->Yfb3 s floor ->evaluate(Call(Some(None,None))f[],s)=(None,t) ->Yfb3 t floor.
Proof.
intros C Check D(hp&Ptr&Bound&Rooms)Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&u& [= <-] &Look&Body&_& ->).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
apply Yfb4;intros key span I.
pose proof(proj1(forallb_forall _ _)Check(key,span)I)as Checked.
cbn[fst snd]in Checked;apply andb_true_iff in Checked as(Diff&K);apply bool_decide_spec in Diff.
lazymatch type of Body with evaluate(_,?entry)=_=>refine(Yfb0 p entry u key span floor ret Diff C K _ Body)end.
exists hp;split;[exact Ptr|split;[exact Bound|intros v;exact(Rooms key span v I)]].
Qed.
Theorem Yfb5 {F}(s u t:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->YJe s(w2n hp) ->evaluate(Yfb1,s)=(None,u) ->evaluate(Yfb2,u)=(None,t) ->Yfb3 t(w2n hp).
Proof.
intros C Ptr High Old R B;destruct init_checks as(Cr&Cb&Dr&Db).
refine(init_call u t _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)Cb Db _ B).
refine(init_call s u _ _ _ C Cr Dr _ R).
exists hp;split;[exact Ptr|split;[split;[apply N.le_refl|exact High]|exact Old]].
Qed.
End QbGW.
Module QbGX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qan QmQ Qmo QbH Qlc Qaq Qce.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qce Qaq QbH Qav Qae Qe3.
Import alignment.
Import Qan QmQ QaS Qqp Qfd Qfq.
Import QHR QbGW QbGU QvK Qv3 Qva QgW.
Local Definition before_ripe:=fst(split_sequence 6 YGs).
Local Definition from_ripe:=snd(split_sequence 6 YGs).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.
Local Example late_checks:forallb(YaD YKl YSS)(functions guestAst)=true/\ init_spine YKl YSS 6 YGs=true/\ init_spine YKl YSS 2 from_ripe=true/\ forallb(YaD ripe_mark writer_family)(functions guestAst)=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)Y0f=true/\ excludes_site Ynb Yno after_blake=true/\ check_marks[]after_blake=true/\Yg8 after_blake=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 YpZ)) && (snd gc<=?w2n YG))Y0f=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaZ.
Local Opaque evaluate Yi guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem Yfb6 {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase -> (forall key span,In(key,span)Y0f ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->YKl p=true ->reached YpZ s p u ->exists hp,Yn u hp/\YJe u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed&First&Next&Ripe&Keeps&NoInit&Marks&Pure&Old).
change(reached(Yh guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(YcSr YgO _ s u p(proj1 M)eq_refl eq_refl Mark Path)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(YcSr YnI _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcSr Yn3 _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybxj s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YI _ _ _ _ Sponge Mb))as Cc.
destruct(Ybdp _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d&Before&T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YcSM 6 YGs c d Before)as ToD.
pose proof(YN _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem&Early&Mk&Wr).
assert(Heap:YaJ(w2n YG)(globals d)).
{ refine(Yom YGs c(w2n YG)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaR _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Heap as(hd&Ptr&Low&High).
assert(Members:forall key span,In(key,span)Y0f ->In(key,span)statT).
{ unfold Y0f,statT;cbn[In];tauto. }
assert(Initial:YJe d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K&Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 YpZ),s)=(None,d))by exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yao _ _(YIS _ _(Members _ _ I)) (fst(split_sequence 9 YpZ),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as<-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(Ybdp _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e&Both&Tail).
change(evaluate(Seq Yfb1(Seq Yfb2 panLang.Skip),d)=(None,e))in Both.
destruct(Ya5 _ _ _ _ Both)as(mid&R&Rest).
destruct(Ya5 _ _ _ _ Rest)as(last&B&Stop).
rewrite evaluate_eqn in Stop;injection Stop as<-.
destruct(Yfb5 d mid last hd CodeD Ptr High Initial R B)as(he&Pe& (_&Max) &Rooms).
pose proof(YN from_ripe d CodeD _ _(YcSM 2 from_ripe d last Both))as Ce.
assert(End:YaJ(w2n he)(globals u)).
{ refine(Yom after_blake last(w2n he)Ce _ YKl(proj2 block_record_floor_checks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaR _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp&Q&Le&_);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yaf _ _(YIS _ _(Members _ _ I))after_blake last p u Ce(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
exact(N.le_trans _ _ _(Rooms key span v I G)Le).
Qed.
End QbGX.
Module QbGY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa6 QbW QbG Qg8 QaA Qak QQ QY Qdi QaX QG Qae Qad.
Import SourceSemantics.
Import Qah Qfq QaT Qbs QG.
Import QbGX QbGW QbGU Qv3 Qta Qmf Qaw QHR QcB Qan QnI QaB QfX Qfn.
Local Opaque guestAst Yi evaluate.
Theorem Yfb7 input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YRl u ->exists hp,Yn u hp/\w2n YG<=w2n hp<=w2n Yy/\YJe u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in*.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(YcSs s u YRl M Base eq_refl Path)as(hp&Ptr&Bound).
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)Y0f ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold Y0f in I;unfold statT;cbn[List.In]in*;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(YbfV key(n2w 0)guestAst _ _ false(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(Yfb6 entry u YRl M Base Zero eq_refl Tail)as(q&Hq&Room).
unfold Yn in Hq;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr.
rewrite Ptr in Hq;injection Hq as<-;exists hp;auto.
Qed.
Theorem Yfb8 input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yev st ->exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\ w2n YG<=w2n bs/\YJe st(w2n bs).
Proof.
intros D Site;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkD _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
set(root:=Yh guestFn_state_init)in*.
destruct(Yhh _ _ _ _ block_factory_position root _ _ last v(reached_root _ _)Run)as(u&stop&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ E At)as Creation.
destruct(Yfb7 input ctxt s0 k u D Creation)as(bs&Ptr& (Low&High) &Rooms).
pose proof(YN _ _(proj1 M)_ _ Creation)as Cu.
destruct(YaG(Ymm(strlit "bs")80)YB7 u stop v eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytu u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_&_&_&Gl).
destruct(YsJ _ _ _ _ _ Path _ _ Whole)as(z&All&Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(Yao _ _(proj1 QnI.block_pointer_after_init) (YB7,mid)Cm ltac:(vm_compute;reflexivity)_ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- split;[exact Low|].
intros key span ptr I K;change(FLOOKUP(globals last)key=Some(ValWord ptr))in K;rewrite G in K.
assert(Member:List.In(key,span)statT)by(unfold statT;cbn[List.In]in I|-*;tauto).
assert(Checked:root_keeps YRl=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(Yao _ _(YIS _ _ Member)(YRl,u)Cu(Checked(key,span)Member)_ _ Whole)in K.
exact(Rooms key span ptr I K).
Qed.
End QbGY.
Module QbGZ.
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
Import QT QG QJ Qap.
Open Scope N_scope.
Import Qab.
Import QaQ.
Import Qk2.
Local Opaque evaluate.
Import Qv3.
Import Qbd Qa6.
Local Definition Yfb9(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "gasv" /\ f=strlit "stack_pop")|_=>false end.
Local Definition YfbA:=outside_names(List.map strlit["execute_block";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";
"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Local Example quiet_after_init:forallb(cut_entry Yeg Yfb9 YfbA)(functions guestAst)=true/\ YfA Yeg Yfb9 YfbA QG.entry_call=true/\ YfA Yeg Yfb9 YfbA(Yh guestFn_op_staticcall)=false/\ YfA Yeg Yfb9 YfbA(Yh guestFn_op_delegatecall)=false/\ root_keeps Yev=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbGZ.
Module QbGa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ QsR Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 Qad Qax Qbt SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 QJI Qk2 QsR.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qk2 Qy9 QEO Qbt Qax Qad.
Local Opaque Yi guestAst evaluate dispatcher.
  Section Separated.
Variable cell:word 64.
Definition Yl1(H:N)(p:word 64)(n:N):Prop:=w2n p+n<=H/\ (w2n p+n<=w2n cell \/w2n cell+8<=w2n p).
Definition sepH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->Yl1 H p c.
Definition sepG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->Yl1 H p c.
Lemma YfbB {F} H env pr(s u:state 64 F):sepH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' &Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma YfbC {F} H env(s:state 64 F)e n a:H<dimword 64 ->sepH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->Yl1 H a n.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(YdhY _ _ _ P)as(r&I&Le);destruct(YdhX s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold Yl1 in*;rewrite Wa by lia;lia.
Qed.
Lemma YfbD {F} H stat(s:state 64 F)e n a:H<dimword 64 ->sepG H stat s ->Ydhb stat e n=true ->eval s e=Some(ValWord a) ->Yl1 H a n.
Proof.
intros Hd O P E;unfold Ydhb in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(YdhY _ _ _ P)as(r&I&Le);destruct(Ydha s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold Yl1 in*;rewrite Wa by lia;lia.
Qed.
Theorem YfbE {F}(s:state 64 F)x i(p iv k a:word 64)b n H:H<dimword 64 ->FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->Yl1 H p(b*w2n k) -> (eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->Yl1 H a n.
Proof.
intros Hd Lx Li Lt Ln Room E;unfold Yl1 in*;destruct(YdhT s i iv k Li)as(M1&M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(YKX _ _ _ _ E)as(aa&bb&A1&B1&Ed);injection Ed as ->;cbn[eval]in A1;rewrite Lx in A1;injection A1 as<-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as<-.
- rewrite wadd by(rewrite Y00 by exact Mk;nia);rewrite Y00 by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite Y00 by exact Mk;nia);rewrite Y00 by exact Mk;nia.
Qed.
Lemma YfbF {F}(s:state 64 F)H b E k ie val lo hi r pb:H<dimword 64 ->iok ie s ->aev ie[]E=Some(lo,hi) ->hi*w2n k<=r ->eval s b=Some(ValWord pb) ->Yl1 H pb r ->eval s(Op asm.Add[b;Panop Mul[E;Const k]])=Some val ->exists w,val=ValWord w/\Yl1 H w(r-hi*w2n k).
Proof.
intros Hd Ii Ae Le Eb Rb Ev;unfold Yl1 in*.
destruct(YKX _ _ _ _ Ev)as(pa&mb&Ea&Mb& ->);rewrite Eb in Ea;injection Ea as<-.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Ydi7 ie[]s Ii(Yui s)E lo hi ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
exists(pb+xe*k)%w;split;[reflexivity|].
assert(Mk:w2n xe*w2n k<=hi*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite Y00 by exact Mk';lia);rewrite Y00 by exact Mk';lia.
Qed.
Theorem YfbG {F}(x z:state 64 F)args b ls rt(nv:word 64)v:code x=Yi ->entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] -> (exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart) ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p/\Yl1 scratchStart p(w2n nv).
Proof.
intros C(vs&A' &L&_)A(hp&Hp&Low&Hle)E;rewrite A in A';injection A' as<-.
rewrite C in L;destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(m&Eq&Arg& ->).
injection Eq as<-.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
destruct(Yd8(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p&Hp' &Room&Upper& -> &_&_).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as<-.
exists hp;split;[reflexivity|].
unfold Yl1;change(w2n Yy)with 2952790016 in*;change scratchStart with 2952790016 in*;specialize(Room Hle);lia.
Qed.
End Separated.
End QbGa.
Module QbGb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3 QeS Qc0 Qs9 QsK Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qk2 Qy9 QEO.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbGa.
  Section SepI.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
  Variable ispec:funname->list(nat*(N*N)).
Lemma YfbH {F} H env ix(s:state 64 F)e n a:H<dimword 64 ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->YR9 stat env ix e n=true ->eval s e=Some(ValWord a) ->Yl1 cell H a n.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(YfbD cell H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(YfbC cell H env s e n a Hd O P E)|].
unfold Ydhg in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln&Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] &Ib&Q);apply andb_true_iff in Q as(Q1&Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(YdhY _ _ _ Q2)as(r&Ir&Le).
pose proof(Ydhf e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(YKX _ _ _ _ E)as(aa&bb&A1&B1&_);cbn[eval]in A1;cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p&iv&Lx&Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(YfbE cell s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(unfold Yl1 in*;nia)_).
destruct o;[left|right];exact E.
Qed.
Lemma YfbI {F} H env(s:state 64 F)x e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->eval s e0=Some val ->sepH cell H(decenv stat x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:sepH cell H(ck(neqv x)env)(set_var x val s))by(apply(YfbB cell H env _ s _ O);intros k K;apply Yhx;exact(YtA x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as ->.
destruct(YdhX s e0 y c p0 Pf Ev)as(p&Lp&Wa);pose proof(O _ _ _(YdhV _ _ _ Ag)Lp)as Bd.
unfold Yl1 in*;rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as ->.
destruct(Ydha s e0 g c p0 Gf Ev)as(p&Lp&Wa);pose proof(Og _ _ _(YdhV _ _ _ Ag)Lp)as Bd.
unfold Yl1 in*;rewrite Wa by lia;lia.
Qed.
Lemma sep_decI_ok {F} H env ie(s:state 64 F)y e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->eval s e0=Some val ->sepH cell H(decI stat y e0 env ie)(set_var y val s).
Proof.
intros Hd O Og Ii Ev.
assert(Kp:sepH cell H(ck(neqv y)env)(set_var y val s))by(apply(YfbB cell H env _ s _ O);intros k K;apply Yhx;exact(YtA y k K)).
pose proof(YfbI H env s y e0 val Hd O Og Ev)as Df.
unfold decI;destruct(dpat e0)as[[[[gl x]E]k]|]eqn:Dp;[|exact Df].
pose proof(YePK e0 gl x E k Dp)as Sh.
destruct(if gl then aget stat x else aget env x)as[r|]eqn:Ag;[|exact Df];destruct(aev ie[]E)as[[lo hi]|]eqn:Ae;[|exact Df].
destruct(hi*w2n k<=?r)eqn:Le;[|exact Df];apply N.leb_le in Le.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as ->.
rewrite Sh in Ev;destruct(YKX _ _ _ _ Ev)as(pa&mb&Ea&_&_).
assert(Rb:Yl1 cell H pa r).
{ destruct gl;cbn[eval]in Ea;[exact(Og _ _ _(YdhV _ _ _ Ag)Ea)|exact(O _ _ _(YdhV _ _ _ Ag)Ea)]. }
destruct(YfbF cell s H _ E k ie(ValWord p0)lo hi r pa Hd Ii Ae Le Ea Rb Ev)as(w&Q&B);injection Q as ->;exact B.
Qed.
Lemma YfbJ {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Yl1 cell H a n.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(YfbH H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma YfbK {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=false ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->inS f=true/\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Yl1 cell H a r.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si&A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(YfbH H env ix s x r a Hd O Oi Og P E).
Qed.
Section ActI.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkI_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkI isW wreq spec inS stat ispec se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[chkI]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassign ie[]x e0);split;[exact A|split;[|split;[|split]]].
+exact(sep_decI_ok H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yhx;exact(YtA x k K).
+exact(YdiO[]s x e0 val ie Ii(Yui s)H0).
+exact(YGS se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[tauto|split;[|split;[|split]]].
+apply(YfbB cell H env _ s u O);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+exact(YdiJ[](p,s)ie None u eq_refl Ii(Yui s)H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YHo(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yui s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+apply(YfbB cell H env _ s _ O);intros k K;reflexivity.
+exact(Ydhj g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(Yui s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcML r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkI];rewrite(YdiF _ 7 J Cl),!YdO3;exact A|split;[|split;[|split]]]; [apply(YfbB cell H env _ s u O);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |refine(YdiC _ _ u Cl(YdiJ[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yui _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yui s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YHo(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+apply(YfbB cell H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(Y7W key ie s _ Ii);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Ydhl se s _ key So);intros x N;rewrite Yhx by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YGS se _ key sh val So' Hs)end. }
3:{ apply(Y7W key ie s _ Ii);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(YfbB cell H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(YdhW s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(YfbG cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as<-;unfold Yl1 in*;lia.
Qed.
Theorem sep_chkI_sound se env ix ie q(u:state 64 F):chkI isW wreq spec inS stat ispec se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' &env' &ix' &ie' &A' &O' &Oi' &Ii' &S');exact(sep_chkI_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActI.
Lemma sep_storeI_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(panLang.Store de dv)=true ->Ykr de=None ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Yl1 cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkI]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydhe se s dv v n So V Vs);exact(YfbH H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D).
Qed.
Lemma sep_byteI_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(StoreByte de dv)=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->Yl1 cell H dst 1.
Proof. intros Hd A O Oi Ii Og D;cbn[chkI]in A;exact(YfbH H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D). Qed.
Lemma sep_entry_okI {F} H(s:state 64 F)f args bd ls rt:H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->fcheckI isW wreq spec inS stat ispec f=true -> (forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Yl1 cell H a r) -> (forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->chkI isW wreq spec inS stat ispec(params f)(env0 spec f)[] (ie0 ispec f)bd=true/\sepH cell H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\ iok(ie0 ispec f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs&Av&L&_)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckI,ie0,env0,pname,params in*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YSd _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply Ydhv;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(Ydhy _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Ydhw ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(Ydhx _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YSd _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YSd _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(Ydhy _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalI.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkI isW wreq spec inS stat ispec se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckI isW wreq spec inS stat ispec f=true.
Lemma YfbL {G}(x:state 64 G):iok[]x.
Proof. intros y lo hi[]. Qed.
Theorem sep_actI_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkI isW wreq spec inS stat ispec se env ix ie q=true/\sepH cell H env u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkI_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(YfbL _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(Ydhz rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(Ydhz rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
pose proof(cokI_of isW wreq spec inS stat ispec se env ix ie p f args Ap Here)as Cok;unfold cokI in Cok;apply andb_true_iff in Cok as(Cok&Ci);rewrite Wf in Ci;cbn[orb]in Ci.
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold YePJ in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(Ydi7 ie[]s Iip(Yui s)x l h v Ae Ev)as(w& -> &Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs&Av&_);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
destruct(YfbK H env _ f args s Hd Cok Wf Op Oix(HGall p s(Yk1 isW rb start _ _ _ _ A)))as(Si&Bds).
pose proof(YN _ _ C _ _(Yk1 isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okI H s f args bd ls rt Hd Cs En(Fall f Si)Bds Iarg)as(Ab&Ob&Sb&Ib).
refine(sep_chkI_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yk1 isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(Yk1 isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actI_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Ykr de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Yl1 cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_storeI_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(Yk1 isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actI_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->Yl1 cell H dst 1.
Proof.
intros A D;destruct(sep_actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_byteI_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(Yk1 isW rb start _ _ _ _ A))D).
Qed.
Theorem sep_actI_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YJ q f args ->isW f=true ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Yl1 cell H a n.
Proof.
intros A Here Wf;destruct(sep_actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(YfbJ H env _ f args s Hd(proj1(proj1(andb_true_iff _ _)(cokI_of isW wreq spec inS stat ispec se env ix ie q f args Ap Here)))Wf Op(okIx_app _ _ s(okIx_ixi ie s Iip)Oip)(HGall _ _(Yk1 isW rb start _ _ _ _ A))).
Qed.
End GlobalI.
End SepI.
End QbGb.
Module QbGc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QbEq QEr QbEr QzE QZE Qta QFE Qk2 Qav QBx Qf9.
Open Scope N_scope.
  Definition hard4_call(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f&&negb(YfUg f) |_=>false end.
Definition YfbM:=filter(fun it=>negb(YfUg(fst it)))YfUb.
Fixpoint hc_grow4(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow4 n(bad++map fst(filter(fun it=>negb(YfUa(fst it)bad) &&existsb(fun g=>YfUa g bad)(snd it))YfbM))end.
Definition YfbN:=Eval vm_compute in hc_grow4 40(filter(fun f=>isW3 f&&negb(YfUg f))(map fst(functions guestAst))).
Definition hard4_allowed f:=negb(YfUa f YfbN).
Local Example b4_marked_ok:forallb(YaD hard4_call hard4_allowed)(functions guestAst)=true/\ excludes_site hard4_call hard4_allowed(bodyof b2R)=true/\Yqy b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfbO args:wreq3(strlit "memcpy")args=wreq1(strlit "memcpy")args.
Proof.
assert(B1:bool_decide(strlit "memcpy"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memcpy"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma YfbP args:wreq3(strlit "memzero")args=wreq1(strlit "memzero")args.
Proof.
assert(B1:bool_decide(strlit "memzero"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memzero"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma YfbQ f args:bool_decide(f=strlit "sha256")=false ->bool_decide(f=strlit "ripemd160")=false ->wreq3 f args=wreq1 f args.
Proof. intros B1 B2;unfold wreq3;rewrite B1,B2;reflexivity. Qed.
Local Opaque Yi guestAst evaluate dispatcher.
End QbGc.
Module QbGd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw Qag CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qrv QbEq Qr8 QEr QbEr QzE QZE QEO Qv3 Qta QFE QG0 Qk2 Q2J Qayq Qav QBx Qf9.
Open Scope N_scope.
Import QbGa QbGb QJV QbGU.
Definition YfbR:renv:=[(strlit "b2_v",128)].
Import Q6D QbGc.
Lemma YfbS {F}(s:state 64 F)args bd ls rt rs c:code s=Yi ->QJ.entry_call s(strlit "memcpy")args bd ls rt ->wreq1(strlit "memcpy")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Yl1 c scratchStart a n) ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YfUd args rs W)as(d&sr&n&w& -> &Cv& ->);destruct ProofBatch0084.QbEr.helper_decls as(_&_&Dc).
destruct(YdG s _[d;sr;n]bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
destruct(YdG s _[d;sr;n]_ ls rt _ _ _ 2%nat(strlit "n")n C En Dc eq_refl eq_refl)as(len&_&El&Hl).
rewrite(YdhW s n w Cv)in El;injection El as<-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit&Gap);pose proof ProofBatch0084.QbEr.scratch_room2.
refine(YdN5 _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.
Definition YfbT f:=YfUY f||bool_decide(f=strlit "memcpy").
Definition hard4_allowed f:=existsb(fun k=>bool_decide(f=strlit k)) ["pre_blake2f";"blake2b_f";"blake2_g";"alloc";"heap_mark";"heap_release";"trap_with";"charge_gas";"memcpy";"st_le64";"st_le32"].
Definition hard4_call(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f&&negb(YfbT f) |_=>false end.
Local Example separated_blake_checks:chkI isW3 wreq3 b2sp inB YfbR b2isp[] [] [] [] (bodyof b2R)=true/\ forallb(fcheckI isW3 wreq3 b2sp inB YfbR b2isp)b2S=true/\ root_keeps(bodyof b2R)=true/\Yqy b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example b4_marked_ok:forallb(YaD hard4_call hard4_allowed)(functions guestAst)=true/\ excludes_site hard4_call hard4_allowed(bodyof b2R)=true/\Yqy b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma b2HG {F}(en:state 64 F)cell:code en=Yi ->YJe en(w2n cell) ->w2n cell<=scratchStart ->forall q s,reached(bodyof b2R)en q s ->sepG cell scratchStart YfbR s.
Proof.
intros C Rooms Low q s At g c v[Eq|[]]G;injection Eq as<- <-.
assert(Member:List.In(strlit "b2_v",128)statT)by(unfold statT;cbn[List.In];tauto).
pose proof(proj2(proj2 b2_ok))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(Yaf _ _(YIS _ _ Member)_ _ _ _ C(K _ Member)At))in G.
pose proof(Rooms(strlit "b2_v")128 v(or_intror(or_intror(or_intror(or_introl eq_refl))))G)as Bound;unfold Yl1;lia.
Qed.
Local Lemma b2fall f:inB f=true ->fcheckI isW3 wreq3 b2sp inB YfbR b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 separated_blake_checks))as A;rewrite forallb_forall in A;exact(A f(YsY f _ M)). Qed.
Theorem YfbU {F}(caller:state 64 F)args ls rt ev c:code caller=Yi ->QJ.entry_call caller b2R args(bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->w2n c<=scratchStart ->let en:=set_locals ls(dec_clock caller)in YJe en(w2n c) -> (forall y sh args' tl(s:state 64 F),reached(bodyof b2R)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->YfJ(bodyof b2R)en c.
Proof.
intros C Entry Ev Fr Below Low en Rooms HAall;destruct b4_marked_ok as(Cl&X&Port).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Empty:sepH c scratchStart[]en)by(intros x k p I;destruct I).
pose proof(proj1 separated_blake_checks)as Root.
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(YfJl isW3(bodyof b2R)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Ykr de)as[k|]eqn:K.
+exact(YeR9 caller s b2R args(bodyof b2R)ls rt de dv k dst v ev c C Port Entry Ev(Yk1 _ _ _ _ _ _ _ A)Fr Out K D V).
+pose proof(sep_actI_store c isW3 wreq3 b2sp inB YfbR b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit& [Under|Over]);[apply Y1M;exact Under|apply YeLJ;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actI_byte c isW3 wreq3 b2sp inB YfbR b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 de dv s dst A D)as Le.
destruct Le as(_& [Under|Over]);[subst c;pose proof(YeOk dst);lia|exact(YeLK c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YN _ _ Ce _ _(Yk1 _ _ _ _ _ _ _ A))as Cs.
destruct(YfUY f)eqn:Ez.
+apply orb_true_iff in Ez as[Cg|Hh].
*apply bool_decide_spec in Cg;subst f.
pose proof(YEF caller b2R args(bodyof b2R)ls rt ev C Port Entry Ev _ _(Yk1 _ _ _ _ _ _ _ A))as Evs.
exact(YfUZ s args' bd ls' rt' ev c Cs Evs En Fr Out).
*exact(YeRI s f args' bd ls' rt' Cs Hh En c).
+destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
*apply bool_decide_spec in Copy;subst f.
destruct(sep_actI_wcall c isW3 wreq3 b2sp inB YfbR b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 p s _ args' A Here Wf)as(rs&Wq&Rg).
rewrite YfbO in Wq;exact(YfbS s args' bd ls' rt' rs c Cs En Wq Rg).
*exfalso;pose proof(YaR hard4_call hard4_allowed Cl _ _ _ _ Ce X(Yk1 _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[hard4_call]in M;unfold YfbT in M;rewrite Wf,Ez,Copy in M;discriminate M.
Qed.
End QbGd.
Module QbGe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qrv Qr8 QEr QbEr QZE QFE Qk2 Q2J Qav QBx Qf9.
Open Scope N_scope.
Import QbGa QJV QadA.
Lemma YfbV {F}(s:state 64 F)args bd ls rt rs c:code s=Yi ->QJ.entry_call s(strlit "memzero")args bd ls rt ->wreq1(strlit "memzero")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Yl1 c scratchStart a n) ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YfUc args rs W)as(d&n&w& -> &Cv& ->);destruct ProofBatch0084.QbEr.helper_decls as(_&Dz&_).
destruct(YdG s _[d;n]bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
destruct(YdG s _[d;n]_ ls rt _ _ _ 1%nat(strlit "n")n C En Dz eq_refl eq_refl)as(len&_&El&Hl).
rewrite(YdhW s n w Cv)in El;injection El as<-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit&Gap);pose proof ProofBatch0084.QbEr.scratch_room2.
refine(YdAh _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.
Theorem YfbW {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "st_be64")args bd ls rt ->forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+8<=scratchStart ->w2n c+8<=w2n e0 ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QbEr.sb_ok as(Root&Fl&Cl&X);destruct ProofBatch0084.QbEr.helper_decls as(Ds&_).
destruct(YdG s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be64"))en(DecCall y sh(strlit "alloc")args' tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp/\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaR sb_mark sbS Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",8)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okGLo(w2n c+8) []u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo(w2n c+8) [(strlit "p",8)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Hc. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS f=true ->fcheck sbW sbreq sbspec sbS[]f=true).
{ intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(YfJl sbW(bodyof(strlit "st_be64"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Ykr de)as[k|]eqn:K.
+exfalso;pose proof(YaR sb_mark sbS Cl _ _ _ _ Ce X(Yk1 _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+exact(YeLM sbW sbreq sbspec sbS[]scratchStart(w2n c+8)_ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YeLN sbW sbreq sbspec sbS[]scratchStart(w2n c+8)_ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
Theorem YfbX {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "st_be32")args bd ls rt ->forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+4<=scratchStart ->w2n c+8<=w2n e0 ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QbEr.sb32_ok as(Root&Fl&Cl&X);pose proof ProofBatch0084.QbEr.sb32_decl as Ds.
destruct(YdG s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be32"))en(DecCall y sh(strlit "alloc")args' tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp/\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaR sb_mark sbS32 Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",4)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okGLo(w2n c+8) []u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo(w2n c+8) [(strlit "p",4)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Hc. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS32 f=true ->fcheck sbW sbreq sbspec sbS32[]f=true).
{ intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(YfJl sbW(bodyof(strlit "st_be32"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Ykr de)as[k|]eqn:K.
+exfalso;pose proof(YaR sb_mark sbS32 Cl _ _ _ _ Ce X(Yk1 _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+exact(YeLM sbW sbreq sbspec sbS32[]scratchStart(w2n c+8)_ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YeLN sbW sbreq sbspec sbS32[]scratchStart(w2n c+8)_ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
End QbGe.
Module QbGf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QFE Qk2.
Open Scope N_scope.
Import QJV.
Section BGlobal.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp/\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0[]rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
Theorem YfbY b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YJ q f args ->isW f=true ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->L<=w2n a/\w2n a+n<=H.
Proof.
intros A Here Wf.
destruct(YeLL isW wreq spec inS stat H L rb start se0 en0 C Hd HS HAall Root HGall HGlall Ro Rl Rs Fall _ _ _ _ A)as(se&env&ix&Ap&Op&Olp&Oip&Sp).
pose proof(Ydhr isW wreq spec inS stat se env ix q f args Ap Here)as Check.
unfold callok in Check;rewrite Wf in Check;destruct(wreq f args)as[rs|];[|discriminate Check].
exists rs;split;[reflexivity|];intros x n a Member E;rewrite forallb_forall in Check.
pose proof(Yk1 isW rb start _ _ _ _ A)as R.
split.
- exact(YeLC stat H L env ix s x n a Hd Op Olp Oip(HGall _ _ R)(HGlall _ _ R)(Check(x,n)Member)E).
- exact(Ydhh isW wreq spec inS stat H env ix s x n a Hd Op Oip(HGall _ _ R)(Check(x,n)Member)E).
Qed.
End BGlobal.
End QbGf.
Module QbGg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qrv QbEq Qr8 QEr QbEr QZE Qta QFE QG0 Qk2 Q2J Qav QBx Qf9.
Open Scope N_scope.
Import QbGa QJV QbGd QbGe QbGf.
  Theorem YfbZ {F}(caller:state 64 F)r args ls rt ev c:In r closed ->Yqy r=true ->code caller=Yi ->QJ.entry_call caller r args(bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->YfJ(bodyof r)en c.
Proof.
intros Ir Port C Entry Ev Fr Below en HAall.
destruct ProofBatch0084.QbEr.hard2_closed as(Hc2&Xs).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof r)en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rl:okLo(w2n c+8) []en)by(intros g k p[]).
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(YfJl isW1(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Ykr de)as[k|]eqn:K.
+exact(YeR9 caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev(Yk1 _ _ _ _ _ _ _ A)Fr Out K D V).
+exact(YeLM isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(Ydxc r Ir) (okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (Ydxb r Ir)b0 e0 de dv s dst v A K D V c(N.le_refl _)).
- intros b0 e0 de dv s dst A D E.
exact(YeLN isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(Ydxc r Ir) (okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (Ydxb r Ir)b0 e0 de dv s dst A D c(N.le_refl _)E).
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YN _ _ Ce _ _(Yk1 _ _ _ _ _ _ _ A))as Cs.
destruct(YfUY f)eqn:Ez.
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YEF caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(Yk1 _ _ _ _ _ _ _ A))as Evs.
exact(YfUZ s args' bd ls' rt' ev c Cs Evs En Fr Out).
- exact(YeRI s f args' bd ls' rt' Cs Hh En c). }
destruct(YfbY isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(Ydxc r Ir) (okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (Ydxb r Ir)b0 e0 p s f args' A Here Wf)as(rs&Wq&Rg).
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Yl1 c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold Yl1;auto. }
destruct(bool_decide(f=strlit "memzero"))eqn:Bz;[apply bool_decide_spec in Bz;subst f;exact(YfbV s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "memcpy"))eqn:Bc;[apply bool_decide_spec in Bc;subst f;exact(YfbS s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "st_be32"))eqn:B4.
{ apply bool_decide_spec in B4;subst f.
destruct(YfUf args' rs Wq)as(d&v& -> & ->);pose proof ProofBatch0084.QbEr.sb32_decl as Ds.
destruct(YdG s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w&_&Ew&_).
exact(YfbX s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))). }
destruct(bool_decide(f=strlit "st_be64"))eqn:Bs.
+apply bool_decide_spec in Bs;subst f.
destruct(YfUe args' rs Wq)as(d&v& -> & ->);destruct ProofBatch0084.QbEr.helper_decls as(Ds&_).
destruct(YdG s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w&_&Ew&_).
exact(YfbW s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
+exfalso.
pose proof(proj1(forallb_forall _ _)Xs r Ir)as X.
pose proof(YaR YfUh YfUk Hc2 _ _ _ _ Ce X(Yk1 _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[YfUh]in M;unfold YfUg in M;rewrite Wf,Ez,Bz,Bc,Bs,B4 in M;discriminate M.
Qed.
End QbGg.
Module QbGh.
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
Import QT QJ Qap.
Open Scope N_scope.
Import Qab.
Import QaQ Qta Qf9.
Import Qk2.
Local Opaque evaluate.
Import QZE.
Definition Yfba:=List.map strlit["pre_ecrecover";"pre_modexp";"pre_alt_bn128_add";"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";"pre_kzg_point_evaluation";"pre_p256verify"].
Local Example classify_handlers:forallb(fun f=>existsb(fun k=>bool_decide(f=k)) (Qf9.closed++Yfba++List.map strlit["pre_blake2f";"pre_ripemd160";"pre_sha256"]))YeP1=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfbb f:Yqy f=true ->f<>strlit "pre_blake2f" ->f<>strlit "pre_ripemd160" ->f<>strlit "pre_sha256" ->List.In f Qf9.closed \/List.In f Yfba.
Proof.
intros P B R S;apply existsb_exists in P as(k&I&E);apply bool_decide_spec in E;subst k.
pose proof(proj1(forallb_forall _ _)classify_handlers f I)as H.
apply existsb_exists in H as(k&J&E);apply bool_decide_spec in E;subst k.
rewrite !in_app_iff in J;cbn[List.map List.In]in J;destruct J as[J|[J|J]];[now left|now right|];destruct J as[J|[J|[J|[]]]];congruence.
Qed.
End QbGh.
Module QbGi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QbEq QEr QbEr QDd Qca Qv3 QQ QFE Qk2 QBx Qf9.
Open Scope N_scope.
  Definition mid2(f:funname):bool:=YfUg f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "u256_to_be32").
Definition Yfbc:=filter(fun it=>negb(mid2(fst it)))YfUb.
Fixpoint hc_grow3(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow3 n(bad++map fst(filter(fun it=>negb(YfUa(fst it)bad) &&existsb(fun g=>YfUa g bad)(snd it))Yfbc))end.
Local Example u256_decl:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(bodyof(strlit "u256_to_be32"),One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yfbd args rs:wreq1(strlit "u256_to_be32")args=Some rs ->exists a d,args=[a;d] /\rs=[(d,32)].
Proof.
assert(B1:bool_decide(strlit "u256_to_be32"=strlit "memzero")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "u256_to_be32"=strlit "memcpy")=false)by(vm_compute;reflexivity).
assert(B3:bool_decide(strlit "u256_to_be32"=strlit "st_be64")=false)by(vm_compute;reflexivity).
assert(B4:bool_decide(strlit "u256_to_be32"=strlit "st_be32")=false)by(vm_compute;reflexivity).
unfold wreq1;rewrite B1,B2,B3,B4,(proj2(bool_decide_spec _)eq_refl);destruct args as[|a[|d[|x l]]];try discriminate.
intros[= <-];exists a,d;auto.
Qed.
Local Opaque Yi guestAst evaluate dispatcher.
Section B2.
Context {F:Type}(caller:state 64 F)(r:funname)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis Ir:In r closed2.
Hypothesis C:code caller=Yi.
Hypothesis Entry:QJ.entry_call caller r args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YNa rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis Mst:mapped(set_locals ls(dec_clock caller)).
End B2.
  End QbGi.
Module QbGj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QbEq QEr QbEr QZE Qv3 Qta QFE Qk2 Qav QBx Qf9 QzE QbGc.
Open Scope N_scope.
  Definition handled3(f:funname):bool:=YfUg f||bool_decide(f=strlit "sha256") ||bool_decide(f=strlit "u256_to_be32").
Definition Yfbe(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f&&negb(handled3 f) |_=>false end.
Definition Yfbf:=filter(fun it=>negb(handled3(fst it)))YfUb.
Fixpoint hc_grow3b(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow3b n(bad++map fst(filter(fun it=>negb(YfUa(fst it)bad) &&existsb(fun g=>YfUa g bad)(snd it))Yfbf))end.
Definition Yfbg:=Eval vm_compute in hc_grow3b 40(filter(fun f=>isW3 f&&negb(handled3 f))(map fst(functions guestAst))).
Definition Yfbh f:=negb(YfUa f Yfbg).
Definition Yfbi:=map strlit["pre_sha256";"pre_kzg_point_evaluation"].
Local Example b3m_ok:forallb Yqy closed3=true/\forallb(YaD Yfbe Yfbh)(functions guestAst)=true/\ forallb(fun r=>excludes_site Yfbe Yfbh(bodyof r))Yfbi=true/\(forall r,In r Yfbi ->In r closed3).
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|intros r I;vm_compute in I|-*;tauto]]]. Qed.
Lemma Yfbj args rs:wreq3(strlit "sha256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq3;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Lemma Yfbk args:wreq3(strlit "u256_to_be32")args=wreq1(strlit "u256_to_be32")args.
Proof. exact(YfbQ(strlit "u256_to_be32")args ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)). Qed.
Local Opaque Yi guestAst evaluate dispatcher.
Section B3.
Context {F:Type}(caller:state 64 F)(r:funname)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis Ir:In r closed3.
Hypothesis C:code caller=Yi.
Hypothesis Entry:QJ.entry_call caller r args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YNa rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis ShaSt:forall q(u:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))q u ->exists st pad,FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad) /\ w2n st+64<=scratchStart/\w2n pad+128<=scratchStart.
End B3.
  End QbGj.
Module QbGk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qrv Qr8 QEr QbEr QbEs QZE QFE Qk2 Q2J Qav QBx.
Open Scope N_scope.
Import QJV QbGe QbGf.
Theorem Yfbl {F} isW wreq spec inS(rb:prog 64)(en:state 64 F)en0 c:code en=Yi ->chk isW wreq spec inS[] []en0[]rb=true ->(forall f,inS f=true ->fcheck isW wreq spec inS[]f=true) ->okH scratchStart en0 en ->okLo(w2n c+8)en0 en -> (forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) -> (forall de dv(u:state 64 F),reached rb en(panLang.Store de dv)u ->Ykr de=None) -> (forall b0 e0 p s f args bd ls rt,act isW rb en b0 e0 p s ->YJ p f args ->isW f=true ->QJ.entry_call s f args bd ls rt -> (exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a/\w2n a+n<=scratchStart) ->YfJ bd(set_locals ls(dec_clock s))c) ->YfJ rb en c.
Proof.
intros Ce Root Fall Ro Rl HAall NoEv Calls.
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached rb en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(GL:forall q(u:state 64 F),reached rb en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
apply(YfJl isW rb en c).
- intros b0 e1 de dv u dst v A D V.
pose proof(NoEv de dv u(Yk1 _ _ _ _ _ _ _ A))as K.
exact(YeLM isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YeLN isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s f args bd ls rt A Here Wf En.
exact(Calls b0 e1 p s f args bd ls rt A Here Wf En(YfbY isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 p s f args A Here Wf)).
Qed.
Theorem Yfbm {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "u256_to_be32")args bd ls rt ->forall d e0,nth_error args 1=Some d ->eval s d=Some(ValWord e0) ->w2n e0+32<=scratchStart ->w2n c+8<=w2n e0 ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QbEs.u_ok as(Root&Fl&Cl&X&Du).
destruct(YdG s _ args bd ls rt _ _ _ 1%nat(strlit "out")d C En Du eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
apply(Yfbl isWu wreq1(fun _=>[])inSu _ en[(strlit "out",32)]c Ce Root).
- intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I).
- intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room.
- intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Hc.
- intros y sh args' tl u R;exfalso;pose proof(YaR sb_mark YfUl Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M.
- intros de dv u R;pose proof(YaR sb_mark YfUl Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;destruct(Ykr de);[discriminate M|reflexivity].
- intros b0 e1 p0 s0 f args' bd' ls' rt' A Here Wf En'(rs&Wq&Rg).
unfold isWu in Wf;apply bool_decide_spec in Wf;subst f.
pose proof(YN _ _ Ce _ _(Yk1 _ _ _ _ _ _ _ A))as Cs.
destruct(YfUe args' rs Wq)as(d' &v& -> & ->).
destruct(YdG s0 _[d';v]bd' ls' rt' _ _ _ 0%nat(strlit "p")d' Cs En'(proj1 ProofBatch0084.QbEr.helper_decls)eq_refl eq_refl)as(w&_&Ew&_).
exact(YfbW s0 _ bd' ls' rt' c Cs En' d' w eq_refl Ew(proj2(Rg d' 8 w(or_introl eq_refl)Ew))(proj1(Rg d' 8 w(or_introl eq_refl)Ew))).
Qed.
End QbGk.
Module QbGl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbI QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QbI QcI Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QbEq Qr8 QEr QbEr QzE QZE QQ QFE Qk2.
Open Scope N_scope.
Import QbGa QbGc QbGd QbGj QbGi QbGM QbGk QbGe QzX QKJ QbGN QC4 QDf Qan.
Theorem Yfbn {F}(s:state 64 F)f args' bd ls' rt' c:mapped s ->YMC s YSj YUX ->w2n YG<=w2n c ->QJ.entry_call s f args' bd ls' rt' ->handled3 f=true ->YfUY f=false ->forall rs,wreq3 f args'=Some rs -> (forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a/\w2n a+n<=scratchStart) ->YpO c s bd ls'.
Proof.
intros M G Front En H3 Ez rs Wq Rg.
pose proof(proj1 M)as Cs.
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd.
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Yl1 c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold Yl1;auto. }
assert(Whole:YfJ bd(set_locals ls'(dec_clock s))c ->YpO c s bd ls').
{ intros Writes r t Run _;exact(Yh0 bd(set_locals ls'(dec_clock s))c Cs Writes(bd,set_locals ls'(dec_clock s)) (reached_root _ _) (checked_callee _ _ _ _ _ _ Cs En)r t Run). }
pose proof H3 as Hf';unfold handled3,YfUg in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bh]|Bu].
*apply bool_decide_spec in Bz;subst f;rewrite YfbP in Wq;apply Whole;exact(YfbV s args' bd ls' rt' rs c Cs En Wq Sep).
*apply bool_decide_spec in Bc;subst f;rewrite YfbO in Wq;apply Whole;exact(YfbS s args' bd ls' rt' rs c Cs En Wq Sep).
*apply bool_decide_spec in Bs;subst f.
rewrite(YfbQ(strlit "st_be64")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(YfUe args' rs Wq)as(d&v& -> & ->).
destruct(YdG s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En(proj1 ProofBatch0084.QbEr.helper_decls)eq_refl eq_refl)as(w&_&Ew&_).
apply Whole;exact(YfbW s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
*apply bool_decide_spec in Bs;subst f.
rewrite(YfbQ(strlit "st_be32")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(YfUf args' rs Wq)as(d&v& -> & ->).
destruct(YdG s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En ProofBatch0084.QbEr.sb32_decl eq_refl eq_refl)as(w&_&Ew&_).
apply Whole;exact(YfbX s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))).
*apply bool_decide_spec in Bh;subst f.
destruct(Yfbj args' rs Wq)as(a&b&d& -> & ->).
destruct(YdG s _ _ bd ls' rt' _ _ _ 2%nat(strlit "out")d Cs En s_decl eq_refl eq_refl)as(o&_&Eo&_).
destruct(Rg d 32 o(or_introl eq_refl)Eo)as(Lo&Hi).
exact(Yfaf s a b d bd ls' rt' o c M G En Eo ltac:(lia)Front Lo).
*apply bool_decide_spec in Bu;subst f;rewrite Yfbk in Wq.
destruct(Yfbd args' rs Wq)as(a0&d& -> & ->).
destruct(YdG s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En QbGi.u256_decl eq_refl eq_refl)as(w&_&Ew&_).
apply Whole;exact(Yfbm s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 32 w(or_introl eq_refl)Ew))(proj1(Rg d 32 w(or_introl eq_refl)Ew))).
Qed.
End QbGl.
Module QbGm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbI QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qaq Qac Qaf.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw Qag CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QbI QcI Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qrv QbEq QEr QbEr QzE QZE QQ Qta QFE QG0 Qk2 Qav Qf9.
Open Scope N_scope.
Import QJV QbGj QbGf QzX QKJ QC4 QDf Qan QbGl.
Local Definition kr:=strlit "pre_kzg_point_evaluation".
Local Example sha_kept:keeps_key(strlit "sha_st")YceC(bodyof kr)=true/\ keeps_key(strlit "sha_pad")YceC(bodyof kr)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfbo {F} (contracts:funname->list(nat*N)) (inside:funname->bool)(caller:state 64 F)args ls rt ev c:chk isW3 wreq3 contracts inside[] [] [] [] (bodyof kr)=true -> (forall f,inside f=true ->fcheck isW3 wreq3 contracts inside[]f=true) ->mapped caller ->YMC caller YSj YUX ->w2n YG<=w2n c ->QJ.entry_call caller kr args(bodyof kr)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof kr)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->YpO c caller(bodyof kr)ls.
Proof.
intros Root Fall M G Front Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:Yqy kr=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof kr)en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rl:okLo(w2n c+8) []en)by(intros g k p[]).
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YeR3 isW3(bodyof kr)en c Ce(checked_callee _ _ _ _ _ _ C Entry) (YeR7 _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Ykr de)as[k|]eqn:K end.
*exact(YeR9 caller s kr args(bodyof kr)ls rt _ _ k dst v ev c C Port Entry Ev(Yk1 _ _ _ _ _ _ _ A)Fr Out K D V).
*exact(YeLM isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 _ _ s dst v A K D V c(N.le_refl _)).
+intros dst D;exact(YeLN isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 _ _ s dst A D c(N.le_refl _)).
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(Yk1 _ _ _ _ _ _ _ A)as R.
pose proof(YN _ _ Ce _ _ R)as Cs.
destruct(YfUY f)eqn:Ez.
{ assert(Writes:YfJ bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YEF caller kr args(bodyof kr)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YfUZ s actual bd als art ev c Cs Evs En Fr Out).
- exact(YeRI s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(Yh0 bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
assert(H3:handled3 f=true).
{ destruct(handled3 f)eqn:H3;[reflexivity|].
destruct QbGj.b3m_ok as(_&Cl&Xs&_).
pose proof(proj1(forallb_forall _ _)Xs kr(or_intror(or_introl eq_refl)))as X.
pose proof(YaR Yfbe Yfbh Cl _ _ _ _ Ce X R)as Bad.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Yfbe]in Bad;rewrite Wf,H3 in Bad;discriminate Bad. }
destruct(YfbY isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 p s f actual A Here Wf)as(rs&Wq&Rg).
refine(Yfbn s f actual bd als art c(path_mapped _ en _ _ M R)_ Front En H3 Ez rs Wq Rg).
destruct sha_runtime_checks as(S&P&_).
unfold YMC;rewrite(proj2(Yaf _ _ S _ _ _ _ Ce(proj1 sha_kept)R)), (proj2(Yaf _ _ P _ _ _ _ Ce(proj2 sha_kept)R));exact G.
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbGm.
Module QbGn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QzE QZE QFE Qk2 Qf9.
Open Scope N_scope.
Definition Yfbp:=strlit "pre_kzg_point_evaluation".
Definition Yfbq:=Eval vm_compute in rootS3 Yfbp.
Definition Yfbr:=Eval vm_compute in iter3 16 Yfbq[].
Definition Yfbs:=tlook Yfbr.
Definition kzg_in f:=memb f(Yfbq).
Example kzg_check:chk isW3 wreq3 Yfbs kzg_in[] [] [] [] (bodyof Yfbp)=true/\ forallb(fcheck isW3 wreq3 Yfbs kzg_in[])(Yfbq)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfbt f:kzg_in f=true ->fcheck isW3 wreq3 Yfbs kzg_in[]f=true.
Proof. intro M;pose proof(proj2 kzg_check)as A;rewrite forallb_forall in A;exact(A f(YsY f _ M)). Qed.
End QbGn.
Module QbGo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QzE QZE QFE Qk2 Qf9.
Open Scope N_scope.
Import QIq Q8x.
Definition Yfbu:=List.map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Definition Yfbv:=Eval vm_compute in flat_map rootS3 Yfbu.
Definition Yfbw:=Eval vm_compute in iter3 16 Yfbv[].
Definition bn_req(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook Yfbw f.
Definition bn_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(bn_req f,[])].
Definition bn_in f:=memb f Yfbv.
Example bn_check:forallb(fun r=>chkA isW3 wreq3 bn_contract bn_in[] [] [] [] [] (bodyof r))Yfbu=true/\ forallb(fcheckA isW3 wreq3 bn_contract bn_in[])Yfbv=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfbx f:bn_in f=true ->fcheckA isW3 wreq3 bn_contract bn_in[]f=true.
Proof. intro M;pose proof(proj2 bn_check)as A;rewrite forallb_forall in A;exact(A f(YsY f _ M)). Qed.
End QbGo.
Module QbGp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3 QeS Qc0 Qs9 QsK QJI Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qk2 Qy9 QEO.
Local Opaque Yi guestAst evaluate.
  Import QIq QbGb QbGa.
Section SepA.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Lemma Yfby rl {F} H env ie(s:state 64 F)e n a:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->rok rl s ->iptr rl stat env ie e n=true ->eval s e=Some(ValWord a) ->Yl1 cell H a n.
Proof.
intros Hd O G Oi R P E;unfold iptr in P.
destruct(ipat2 e)as[[[b E0]k]|]eqn:Ip.
2:{ destruct(gpat2 e)as[[[g E0]k]|]eqn:Gp;[|exact(YfbC cell H env s _ n a Hd O P E)].
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(YfbC cell H env s _ n a Hd O P E)].
destruct(aget stat g)as[r|]eqn:Ag;[|exact(YfbC cell H env s _ n a Hd O P E)].
apply N.leb_le in P;pose proof(YdiM e g E0 k Gp)as ->.
destruct(YKX _ _ _ _ E)as(pa&mb&Ea&Mb&Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(G _ _ _(YdhV _ _ _ Ag)Ea)as Rm;unfold Yl1 in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Ydi7 ie rl s Oi R E0 lo h ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite Y00 by exact Mk';lia);rewrite Y00 by exact Mk';lia. }
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(YfbC cell H env s _ n a Hd O P E)].
pose proof(YdiL e b E0 k Ip)as ->.
destruct(YdhY _ _ _ P)as(r&Ir&Le).
destruct(YKX _ _ _ _ E)as(pa&mb&Ea&Mb&Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(O _ _ _ Ir Ea)as Rm;unfold Yl1 in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Ydi7 ie rl s Oi R E0 lo h ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite Y00 by exact Mk';lia);rewrite Y00 by exact Mk';lia.
Qed.
Section ActA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkA_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkA isW wreq alts inS stat se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[chkA]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassignA ie x e0);split;[exact A|split;[|split;[|split]]].
+exact(sep_decI_ok cell isW wreq(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yhx;exact(YtA x k K).
+exact(iassignA_ok isW wreq alts inS s x e0 val ie Ii H0).
+exact(YGS se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exits_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[exact A|split;[|split;[|split]]].
+apply(YfbB cell H env _ s u O);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+exact(YdiJ[](p,s)ie None u eq_refl Ii(Yui s)H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YHo(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YePR ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,ix,(refT[]g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
exact(refT_ok[]g ie s w Ii(Yui s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YePR ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,ix,(refF g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
subst w;exact(refF_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yui s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+apply(YfbB cell H env _ s _ O);intros k K;reflexivity.
+exact(Ydhj g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(Yui s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcML r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkA];rewrite(YdiF _ 7 J Cl),!YdO3;exact A|split;[|split;[|split]]]; [apply(YfbB cell H env _ s u O);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |refine(YdiC _ _ u Cl(YdiJ[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yui _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yui s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YHo(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+apply(YfbB cell H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(Y7W key ie s _ Ii);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Ydhl se s _ key So);intros x N;rewrite Yhx by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YGS se _ key sh val So' Hs)end. }
3:{ apply(Y7W key ie s _ Ii);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(YfbB cell H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YePQ ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(YfbG cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as<-;unfold Yl1 in*;lia.
Qed.
Theorem sep_chkA_sound se env ix ie q(u:state 64 F):chkA isW wreq alts inS stat se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' &env' &ix' &ie' &A' &O' &Oi' &Ii' &S');exact(sep_chkA_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActA.
Lemma sep_storeA_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(panLang.Store de dv)=true ->Ykr de=None ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Yl1 cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkA]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydhe se s dv v n So V Vs);unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(YfbH cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Yfby[]H env ie s de(8*n)dst Hd O Og Ii(Yui s)A D)].
Qed.
Lemma sep_byteA_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(StoreByte de dv)=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->Yl1 cell H dst 1.
Proof.
intros Hd A O Oi Ii Og D;cbn[chkA]in A;unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(YfbH cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Yfby[]H env ie s de 1 dst Hd O Og Ii(Yui s)A D)].
Qed.
Lemma sep_wcallA_site {F} H env ix ie f args(s:state 64 F):H<dimword 64 ->cokA isW wreq alts inS stat env ix ie f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->exists rs,wreq f(map(csub ie)args)=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Yl1 cell H a n.
Proof.
intros Hd A Wf O Oi Ii Og;unfold cokA in A;rewrite Wf in A;destruct(wreq f(map(csub ie)args))as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A.
exact(YfbH cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s x n a Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og(A(x,n)I)E).
Qed.
Lemma sep_entry_okA {F} H(s:state 64 F)f args bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->fcheckA isW wreq alts inS stat f=true -> (forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Yl1 cell H a r) -> (forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->chkA isW wreq alts inS stat(params f)(env0(fun _=>fst al)f)[] (ie0A al f)bd=true/\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\ iok(ie0A al f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C(vs&Av&L&_)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckA,ie0A,env0,pname,params in*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
rewrite forallb_forall in Fc;specialize(Fc al Ial).
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YSd _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply Ydhv;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(Ydhy _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Ydhw ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(Ydhx _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YSd _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YSd _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(Ydhy _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalA.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkA isW wreq alts inS stat se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckA isW wreq alts inS stat f=true.
Theorem sep_actA_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkA isW wreq alts inS stat se env ix ie q=true/\sepH cell H env u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkA_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(YePM _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(Ydhz rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(Ydhz rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
pose proof(cokA_of isW wreq alts inS stat se env ix ie p f args Ap Here)as Cok;unfold cokA in Cok;rewrite Wf in Cok.
apply andb_true_iff in Cok as(Si&Ex);apply existsb_exists in Ex as(al&Ial&Alok);unfold altok in Alok;apply andb_true_iff in Alok as(Rooms&Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
pose proof(HGall p s(Yk1 isW rb start _ _ _ _ A))as Og.
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Yl1 cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(YfbH cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s _ r a Hd Op Oix Og P(YePS ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold YePJ in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(Ydi7 ie[]s Iip(Yui s)x l h v Ae Ev)as(w& -> &Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs&Av&_);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
pose proof(YN _ _ C _ _(Yk1 isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okA H s f args bd ls rt al Ial Hd Cs En(Fall f Si)Bds Iarg)as(Ab&Ob&Sb&Ib).
refine(sep_chkA_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yk1 isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(Yk1 isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actA_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Ykr de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Yl1 cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_storeA_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(Yk1 isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actA_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->Yl1 cell H dst 1.
Proof.
intros A D;destruct(sep_actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_byteA_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(Yk1 isW rb start _ _ _ _ A))D).
Qed.
  Theorem sep_actA_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YJ q f args ->isW f=true ->exists ie rs,iok ie s/\wreq f(map(csub ie)args)=Some rs/\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Yl1 cell H a n) /\ forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros A Here Wf;destruct(sep_actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
destruct(sep_wcallA_site H env ix ie f args s Hd(cokA_of isW wreq alts inS stat se env ix ie q f args Ap Here)Wf Op Oip Iip(HGall _ _(Yk1 isW rb start _ _ _ _ A)))as(rs&Rq&Bd).
exists ie,rs;split;[exact Iip|split;[exact Rq|split;[exact Bd|]]].
intros e v E;exact(YePS ie s e v Iip E).
Qed.
End GlobalA.
End SepA.
End QbGp.
Module QbGq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QbEq QEr QbEr QZE Qv3 Qta QFE Qk2 Qav QBx Qf9 Q8x QIq.
Open Scope N_scope.
  Definition handled5(f:funname):bool:=YfUg f||bool_decide(f=strlit "buffer_read") ||bool_decide(f=strlit "u256_to_be32").
Definition Yfbz(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isWB f&&negb(handled5 f) |_=>false end.
Definition Yfc0:=filter(fun it=>negb(handled5(fst it)))YfUb.
Fixpoint hc_grow5(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow5 n(bad++map fst(filter(fun it=>negb(YfUa(fst it)bad) &&existsb(fun g=>YfUa g bad)(snd it))Yfc0))end.
Definition Yfc1:=Eval vm_compute in hc_grow5 40(filter(fun f=>isWB f&&negb(handled5 f))(map fst(functions guestAst))).
Definition Yfc2 f:=negb(YfUa f Yfc1).
Definition closed5m:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Local Example b5m_ok:forallb(fun r=>chkA isWB wreqB nalts(fun g=>memb g nSB)statT[] [] [] [] (bodyof r))closed5m=true/\ forallb(fcheckA isWB wreqB nalts(fun g=>memb g nSB)statT)nSB=true/\ forallb(fun r=>root_keeps(bodyof r) &&Yqy r&&excludes_site Yfbz Yfc2(bodyof r))closed5m=true/\ forallb(YaD Yfbz Yfc2)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wreqB_handled f a:handled5 f=true ->YfUY f=false ->wreqB f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,YfUg in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Lemma Yfc3 {F}(s:state 64 F)g args vs:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->extra.OPT_MMAP(eval s)args=Some vs ->extra.OPT_MMAP(eval s)(map g args)=Some vs.
Proof.
intros Same;revert vs;induction args as[|a r IH];intros vs E;[exact E|].
cbn[map extra.OPT_MMAP]in E|-*.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[vr|]eqn:Er;[|discriminate E].
rewrite(Same a va Ea),(IH vr eq_refl);exact E.
Qed.
Lemma entry_same {F}(s:state 64 F)g f args bd ls rt:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->QJ.entry_call s f args bd ls rt ->QJ.entry_call s f(map g args)bd ls rt.
Proof. intros Same(vs&Av&L&Ck);exists vs;split;[exact(Yfc3 s g args vs Same Av)|split;[exact L|exact Ck]]. Qed.
Local Opaque Yi guestAst evaluate dispatcher.
End QbGq.
Module QbGr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qr8 QEr QbEr QZE QFE Qk2 Q2J QBx.
Open Scope N_scope.
Import QbGa Q6D QadA QKJ Qca QbEx.
Import asm.
Theorem Yfc4 {F}(en:state 64 F)(o sz c:word 64):code en=Yi ->FLOOKUP(locals en)(strlit "out")=Some(ValWord o) ->FLOOKUP(locals en)(strlit "size")=Some(ValWord sz) ->w2n sz+32<dimword 64 ->Yl1 c scratchStart o(w2n sz) ->YfJ(Yh guestFn_buffer_read)en c.
Proof.
intros Ce Lo Ls Fit(Room&Gap);rewrite brB_eq.
pose proof ProofBatch0084.QbEr.scratch_room2 as Cl.
apply(YfJl brW brB en c).
- intros b0 e0 de dv s dst v A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;cbv[brB brI1 brI2 brA1 brMc brMz Qca.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 de dv s dst A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;cbv[brB brI1 brI2 brA1 brMc brMz Qca.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(br_act en _ _ _ _ A)as R.
pose proof(YN _ _ Ce _ _(Yk1 _ _ _ _ _ _ _ A))as Cs.
pose proof(YfUu(strlit "out")en p s ltac:(vm_compute;reflexivity)R)as Los;rewrite Lo in Los.
pose proof(YfUu(strlit "size")en p s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I.
assert(Nd:YfUs p=true)by(destruct p;cbn[YJ]in Here;try contradiction;reflexivity).
destruct(br_inv en sz p s Ls R Nd)as(av&La&Lav).
cbv[brB brI1 brI2 brA1 brMc brMz Qca.subs app]in I.
repeat(destruct I as[<-|I];[cbn[YJ]in Here;try contradiction|]);[| |destruct I];destruct Here as[<- <-].
+destruct(ProofBatch0084.QbEr.helper_decls)as(_&_&Dc).
destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "out"))Cs En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Los in Eb;injection Eb as<-.
destruct(YdG s _ _ _ ls rt _ _ _ 2%nat(strlit "n")(Var Local(strlit "avail"))Cs En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;rewrite La in El;injection El as<-.
refine(YdN5 _ o(w2n av)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
+destruct(ProofBatch0084.QbEr.helper_decls)as(_&Dz&_).
assert(Ea:eval s(Op asm.Add[Var Local(strlit "out");Var Local(strlit "avail")])=Some(ValWord(o+av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Los,La;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
assert(Es:eval s(Op asm.Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Lss,La;cbn;reflexivity. }
destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
rewrite Ea in Eb;injection Eb as<-.
destruct(YdG s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ Cs En Dz eq_refl eq_refl)as(len&_&El&Hl).
rewrite Es in El;injection El as<-.
assert(Sub:w2n(sz-av)%w=w2n sz-w2n av)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Lav]).
assert(Add:w2n(o+av)%w=w2n o+w2n av)by(apply wadd;lia).
refine(YdAh _(o+av)%w(w2n(sz-av)%w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|rewrite Sub;lia|rewrite Sub,Add;lia|rewrite Sub,Add;lia].
Qed.
  Theorem Yfc5 {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args bd ls rt ->forall n d o sz,nth_error args 3=Some n ->nth_error args 4=Some d ->eval s n=Some(ValWord sz) ->eval s d=Some(ValWord o) ->Yl1 c scratchStart o(w2n sz) ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En n d o sz Nn Nd En' Ed Room.
destruct(YdG s _ args bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
destruct(YdG s _ args _ ls rt _ _ _ 3%nat(strlit "size")n C En br_decl eq_refl Nn)as(q&_&Eq&Hq).
rewrite En' in Eq;injection Eq as<-.
pose proof ProofBatch0084.QbEr.scratch_room2 as R2.
exact(Yfc4(set_locals ls(dec_clock s))o sz c(C:code(set_locals ls(dec_clock s))=Yi)Hp Hq ltac:(destruct Room;lia)Room).
Qed.
Lemma Yfc6 {F}(s:state 64 F)args bd ls rt rs c:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args bd ls rt ->wreq1(strlit "buffer_read")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Yl1 c scratchStart a n) ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YfUw args rs W)as(b&l&st&n&d&w& -> &Cv& ->).
destruct(YdG s _ _ bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl eq_refl)as(o&_&Eo&_).
exact(Yfc5 s _ bd ls rt c C En n d o w eq_refl eq_refl(YdhW s n w Cv)Eo(Rg d(w2n w)o(or_introl eq_refl)Eo)).
Qed.
End QbGr.
Module QbGs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qrv QEr QbEr QZE QFE Qk2 Q2J Qayq Qav Qf9.
Open Scope N_scope.
Import QbGa QJV QKJ QIq QbGp.
Definition serial_names:=List.map strlit["st_be64";"st_be32";"bswap64"].
Definition Yfc7 f:=memb f serial_names.
Definition Yfc8 f:=[(sbspec f,[]:list(nat*(N*N)))].
Definition Yfc9 f x n:=chkA sbW sbreq Yfc8 Yfc7[] [] [(strlit x,n)] [] [] (bodyof(strlit f)) &&excludes_site sb_mark Yfc7(bodyof(strlit f)).
Example serial_ok:forallb(fcheckA sbW sbreq Yfc8 Yfc7[])serial_names=true/\ forallb(YaD sb_mark Yfc7)(functions guestAst)=true/\ Yfc9 "st_be64" "p" 8=true/\Yfc9 "st_be32" "p" 4=true/\ Yfc9 "u256_to_be32" "out" 32=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfcA {F}(en:state 64 F) (rb:prog 64)x n p c:code en=Yi ->chkA sbW sbreq Yfc8 Yfc7[] [] [(strlit x,n)] [] []rb=true ->excludes_site sb_mark Yfc7 rb=true ->Ya en(strlit x)p ->Yl1 c scratchStart p n ->YfJ rb en c.
Proof.
intros Ce Root X Hp Room.
pose proof(proj1 serial_ok)as Fl;pose proof(proj1(proj2 serial_ok))as Cl.
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HA:forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart).
{ intros y sh args tl u R;exfalso;pose proof(YaR sb_mark Yfc7 Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached rb en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[(strlit x,n)]en).
{ intros y k v[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(Fall:forall g,Yfc7 g=true ->fcheckA sbW sbreq Yfc8 Yfc7[]g=true).
{ intros g I;rewrite forallb_forall in Fl;exact(Fl g(YsY _ _ I)). }
apply(YfJl sbW rb en c).
- intros b e de dv s dst v A D V.
destruct(Ykr de)as[k|]eqn:K.
+exfalso;pose proof(YaR sb_mark Yfc7 Cl _ _ _ _ Ce X(Yk1 _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+destruct(sep_actA_store c sbW sbreq Yfc8 Yfc7[]scratchStart _ en[] [(strlit x,n)]Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst v A K D V)as(Fit& [Under|Over]);[apply Y1M;exact Under|apply YeLJ;lia].
- intros b e de dv s dst A D E.
destruct(sep_actA_byte c sbW sbreq Yfc8 Yfc7[]scratchStart _ en[] [(strlit x,n)]Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst A D)as(_& [Under|Over]);[subst c;pose proof(YeOk dst);lia|exact(YeLK c dst Over E)].
- intros b e q s g args bd ls rt _ _ W;discriminate W.
Qed.
End QbGs.
Module QbGt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qrv QbEq Qr8 QEr QbEr QzE QZE QFE QG0 Qk2 Q2J Qayq Qav QBx Qf9.
Open Scope N_scope.
Import QbGa QJV QbGd QbGi QbGe QKJ QIq QbGp QbGq QbGr QbGs QbGo Q8x.
Lemma YfcB f a:handled5 f=true ->YfUY f=false ->wreq3 f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,YfUg in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Theorem YfcC {F}(caller:state 64 F)r args ls rt ev c:In r Yfbu ->code caller=Yi ->QJ.entry_call caller r args(bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->YfJ(bodyof r)en c.
Proof.
intros Ir C Entry Ev Fr Below en HAall.
destruct QbGq.b5m_ok as(_&_&Rk&Cl).
pose proof(proj1(forallb_forall _ _)(proj1 bn_check)r Ir)as Root;cbv beta in Root.
pose proof(proj1(forallb_forall _ _)Rk r Ir)as Kp;cbv beta in Kp.
apply andb_true_iff in Kp as(Kp&X);apply andb_true_iff in Kp as(Keep&Port).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof r)en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[]en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
destruct QbGs.serial_ok as(_&_&S64&S32&U256).
apply(YfJl isW3(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Ykr de)as[k|]eqn:K.
+exact(YeR9 caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev(Yk1 _ _ _ _ _ _ _ A)Fr Out K D V).
+pose proof(sep_actA_store c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs Yfbx b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit& [Under|Over]);[apply Y1M;exact Under|apply YeLJ;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actA_byte c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs Yfbx b0 e0 de dv s dst A D)as Le.
destruct Le as(_& [Under|Over]);[subst c;pose proof(YeOk dst);lia|exact(YeLK c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YN _ _ Ce _ _(Yk1 _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs Yfbx b0 e0 p s f args' A Here Wf)as(ie&rs&Ii&Wq&Rg&Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(YfUY f)eqn:Ez.
+apply orb_true_iff in Ez as[Cg|Hh].
*apply bool_decide_spec in Cg;subst f.
pose proof(YEF caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(Yk1 _ _ _ _ _ _ _ A))as Evs.
exact(YfUZ s args' bd ls' rt' ev c Cs Evs En Fr Out).
*exact(YeRI s f args' bd ls' rt' Cs Hh En c).
+destruct(handled5 f)eqn:Hf.
2:{ exfalso;pose proof(YaR Yfbz Yfc2 Cl _ _ _ _ Ce X(Yk1 _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Yfbz]in M;unfold isWB in M;rewrite Wf,Hf in M;discriminate M. }
rewrite(YfcB f _ Hf Ez)in Wq.
set(a2:=map(csub ie)args')in*;clearbody a2.
pose proof Hf as Hf';unfold handled5,YfUg in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(YfbV s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(YfbS s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfUe a2 rs Wq)as(d&v& -> & ->).
destruct(YdG s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0084.QbEr.helper_decls)eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfc9 in S64;apply andb_true_iff in S64 as(Rt&Xs).
exact(YfcA(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw(Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfUf a2 rs Wq)as(d&v& -> & ->).
destruct(YdG s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0084.QbEr.sb32_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfc9 in S32;apply andb_true_iff in S32 as(Rt&Xs).
exact(YfcA(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw(Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(Yfc6 s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(Yfbd a2 rs Wq)as(a0&d& -> & ->).
destruct(YdG s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 QbGi.u256_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfc9 in U256;apply andb_true_iff in U256 as(Rt&Xs).
exact(YfcA(set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Rg d 32 w(or_introl eq_refl)Ew)).
Qed.
End QbGt.
Module QbGu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QbEq QEr QZE QEO QFE Qk2 QBx Qf9.
Open Scope N_scope.
Import QKJ Qca.
Definition Y1R:=strlit "pre_p256verify".
Definition YfcD f:=isW1 f||bool_decide(f=strlit "digits_divmod").
Definition YfcE(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=if bool_decide(f=strlit "digits_divmod") ||YfUY f then Some[]else if bool_decide(f=strlit "memzero")then wreq1 f args else None.
Definition YfcF:renv:=[(strlit "u256_ws",640)].
Definition YfcG:=Eval vm_compute in filter(fun f=>negb(YfcD f))(rootS Y1R).
Definition YfcH:=Eval vm_compute in iter 16(rootS Y1R) [].
Definition YfcI:=tlook YfcH.
Definition YfcJ f:=memb f YfcG.
Definition YfcK(_:funname):list(nat*(N*N)):=[].
Example p256_checks:chkI YfcD YfcE YfcI YfcJ YfcF YfcK[] [] [] [] (Qf9.bodyof Y1R)=true/\ forallb(fcheckI YfcD YfcE YfcI YfcJ YfcF YfcK)YfcG=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfcL f:YfcJ f=true ->fcheckI YfcD YfcE YfcI YfcJ YfcF YfcK f=true.
Proof. intro M;pose proof(proj2 p256_checks)as A;rewrite forallb_forall in A;exact(A f(YsY f _ M)). Qed.
End QbGu.
Module QbGv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qf2 QaV SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QQ QFE Qk2 Qf9.
Open Scope N_scope.
Import QzX QKJ QbX QDd QOP QzW QOM QgJ.
Local Opaque Yi guestAst evaluate.
Local Example digit_facts:sget(Qk2.params(strlit "digits_divmod")) (strlit "u")=Some One/\ YeU(strlit "digits_divmod")=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfcM {F} root(start s:state 64 F)args bd ls rt ws c:In root closed2 ->mapped s ->QJ.entry_call s(strlit "digits_divmod")args bd ls rt ->reached(Qf9.bodyof root)start bd(set_locals ls(dec_clock s)) ->code start=Yi ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->YpO c s bd ls.
Proof.
intros Ir M En At C Ws Fit res last Run Kind.
pose proof(proj1 M)as Cs.
destruct res as[[| | | |ret|tag payload|event]|];cbn[Yah]in Kind;try contradiction.
2:{ subst tag;exfalso;exact(YjH(bd,set_locals ls(dec_clock s))Cs(YsZ _ _ _ _ _ _ Cs En(proj2 digit_facts))_ _ Run payload eq_refl). }
destruct QOM.YePC as(ps&Lk).
pose proof(QgJ.lookup_body s _ _ _ _ _ _ _ _ Cs En Lk)as Body;rewrite Body in At,Run.
destruct(QzW.YdyE root start _ Ir C At)as(k&Ks&Hm&Nz).
assert(K16:w2n k<=16)by(destruct Ks as[->|[->|[->| ->]]];vm_compute;discriminate).
destruct(QzW.entry_sok _ _ _ _ _ _ Cs En _ _(proj1 digit_facts))as(vu&U&Sh);destruct(YfI vu Sh)as(up& ->).
exact(Ydxy(set_locals ls(dec_clock s))last ws k up c ret M U Ws Hm K16 Nz ltac:(pose proof(w2n_lt c);lia)ltac:(lia)Run).
Qed.
End QbGv.
Module QbGw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbI QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qac Qaf.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw Qag CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QbI QcI Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qrv QbEq QEr QbEr QZE Qv3 QQ Qta QFE QG0 Qk2 Qayq Qf9.
Open Scope N_scope.
Import QbGa QbGb QJV QbGe QzX QKJ QbGu QbGv QDd.
Local Opaque Yi guestAst evaluate.
Local Lemma YfcN:In Y1R closed2.
Proof. right;left;reflexivity. Qed.
Theorem YfcO {F}(caller:state 64 F)args ls rt ev c ws:mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->w2n c<=scratchStart ->QJ.entry_call caller Y1R args(bodyof Y1R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof Y1R)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->YpO c caller(bodyof Y1R)ls.
Proof.
intros M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:Yqy Y1R=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof Y1R)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(Ydy1 Y1R YfcN)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(Yaf _ _(YIS _ _ I)_ _ _ _ Ce(K _ I)R));exact Ws. }
assert(HG:forall p s,reached(bodyof Y1R)en p s ->sepG c scratchStart YfcF s).
{ intros p s R g k v[E|[]]V;injection E as<- <-;rewrite(Keep _ _ R)in V;injection V as<-;unfold Yl1;lia. }
assert(Ro:sepH c scratchStart[]en)by(intros g k p[]).
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YeR3 YfcD(bodyof Y1R)en c Ce(checked_callee _ _ _ _ _ _ C Entry) (YeR7 _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Ykr de)as[k|]eqn:K end.
*exact(YeR9 caller s Y1R args(bodyof Y1R)ls rt _ _ k dst v ev c C Port Entry Ev(Yk1 _ _ _ _ _ _ _ A)Fr Out K D V).
*destruct(sep_actI_store c YfcD YfcE YfcI YfcJ YfcF YfcK scratchStart(bodyof Y1R)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)YfcL b0 e0 _ _ s dst v A K D V)as(FitD& [Under|Over]);[apply Y1M;exact Under|apply YeLJ;lia].
+intros dst D;destruct(sep_actI_byte c YfcD YfcE YfcI YfcJ YfcF YfcK scratchStart(bodyof Y1R)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)YfcL b0 e0 _ _ s dst A D)as(_& [Under|Over]);[intro E;subst c;pose proof(YeOk dst);lia|exact(YeLK c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(Yk1 _ _ _ _ _ _ _ A)as R.
pose proof(YN _ _ Ce _ _ R)as Cs.
destruct(YfUY f)eqn:Ez.
{ assert(Writes:YfJ bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YEF caller Y1R args(bodyof Y1R)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YfUZ s actual bd als art ev c Cs Evs En Fr Out).
- exact(YeRI s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(Yh0 bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(YfcM Y1R en s actual bd als art ws c YfcN(path_mapped _ en _ _ M R)En _ Ce(Keep _ _ R)Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c YfcD YfcE YfcI YfcJ YfcF YfcK scratchStart(bodyof Y1R)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)YfcL b0 e0 p s f actual A Here Wf)as(rs&Req&Range).
unfold YfcE in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(bool_decide(f=strlit "memzero"))eqn:Zero;[|discriminate Req].
apply bool_decide_spec in Zero;subst f.
pose proof(YfbV s actual bd als art rs c Cs En Req Range)as Writes.
intros r t Eval _;exact(Yh0 bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbGw.
Module QbGx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QbEq QEr QZE QEO QFE Qk2 QBx Qf9.
Open Scope N_scope.
Import QKJ Qca.
Definition Y0E:=strlit "pre_ecrecover".
Definition YfcP f:=isW1 f||bool_decide(f=strlit "digits_divmod").
Definition YfcQ(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=if bool_decide(f=strlit "digits_divmod") ||YfUY f then Some[]else if bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "buffer_read") ||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "keccak256")then wreq1 f args else None.
Definition YfcR:renv:=[(strlit "u256_ws",640)].
Definition YfcS:=Eval vm_compute in filter(fun f=>negb(YfcP f))(rootS Y0E).
Definition YfcT:=Eval vm_compute in iter 16(rootS Y0E) [].
Definition YfcU:=tlook YfcT.
Definition YfcV f:=memb f YfcS.
Definition YfcW(_:funname):list(nat*(N*N)):=[].
Example recovery_checks:chkI YfcP YfcQ YfcU YfcV YfcR YfcW[] [] [] [] (Qf9.bodyof Y0E)=true/\ forallb(fcheckI YfcP YfcQ YfcU YfcV YfcR YfcW)YfcS=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfcX f:YfcV f=true ->fcheckI YfcP YfcQ YfcU YfcV YfcR YfcW f=true.
Proof. intro M;pose proof(proj2 recovery_checks)as A;rewrite forallb_forall in A;exact(A f(YsY f _ M)). Qed.
End QbGx.
Module QbGy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QbEq QEr QZE QFE Qk2 QBx.
Open Scope N_scope.
  Fixpoint hc_growE(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_growE n(bad++map fst(filter(fun it=>negb(YfUa(fst it)bad) &&existsb(fun g=>YfUa g bad)(snd it))YfUb))end.
Lemma YfcY args rs:wreq1(strlit "keccak256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq1;rewrite !(proj2(bool_decide_spec _)eq_refl).
assert(B:forall g,In g[strlit "memzero";strlit "memcpy";strlit "st_be64";strlit "st_be32";strlit "u256_to_be32";strlit "buffer_read"] ->bool_decide(strlit "keccak256"=g)=false)by(intros g I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I).
rewrite !B by(cbn;tauto).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Local Opaque Yi guestAst evaluate dispatcher.
End QbGy.
Module QbGz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qf2 QaV SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QgF Qfe QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qr8 QEr QbEr QZE QFE Qk2 QBx.
Open Scope N_scope.
Import QbGa QzX QKJ Qan QcB QbBt QDB QgF Qfe QbGy.
Local Opaque evaluate Yi guestAst.
Theorem YfcZ {F}(s:state 64 F)args bd ls rt c rs:code s=Yi ->Yb5 s YcZ YcY YG ->w2n YG<=w2n c ->QJ.entry_call s(strlit "keccak256")args bd ls rt ->wreq1(strlit "keccak256")args=Some rs -> (forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Yl1 c scratchStart a n) ->YpO c s bd ls.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Front Enter Req Range r t Run Flow.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yah]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(YjH(bd,set_locals ls(dec_clock s))C(YsZ _ _ _ _ _ _ C Enter ltac:(vm_compute;reflexivity))_ _ Run payload eq_refl). }
destruct(YfcY args rs Req)as(src&len&dst& -> & ->).
destruct(YdG s _[src;len;dst]bd ls rt _ _ _ 2%nat(strlit "out")dst C Enter ProofBatch0082.QbBt.observed_keccak_decl eq_refl eq_refl)as(out& -> &Eout&Out).
destruct(YdG s _[src;len;dst]_ ls rt _ _ _ 1%nat(strlit "n")len C Enter ProofBatch0082.QbBt.observed_keccak_decl eq_refl eq_refl)as(n&_&_&Len).
destruct(Range dst 32 out(or_introl eq_refl)Eout)as(Fit&Gap).
pose proof(w2n_lt c)as Limit;pose proof ProofBatch0084.QbEr.scratch_room2 as Hd.
refine(Ybnf(set_locals ls(dec_clock s))t YcZ YcY out(w2n n)ret C St Pad Out _(w2n_lt n)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run(Yjx c(memory s c))_ _).
- rewrite n2w_w2n;exact Len.
- unfold YzR,YiR,Yok;cbn[Yjx cells];destruct Gap;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QbGz.
Module QbH0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbI QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qac Qaf.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw Qag CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QbI QcI Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qrv QbEq Qr8 QEr QbEr QZE Qv3 QQ Qta QFE QG0 Qk2 Qayq Qf9.
Open Scope N_scope.
Import QbGa QbGb QJV QbGd QbGi QbGe QzX QKJ Qan QbGx QbGz QcB QmQ QbBt QbGs QbGr QbGv QDd.
Local Opaque Yi guestAst evaluate.
Local Lemma recovery_member:In Y0E closed2.
Proof. left;reflexivity. Qed.
Theorem Yfca {F}(caller:state 64 F)args ls rt ev c ws:Yb5 caller YcZ YcY YG ->w2n YG<=w2n c ->mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->w2n c<=scratchStart ->QJ.entry_call caller Y0E args(bodyof Y0E)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof Y0E)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->YpO c caller(bodyof Y0E)ls.
Proof.
intros Layout Front M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:Yqy Y0E=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof Y0E)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(Ydy1 Y0E recovery_member)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(Yaf _ _(YIS _ _ I)_ _ _ _ Ce(K _ I)R));exact Ws. }
assert(HG:forall p s,reached(bodyof Y0E)en p s ->sepG c scratchStart YfcR s).
{ intros p s R g k v[E|[]]V;injection E as<- <-;rewrite(Keep _ _ R)in V;injection V as<-;unfold Yl1;lia. }
assert(Ro:sepH c scratchStart[]en)by(intros g k p[]).
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YeR3 YfcP(bodyof Y0E)en c Ce(checked_callee _ _ _ _ _ _ C Entry) (YeR7 _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Ykr de)as[k|]eqn:K end.
*exact(YeR9 caller s Y0E args(bodyof Y0E)ls rt _ _ k dst v ev c C Port Entry Ev(Yk1 _ _ _ _ _ _ _ A)Fr Out K D V).
*destruct(sep_actI_store c YfcP YfcQ YfcU YfcV YfcR YfcW scratchStart(bodyof Y0E)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)YfcX b0 e0 _ _ s dst v A K D V)as(FitD& [Under|Over]);[apply Y1M;exact Under|apply YeLJ;lia].
+intros dst D;destruct(sep_actI_byte c YfcP YfcQ YfcU YfcV YfcR YfcW scratchStart(bodyof Y0E)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)YfcX b0 e0 _ _ s dst A D)as(_& [Under|Over]);[intro E;subst c;pose proof(YeOk dst);lia|exact(YeLK c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(Yk1 _ _ _ _ _ _ _ A)as R.
pose proof(YN _ _ Ce _ _ R)as Cs.
destruct(YfUY f)eqn:Ez.
{ assert(Writes:YfJ bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YEF caller Y0E args(bodyof Y0E)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YfUZ s actual bd als art ev c Cs Evs En Fr Out).
- exact(YeRI s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(Yh0 bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(YfcM Y0E en s actual bd als art ws c recovery_member(path_mapped _ en _ _ M R)En _ Ce(Keep _ _ R)Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c YfcP YfcQ YfcU YfcV YfcR YfcW scratchStart(bodyof Y0E)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)YfcX b0 e0 p s f actual A Here Wf)as(rs&Req&Range).
unfold YfcQ in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(_||_)%bool eqn:Cases in Req;[|discriminate Req].
repeat rewrite orb_true_iff in Cases.
destruct Cases as[NonHash|Hash].
2:{ apply bool_decide_spec in Hash;subst f.
refine(YfcZ s actual bd als art c rs Cs _ Front En Req Range).
pose proof(proj1(forallb_forall _ _)ProofBatch0082.QbBt.signature_keccak_keys Y0E recovery_member)as Keeps.
apply andb_true_iff in Keeps as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Sc&Pc).
unfold Yb5;rewrite(proj2(Yaf _ _ Sc _ en _ _ Ce Ks R)), (proj2(Yaf _ _ Pc _ en _ _ Ce Kp R));exact Layout. }
assert(Writes:YfJ bd(set_locals als(dec_clock s))c).
{ destruct NonHash as[[[Zero|Copy]|Read]|Serial].
- apply bool_decide_spec in Zero;subst f;exact(YfbV s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Copy;subst f;exact(YfbS s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Read;subst f;exact(Yfc6 s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Serial;subst f.
destruct(Yfbd actual rs Req)as(a0&d& -> & ->).
destruct(YdG s _[a0;d]bd als art _ _ _ 1%nat(strlit "out")d Cs En QbGi.u256_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
destruct QbGs.serial_ok as(_&_&_&_&U256).
unfold Yfc9 in U256;apply andb_true_iff in U256 as(Rt&Xs).
exact(YfcA(set_locals als(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Range d 32 w(or_introl eq_refl)Ew)). }
intros r t Eval _;exact(Yh0 bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbH0.
Module QbH1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QzE QZE QFE Qk2 Qf9.
Open Scope N_scope.
Import QIq Q8x.
Definition Yfcb:=List.map strlit["pre_alt_bn128_pairing_check"].
Definition Yfcc:=Eval vm_compute in flat_map rootSB Yfcb.
Definition Yfcd:=Eval vm_compute in iter3 16 Yfcc[].
Definition Yfce(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook Yfcd f.
Definition pair_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(Yfce f,[])].
Definition pair_in f:=memb f Yfcc.
Example pair_check:forallb(fun r=>chkA isWB wreqB pair_contract pair_in[] [] [] [] [] (bodyof r))Yfcb=true/\ forallb(fcheckA isWB wreqB pair_contract pair_in[])Yfcc=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfcf f:pair_in f=true ->fcheckA isWB wreqB pair_contract pair_in[]f=true.
Proof. intro M;pose proof(proj2 pair_check)as A;rewrite forallb_forall in A;exact(A f(YsY f _ M)). Qed.
End QbH1.
Module QbH2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaf.
Import RunInvCont.
Import SiteEm QiZ Qeh PlacedSites HandlerFam3 Qvw CoreSites2 QwE SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qa1 QeS QcI QoD Qc0 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qr8 QEr QbEr QZE QFE Qk2 Q2J Q9l Qf9.
Import Q8x QFt LinRel Qca QeS Qjy SiteTracker QJ1 QbEy QbEx Qa1 Qc0 Qgh QoD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yfcg {F} k sh f args q(s t:state 64 F)r:evaluate(DecCall k sh f args q,s)=(r,t) -> (r=None \/r=Some Continue \/exists v,r=Some(Return v)) ->exists val u last,evaluate(q,set_var k val(set_locals(locals s)u))=(r,last) /\t=set_locals(res_var(locals last)(k,FLOOKUP(locals s)k))last.
Proof.
intros E Nr;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D].
destruct(clock s=?0)eqn:C;[injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r0|]z]eqn:Run;[destruct r0|];try solve[injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- _;destruct Nr as[D|[D|(v' &D)]];discriminate D].
destruct(evaluate(q,_))as[r' last]eqn:Body;injection E as<- <-.
exists v,z,last;split;[exact Body|reflexivity].
Qed.
Definition pdB:prog 64:=Seq(Assign Local(strlit "i")(Op asm.Sub[kv "i";panLang.Const(n2w 1)])) (DecCall(strlit "z")One(strlit "is_zero_bytes")[Op asm.Add[kv "a";Panop Mul[kv "i";panLang.Const(n2w 32)]];panLang.Const(n2w 32)] (If(Cmp asm.Equal(kv "z")(panLang.Const(n2w 0)))(panLang.Return(kv "i"))panLang.Skip)).
Definition pdW:prog 64:=While(Cmp asm.Lower(panLang.Const(n2w 0))(kv "i"))pdB.
Definition pdBody:prog 64:=Dec(strlit "i")One(kv "n")(Seq pdW(panLang.Return(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)]))).
Lemma pd_eq:Yh guestFn_fq_poly_deg=pdBody.
Proof. reflexivity. Qed.
Lemma pdB_run {F}(s u:state 64 F)r iw:evaluate(pdB,s)=(r,u) ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) -> (r=None/\FLOOKUP(locals u)(strlit "i")=Some(ValWord(iw-n2w 1)%w)) \/r=Some(Return(ValWord(iw-n2w 1)%w)) \/ (r<>None/\r<>Some Continue/\forall v,r<>Some(Return v)).
Proof.
intros E Li;unfold pdB in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(Assign _ _ _,s))as[[r1|]m]eqn:Ea.
- injection E as<- <-;right;right.
rewrite evaluate_eqn in Ea;cbn[evaluate_body]in Ea.
destruct(eval s _);[destruct(is_valid_value _ _ _ _);[discriminate Ea|]|];injection Ea as<- _; (split;[discriminate|split;[discriminate|intros v9 D;discriminate D]]).
- destruct(YF2 _ _ _ _ Ea)as(v1&Ev1& ->).
unfold kv in Ev1;cbn[eval extra.OPT_MMAP]in Ev1;rewrite Li in Ev1;cbn in Ev1;injection Ev1 as<-.
set(m:=set_var(strlit "i")(ValWord(iw-n2w 1)%w)s)in E.
assert(Lm:FLOOKUP(locals m)(strlit "i")=Some(ValWord(iw-n2w 1)%w))by exact(Ypo _ _ _).
destruct r as[[| | | |v|tag exn|ev']|];try(right;right;split;[discriminate|split;[discriminate|intros v' D;discriminate D]];fail).
+exfalso;destruct(Yfcg _ _ _ _ _ _ _ _ E(or_intror(or_introl eq_refl)))as(val&u0&last&Eq&_).
destruct(YeQh _ _ _ _ _ _ Eq)as[(w&_&Eb)|(Q&_)];[|discriminate Q].
destruct(negb _);rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;[destruct(eval _ _);[destruct(_<=?_)|]|];discriminate Eb.
+right;left;destruct(Yfcg _ _ _ _ _ _ _ _ E(or_intror(or_intror(ex_intro _ v eq_refl))))as(val&u0&last&Eq&_).
destruct(YeQh _ _ _ _ _ _ Eq)as[(w&_&Eb)|(Q&_)];[|discriminate Q].
destruct(negb _).
*assert(Ei:eval(set_var(strlit "z")val(set_locals(locals m)u0))(kv "i")=Some(ValWord(iw-n2w 1)%w)).
{ unfold kv;cbn[eval];rewrite YuO by discriminate;exact Lm. }
destruct(YmR _ _ _ _ _ Ei Eb)as(-> &_);reflexivity.
*rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;discriminate Eb.
+left;destruct(Yfcg _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val&u0&last&Eq& ->).
destruct(YeQh _ _ _ _ _ _ Eq)as[(w&_&Eb)|(Q&_)];[|discriminate Q].
destruct(negb _).
*exfalso;rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;destruct(eval _ _);[destruct(_<=?_)|];discriminate Eb.
*rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;injection Eb as<-.
split;[reflexivity|cbn[set_locals locals];rewrite YcMM;destruct(decide _)as[Q|_];[discriminate Q|]].
rewrite YuO by discriminate;exact Lm.
Qed.
Lemma pdW_ret {F}(nw:word 64):forall(s t:state 64 F)iw r,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None/\forall v,r<>Some(Return v)).
Proof.
assert(G:forall k(s t:state 64 F)iw r,clock s=k ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None/\forall v,r<>Some(Return v))).
{ intro k;induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s t iw r Ck Li Bi E.
destruct(while_step _ _ _ _ _ E)as[(w&Gv&W0& -> &_)|[(w&Gv&Nz&Cl&r1&u1&B&Rest)|(Nn&Nr)]];[left;reflexivity| |right;right;exact(conj Nn Nr)].
unfold kv in Gv;cbn[eval]in Gv;rewrite Li in Gv;cbn in Gv;injection Gv as Gv.
pose proof(YdOL asm.Lower(n2w 0)iw w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;change(w2n(n2w 0:word 64))with 0 in Tr.
assert(Sub:w2n(iw-n2w 1)%w=w2n iw-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia]).
destruct(pdB_run(dec_clock s)u1 r1 iw B Li)as[(-> &Lu)|[->|(N1&N2&N3)]].
- destruct Rest as[(_&E1)|[(Rb&_)|(N1&_)]];[|discriminate Rb|exfalso;exact(N1 eq_refl)].
assert(Lt:clock u1<k).
{ pose proof(panSem.evaluate_clock _ _ _ _ B)as Cb;change(clock(dec_clock s))with(clock s-1)in Cb;lia. }
exact(IH(clock u1)Lt u1 t _ r eq_refl Lu ltac:(lia)E1).
- destruct Rest as[([Q|Q] &_)|[(Rb&_)|(_&_&_&Rr&_)]];try discriminate Q;[discriminate Rb|].
right;left;exists(iw-n2w 1)%w;split;[exact Rr|lia].
- destruct Rest as[([Q|Q] &_)|[(_& -> &_)|(_&_&_&Rr&_)]].
+exfalso;exact(N1 Q).
+exfalso;exact(N2 Q).
+left;reflexivity.
+right;right;subst r;split;[exact N1|exact N3]. }
intros s t iw r;exact(G(clock s)s t iw r eq_refl).
Qed.
  Theorem Yfch {F}(en t:state 64 F)nw v:FLOOKUP(locals en)(strlit "n")=Some(ValWord nw) ->evaluate(Yh guestFn_fq_poly_deg,en)=(Some(Return v),t) ->exists w,v=ValWord w/\(w2n w<w2n nw \/w=(n2w 0-n2w 1)%w).
Proof.
intros Ln E;rewrite pd_eq in E;unfold pdBody in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0&u1&V0&E1&_);unfold kv in V0;cbn[eval]in V0;rewrite Ln in V0;injection V0 as<-.
destruct(YNu _ _ _ _ _ E1)as[El|(m&El&Er)].
- destruct(pdW_ret nw _ _ nw _(Ypo _ _ _)(N.le_refl _)El)as[Q|[(w&Q&Bw)|(_&N)]];[discriminate Q| |exfalso;exact(N v eq_refl)].
injection Q as ->;exists w;split;[reflexivity|left;exact Bw].
- assert(Ev:eval m(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)])=Some(ValWord(n2w 0-n2w 1)%w))by reflexivity.
destruct(YmR _ _ _ _ _ Ev Er)as(-> &_);exists(n2w 0-n2w 1)%w;split;[reflexivity|right;reflexivity].
Qed.
  Definition nost(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>false|_=>true end.
Definition SF:=map strlit["fq_sub";"fq_mul";"u256_add";"mod_sub";"u256_sub";"u256_lt";"u256_add_carry";"mod_half";"u256_is_zero";"modinv_bin";
"fq_inv";"is_zero_bytes";"fq_poly_deg"].
Local Example SF_ok:forallb(fun h=>forallb(fun f=>memb f SF)(callees(bodyof h)))SF=true/\forallb(fun h=>forallb nost(subs(bodyof h)))SF=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfci {F} g(en:state 64 F)c:code en=Yi ->memb g SF=true ->YfJ(bodyof g)en c.
Proof.
intros Code Ig;destruct SF_ok as(Cl&Ns).
assert(Ns':forall h p,In h SF ->In p(subs(bodyof h)) ->nost p=true)by(intros h p Ih Ip;exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Ns h Ih)p Ip)).
assert(Cl':forall h f,In h SF ->In f(callees(bodyof h)) ->In f SF)by(intros h f Ih If;exact(YsY f SF(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Cl h Ih)f If))).
pose proof(YsY g SF Ig)as Ig'.
assert(Scope:forall p(s:state 64 F),reached(bodyof g)en p s ->exists h,In h SF/\In p(subs(bodyof h))).
{ intros p s R;destruct(YdiV(bodyof g)en SF Code(fun f I=>Cl' g f Ig' I)Cl' p s R)as[L|X];[exists g;split;[exact Ig'|exact(lreach_sub _ _ _ _ L)]|exact X]. }
split.
- intros de dv s dst v R;destruct(Scope _ _ R)as(h&Ih&Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
- intros de dv s dst R;destruct(Scope _ _ R)as(h&Ih&Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
Qed.
Lemma Yfcj {F}(s:state 64 F)f args bd ls rt c:code s=Yi ->QJ.entry_call s f args bd ls rt ->memb f SF=true ->YfJ bd(set_locals ls(dec_clock s))c.
Proof. intros C En M;rewrite(entry_body s f args bd ls rt C En);exact(Yfci f(set_locals ls(dec_clock s))c C M). Qed.
Lemma Yfck {F} k f args(s u:state 64 F):evaluate(panLang.Call(Some(Some(Local,k),None))f args,s)=(None,u) ->exists v z,is_valid_value s Local k v=true/\u=set_var k v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z].
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _)eqn:Vv;[injection E as<-;exists v,z;split;[exact Vv|reflexivity]|discriminate E].
Qed.
Lemma Yfcl(v:panSem.v 64):shape_of v=Comb[One;One;One;One] ->length(flatten v)=4%nat.
Proof.
destruct v as[wl|vs|nm vs];cbn;try discriminate;intro Q;injection Q as Q.
destruct vs as[|a[|b[|c[|d[|e r]]]]];cbn in Q;try discriminate Q;injection Q as Qa Qb Qc Qd.
cbn;rewrite !length_app,(YdGI a Qa),(YdGI b Qb),(YdGI c Qc),(YdGI d Qd);reflexivity.
Qed.
Lemma w2n_mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
  Definition c4:shape:=Comb[One;One;One;One].
Definition smAddr:exp 64:=Op asm.Add[kv "a";Panop Mul[Op asm.Add[kv "s";kv "i"];panLang.Const(n2w 32)]].
Definition smWB:prog 64:=Dec(strlit "bi")c4(panLang.Load c4(Op asm.Add[kv "b";Panop Mul[kv "i";panLang.Const(n2w 32)]])) (DecCall(strlit "p")c4(strlit "fq_mul")[kv "q";kv "bi"] (Dec(strlit "ai")c4(panLang.Load c4 smAddr) (Seq(panLang.Call(Some(Some(Local,strlit "ai"),None))(strlit "fq_sub")[kv "ai";kv "p"]) (Seq(panLang.Store smAddr(kv "ai"))(Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 1)])))))).
Definition smW:prog 64:=While(Cmp asm.NotLower(kv "db")(kv "i"))smWB.
Definition smB:prog 64:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq smW(panLang.Return(panLang.Const(n2w 0)))).
Lemma sm_eq:Yh guestFn_fq_poly_submul=smB.
Proof. reflexivity. Qed.
Definition inbody(q:prog 64):bool:=match q with While _ _|panLang.Return _=>false|Dec x _ _ _=>negb(bool_decide(x=strlit "i")) |Seq(While _ _)_=>false|_=>true end.
Definition inai(q:prog 64):bool:=match q with Seq(panLang.Call _ _ _)_|panLang.Call _ _ _|Seq(panLang.Store _ _)_|panLang.Store _ _|Assign _ _ _=>true|_=>false end.
Definition SMI {F}(dbw:word 64)(q:prog 64)(u:state 64 F):= (inbody q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n iw<=w2n dbw) /\ (inai q=true ->forall v,FLOOKUP(locals u)(strlit "ai")=Some v ->shape_of v=c4).
Lemma SMI_tr {F} dbw p q(s u:state 64 F):implb(inbody q)(inbody p)=true ->implb(inai q)(inai p)=true ->FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals s)(strlit "i") ->FLOOKUP(locals u)(strlit "ai")=FLOOKUP(locals s)(strlit "ai") ->SMI dbw p s ->SMI dbw q u.
Proof.
intros B1 B2 Ei Ea(H1&H2);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite Ei;exact(H1 B1).
- intro Q;rewrite Q in B2;cbn in B2;rewrite Ea;exact(H2 B2).
Qed.
Lemma SMI_vac {F} dbw q(u:state 64 F):inbody q=false ->inai q=false ->SMI dbw q u.
Proof. intros B1 B2;split;intro Q;congruence. Qed.
Lemma SMI_wbody {F} dbw q(s:state 64 F)w:eval s(Cmp asm.NotLower(kv "db")(kv "i"))=Some(ValWord w) ->w<>n2w 0 ->FLOOKUP(locals s)(strlit "db")=Some(ValWord dbw) ->inai q=false ->SMI dbw q(dec_clock s).
Proof.
intros Gv Nz Ld Ai;split;[|intro Q;congruence];intros _.
destruct(cmp_words _ _ _ _ _ Gv)as(a&b&La&Lb);rewrite Ld in La;injection La as<-.
rewrite(cmp_eval _ _ _ _ dbw b Ld Lb)in Gv;injection Gv as Gv.
pose proof(YdOL asm.NotLower dbw b w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
exists b;split;[exact Lb|].
destruct(N.le_gt_cases(w2n b)(w2n dbw))as[L|L];[exact L|apply(proj2(WORD_LO dbw b))in L;rewrite L in Tr;discriminate Tr].
Qed.
Lemma SMI_decai {F} dbw p q(s:state 64 F)val:c4=shape_of val ->implb(inbody q)(inbody p)=true ->SMI dbw p s ->SMI dbw q(set_var(strlit "ai")val s).
Proof.
intros Sh B1(H1&_);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite YuO by discriminate;exact(H1 B1).
- intros _;rewrite Ypo;intros v E;injection E as<-;symmetry;exact Sh.
Qed.
Lemma SMI_subret {F} dbw p q(s u:state 64 F)f args:evaluate(panLang.Call(Some(Some(Local,strlit "ai"),None))f args,s)=(None,u) ->implb(inbody q)(inbody p)=true ->implb(inai q)(inai p)=true ->SMI dbw p s ->SMI dbw q u.
Proof.
intros E B1 B2(H1&H2);destruct(Yfck _ _ _ _ _ E)as(v&z&Vv& ->);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite YuO by discriminate;exact(H1 B1).
- intro Q;rewrite Q in B2;cbn in B2;rewrite Ypo;intros v' E';injection E' as<-.
unfold is_valid_value,lookup_kvar in Vv;destruct(FLOOKUP(locals s)(strlit "ai"))as[w|]eqn:La;[|discriminate Vv].
apply bool_decide_spec in Vv;rewrite Vv;exact(H2 B2 w eq_refl).
Qed.
Lemma sm_inv {F}(en:state 64 F)dbw q u:FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->lreach smB en q u ->SMI dbw q u.
Proof.
intros Ld R;induction R as[|p s q u R IH L];[exact(SMI_vac dbw smB en ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))|].
pose proof(YjI(strlit "db")smB en p s ltac:(vm_compute;reflexivity)R)as Lds;rewrite Ld in Lds.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qca.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[refine(SMI_vac dbw _ _ _ _);vm_compute;reflexivity|match goal with Hx:evaluate(panLang.Call(Some(Some _,None))_ _,_)=(None,_) |- _=>refine(SMI_subret dbw _ _ _ _ _ _ Hx _ _ IH);vm_compute;reflexivity end|match goal with Gx:eval _(Cmp asm.NotLower _ _)=Some(ValWord _),Nx:_<>n2w 0|- _=>refine(SMI_wbody dbw _ _ _ Gx Nx Lds _);vm_compute;reflexivity end|match goal with Sx:Comb _=shape_of _|- SMI _ _(set_var(strlit "ai")_ _)=>refine(SMI_decai dbw _ _ _ _ Sx _ IH);vm_compute;reflexivity end|match goal with Hx:evaluate(?pp,_)=(None,_) |- _=>pose proof(YeO(strlit "i")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K1;pose proof(YeO(strlit "ai")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K2;refine(SMI_tr dbw _ _ _ _ _ _ K1 K2 IH);vm_compute;reflexivity end|refine(SMI_tr dbw _ _ _ _ _ _ _ _ IH);[vm_compute;reflexivity|vm_compute;reflexivity|first[reflexivity|rewrite YuO by discriminate;reflexivity]|first[reflexivity|rewrite YuO by discriminate;reflexivity]]].
Qed.
Definition isWsm(f:funname):bool:=bool_decide(f=strlit "fq_mul") ||bool_decide(f=strlit "fq_sub").
Lemma sm_act {F}(en:state 64 F)b0 e0 q u:act isWsm smB en b0 e0 q u ->lreach smB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YK4 _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWsm(Qca.callees smB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Theorem Yfcm {F}(en:state 64 F)(aw sw dbw c:word 64):code en=Yi ->FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->YfJ(Yh guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12 Ra Hc;rewrite sm_eq.
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0.
apply(YfJl isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1&H2).
pose proof(YjI(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(YjI(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qca.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as<- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw&Li&Bi).
cbn[eval]in V;pose proof(Yfcl v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32; [reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply YdI9;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]); [unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|right;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;cbv[smB smW smWB smAddr c4 kv Qca.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(YN _ _ Ce _ _(Yk1 _ _ _ _ _ _ _ A))as Cs.
refine(Yfcj s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)], (Yh guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
  Theorem Yfcn {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "fq_poly_submul")args bd ls rt ->forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra Hc.
destruct(YdG s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p& -> &Ep&Hp).
rewrite Ea in Ep;injection Ep as<-.
destruct(YdG s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3&_&Ep3&Hp3).
rewrite Es in Ep3;injection Ep3 as<-.
destruct(YdG s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4&_&Ep4&Hp4).
rewrite Ed in Ep4;injection Ep4 as<-.
exact(Yfcm(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=Yi)Hp Hp3 Hp4 B12 Ra Hc).
Qed.
End QbH2.
Module QbH3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaf.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QeS QcI Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qr8 QEr QbEr QZE QFE Qk2 Q2J Q9l.
Import Q8x QFt Qca QeS Qjy SiteTracker QbEy QbH2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbGa.
Theorem Yfco {F}(en:state 64 F)(aw sw dbw c:word 64):code en=Yi ->FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->Yl1 c scratchStart aw 416 ->YfJ(Yh guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12(Ra&Gap);rewrite sm_eq.
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0.
apply(YfJl isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1&H2).
pose proof(YjI(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(YjI(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qca.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as<- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw&Li&Bi).
cbn[eval]in V;pose proof(Yfcl v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32; [reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply YdI9;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]); [unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;cbv[smB smW smWB smAddr c4 kv Qca.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(YN _ _ Ce _ _(Yk1 _ _ _ _ _ _ _ A))as Cs.
refine(Yfcj s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)], (Yh guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
  Theorem Yfcp {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "fq_poly_submul")args bd ls rt ->forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->Yl1 c scratchStart aw 416 ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra.
destruct(YdG s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p& -> &Ep&Hp).
rewrite Ea in Ep;injection Ep as<-.
destruct(YdG s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3&_&Ep3&Hp3).
rewrite Es in Ep3;injection Ep3 as<-.
destruct(YdG s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4&_&Ep4&Hp4).
rewrite Ed in Ep4;injection Ep4 as<-.
exact(Yfco(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=Yi)Hp Hp3 Hp4 B12 Ra).
Qed.
End QbH3.
Module QbH4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ Qeh PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QeS QcI Qc0 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qr8 QEr QbEr QZE QFE QG0 Qk2 Q2J Q9l Qf9.
Import Q8x QFt Qca QeS Qjy SiteTracker Qc0 QaN QbH2 QbEx.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbGa QbH3 Q6D QadA.
Section Protected.
Variable c:word 64.
    Definition Gv:=map strlit["r0";"r1";"s0";"s1";"q";"tmp";"t"].
Definition Dv:=map strlit["d0";"d1"].
Definition inG(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Gv.
Definition inD(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Dv.
Definition Cv:=map strlit["cf";"ri"].
Definition inC(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Cv.
Definition is_c4(sh:shape):bool:=match sh with Comb[One;One;One;One]=>true|_=>false end.
Definition degv(v:panSem.v 64):=exists w,v=ValWord w/\(w2n w<=12 \/w=(n2w 0-n2w 1)%w).
Definition roomv(v:panSem.v 64):=exists p,v=ValWord p/\Yl1 c scratchStart p 416.
Definition good(x:varname)(v:panSem.v 64):=(inG x=true ->roomv v) /\(inD x=true ->degv v) /\(inC x=true ->shape_of v=Comb[One;One;One;One]).
Definition VInv {F}(s:state 64 F):=forall x v,FLOOKUP(locals s)x=Some v ->good x v.
Definition vcons(x:varname):bool:=inG x||inD x||inC x.
Definition degcall(f:funname)(args:list(exp 64)):bool:=bool_decide(f=strlit "fq_poly_deg") &&match args with[_;panLang.Const k]=>w2n k=?13|_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x&&inG y|_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with|Assign Local x e=>if vcons x then copyok x e else true|Dec x _ e b=>(if vcons x then copyok x e else true) &&vframed b|DecCall x sh f args b=>(if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 sh)else true) &&vframed b|While _ b=>vframed b|Seq a b|If _ a b=>vframed a&&vframed b|panLang.Call(Some(None,None))_ _=>true|panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x&&degcall f args else true|panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N&N3);apply orb_false_iff in N as(N1&N2);split;[|split];intro Q;congruence. Qed.
Lemma VInv_set {F}(s:state 64 F)x v:VInv s ->good x v ->VInv(set_var x v s).
Proof.
intros I G y w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[<-|N];[intros[= <-];exact G|exact(I y w)].
Qed.
Lemma VInv_restore {F}(s u:state 64 F)x:VInv s ->VInv u ->VInv(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros Is Iu y w;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Ex|N];[subst;exact(Is _ w)|exact(Iu y w)].
Qed.
Example pd_decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma degcall_ret {F}(s:state 64 F)f args vs b ls sh v z:code s=Yi ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df&Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:QJ.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa&wb& -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _<-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY|++list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yfch _ _ w v Ln E)as(w' & -> &B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F)r,code s=Yi ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;exact I0].
destruct(negb _);[|injection E as<- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(body(dec_clock s)_ _ Cs B Logic.I I0)|exact(IH(clock u)ltac:(lia)u eq_refl t r Cu E ok(body(dec_clock s)_ _ Cs B Logic.I I0))].
Qed.
Lemma GD_disj x:inG x=true ->inD x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma D_disj x:inD x=true ->inG x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma C_disj x:inC x=true ->inG x=false/\inD x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma copy_good {F}(st:state 64 F)x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx&Gy).
cbn[eval]in E;destruct(I _ _ E)as(R&_);destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F)x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F)x f args vs b ls sh v z:code st=Yi ->(if vcons x then inD x&&degcall f args else true)=true ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx&Dc);destruct(D_disj _ Dx)as(Gx&Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F)x shd f args vs b ls sh v z:code st=Yi -> (if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 shd)else true)=true ->shape_of v=shd ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Sh Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply orb_true_iff in C as[C|C].
- apply(ret_good st x f args vs b ls sh v z Cs);[rewrite V;exact C|exact Av|exact L|exact Ck|exact E].
- apply andb_true_iff in C as(Cx&S4);destruct(C_disj _ Cx)as(Gx&Dx).
split;[intro G;congruence|split;[intro D;congruence|intros _;rewrite Sh;exact(c4_eq shd S4)]].
Qed.
Lemma vframed_sound {F} p:vframed p=true ->@vkeeps F p.
Proof.
induction p;intro Cv;try discriminate Cv;try solve[apply while_vkeeps,IHp,Cv].
all:intros st t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[exact I0|contradiction]].
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Ce&Cb).
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
apply(VInv_restore st u m I0).
exact(IHp Cb(set_var m val st)u res Cs B ok(VInv_set st m val I0(assign_good st m e val I0 Ce V))).
-   destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[|discriminate Cv];cbn[set_kvar].
exact(VInv_set st m val I0(assign_good st m e val I0 Cv V)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IHp1 A _ _ _ Cs U ok I0).
+assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
exact(IHp2 B _ _ _ Cu E ok(IHp1 A _ _ _ Cs U Logic.I I0)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ Cs E ok I0)|exact(IHp2 B _ _ _ Cs E ok I0)].
-   destruct o as[[[[kind x]|][handler|]]|];try destruct kind;try discriminate Cv.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction];destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction];destruct(negb _);[injection E as<- <-;contradiction|].
+destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-;cbn[set_kvar].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(ret_good st _ _ _ vs b ls sh _ z Cs Cv Av L Ck Rb)).
+injection E as<- <-;exact I0.
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Cx&Cb).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction].
match type of E with context[if ?cc then _ else _]=>destruct cc eqn:Shc end;[|injection E as<- <-;contradiction];assert(ShE:shape_of v=s)by(apply andb_true_iff in Shc as(S1&_);apply bool_decide_spec in S1;exact S1);destruct(evaluate(p,_))as[o u]eqn:U;cbv beta iota zeta in E;injection E as<- <-.
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
apply(VInv_restore st u _ I0).
refine(IHp Cb _ u o _ U ok _);[exact Cz|].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(dret_good st _ _ _ _ vs b ls sh _ z Cs Cx ShE Av L Ck Rb)).
Qed.
  Lemma msb_small(w:word 64):w2n w<=12 ->word_msb w=false.
Proof. intro B;rewrite word_msb_w2n;apply N.leb_gt;change(INT_MIN 64)with 9223372036854775808;lia. Qed.
Lemma lt_small(a b:word 64):w2n a<=12 ->w2n b<=12 ->(word_lt a b=true<->w2n a<w2n b).
Proof.
intros Ba Bb;rewrite(WORD_LT a b),(msb_small a Ba),(msb_small b Bb);split;[intros[(_&L)|(Q&_)];[exact L|discriminate Q]|intro L;left;split;[reflexivity|exact L]].
Qed.
Lemma lt_m1_small(b:word 64):w2n b<=12 ->word_lt(n2w 0-n2w 1)b=true.
Proof. intro Bb;apply WORD_LT;right;rewrite(msb_small b Bb);split;[vm_compute;reflexivity|discriminate]. Qed.
Lemma nlt_small_m1(a:word 64):w2n a<=12 ->word_lt a(n2w 0-n2w 1)=false.
Proof.
intro Ba;destruct(word_lt a(n2w 0-n2w 1))eqn:L;[|reflexivity];exfalso.
apply WORD_LT in L;rewrite(msb_small a Ba)in L;destruct L as[(Q&_)|(Q&_)];[vm_compute in Q;discriminate Q|discriminate Q].
Qed.
  Lemma deg_pos(w:word 64):degv(ValWord w) ->word_lt(n2w 0)w=true ->1<=w2n w<=12.
Proof.
intros(w' &Q& [B|M])L;injection Q as<-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia)B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
  Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' &Q& [B|M])B1 L;injection Q as<-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
  Definition fqB:prog 64:=Eval cbv[Yh guestFn_fq12_inv]in Yh guestFn_fq12_inv.
Lemma fqB_eq:Yh guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x|_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x|[]=>false end.
Definition fcls(q:prog 64):nat:=match q with|DecCall x _ _ _ _=>if bool_decide(x=strlit "d0")then 1 else if bool_decide(x=strlit "linv")then 1 else if bool_decide(x=strlit "cf")then 2 else if bool_decide(x=strlit "qz")then 3 else if bool_decide(x=strlit "ri")then 4 else 0|Dec x _ _ _=>if bool_decide(x=strlit "lead")then 1 else if bool_decide(x=strlit "top")then 2 else if bool_decide(x=strlit "qj")then 3 else if bool_decide(x=strlit "si")then 4 else 0|Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0|panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else if callhead f args "fq_poly_submul" "tmp" then 3 else 0|Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1|Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0|Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz")then 3 else 0|_=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\ 1<=w2n w1/\w2n w1<=w2n w0/\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u/\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[]end.
Lemma NI_zero {F} q(u:state 64 F):fcls q=0%nat ->VInv u ->NI q u.
Proof. intros Z Iu;split;[exact Iu|rewrite Z;split;[intro N;discriminate N|split;[intro N;discriminate N|split;intro N;discriminate N]]]. Qed.
Lemma NI_same {F} p q(s u:state 64 F):fcls q=fcls p -> (forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros Eq K Iu(_&HA&HB&HC&HD);unfold NI;rewrite Eq in K|-*.
split;[exact Iu|split;[|split;[|split]]];intro N;rewrite N in K;cbn[ckeys]in K.
- destruct(HA N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HB N)as(w0&w1&L0&L1&B);exists w0,w1;rewrite(K(strlit "d0")ltac:(cbn;tauto)),(K(strlit "d1")ltac:(cbn;tauto));auto.
- destruct(HC N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HD N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
Qed.
Lemma NI_tr {F} p q(s u:state 64 F)(kk:bool):((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&kk))=true -> (kk=true ->forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros C K Iu H;apply orb_true_iff in C as[Z|C];[apply Nat.eqb_eq in Z;exact(NI_zero q u Z Iu)|].
apply andb_true_iff in C as(Eq&Kt);apply Nat.eqb_eq in Eq;exact(NI_same p q s u Eq(K Kt)Iu H).
Qed.
Lemma keys_kept_r {F} a(s u:state 64 F)r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(YeO k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=Yi ->evaluate(a,s)=(None,u) -> ((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F)r:vframed b=true ->code s=Yi ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) -> ((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F)x v:good x v ->((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite YuO by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F)x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as<-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(YdOM asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F)w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I&HA&_).
destruct(HA Cp)as(w1&L1&B1).
destruct(cmp_words _ _ _ _ _ G)as(w0&w1' &L0&L1');rewrite L1 in L1';injection L1' as<-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(YdOL asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F)x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(YdOL asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F)x sh f args q body ls rt val u0:code s=Yi ->vframed(DecCall x sh f args q)=true ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs&Av&L&Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V&_).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F)x k body ls rt val u0:inG x=true ->code s=Yi ->QJ.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k -> (exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(YfbG c s u0 _ body ls rt k val C En eq_refl HA E)as(p& -> &B);unfold Yl1 in B.
destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exists p;split;[reflexivity|unfold Yl1;lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F)q u:code en=Yi ->VInv en -> (forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(Ydb _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qca.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[match goal with Hx:eval _ ?e=Some ?v|- NI _(set_var ?x ?v _)=>refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end|match goal with En:QJ.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val= ?sh|- NI ?qq(set_var ?x ?val(set_locals _ _))=>first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]]end|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity]end|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue|- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0|- NI _(dec_clock _)=>first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity]end|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F)b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YK4 _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qca.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F)x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p/\Yl1 c scratchStart p 416.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
  Lemma mem_call {F}(s:state 64 F)f args bd ls rt x p k:code s=Yi ->QJ.entry_call s f args bd ls rt -> (f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->FLOOKUP(locals s)x=Some(ValWord p) ->Yl1 c scratchStart p(w2n k) ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room;unfold Yl1 in Room;pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0.
destruct(ProofBatch0084.QbEr.helper_decls)as(_&Dz&Dc).
destruct Cs as[(-> & ->)|(sr& -> & ->)].
- destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(YdG s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(YdAh _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
- destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(YdG s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(YdN5 _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x&& (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") &&roomok x k| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") &&roomok x k|_=>false end.
Lemma mem_site {F}(s:state 64 F)f args bd ls rt dw:code s=Yi ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->Yl1 c scratchStart dw 384 ->QJ.entry_call s f args bd ls rt ->memok f args=true ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M;destruct(ProofBatch0084.QbEr.helper_decls)as(_&Dz&Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->YfJ bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr& -> & ->)]; [destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base&_&Eb&_) |destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base&_&Eb&_)];cbn[eval]in Eb;exists base;exact Eb. }
destruct Ex as(p&Lx).
unfold roomok in Rk;apply orb_true_iff in Rk as[Rk|Rk];apply andb_true_iff in Rk as(Rx&Kk);apply N.leb_le in Kk.
- destruct(group_room s x _ I Rx Lx)as(p' &Q&Rp);injection Q as<-.
exact(mem_call s f args bd ls rt x p k C En Cs Lx ltac:(unfold Yl1 in*;lia)).
- apply bool_decide_spec in Rx;subst x;rewrite Ld in Lx;injection Lx as<-.
exact(mem_call s f args bd ls rt _ dw k C En Cs Ld ltac:(unfold Yl1 in*;lia)). }
unfold memok in M;repeat match type of M with context[match ?y with _=>_ end]=>destruct y end;try discriminate M;apply andb_true_iff in M as(Fz&Rk);apply bool_decide_spec in Fz;first[exact(Gen _ _ Rk(or_introl(conj Fz eq_refl)))|exact(Gen _ _ Rk(or_intror(ex_intro _ _(conj Fz eq_refl))))].
Qed.
Lemma sub_B {F}(s:state 64 F)bd ls rt p:code s=Yi ->NI p s ->fcls p=2%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&HB&_)Cp En;destruct(HB Cp)as(w0&w1&L0&L1&B1&B01&B0).
destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(Yfcp s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp).
Qed.
Lemma sub_C {F}(s:state 64 F)bd ls rt p:code s=Yi ->NI p s ->fcls p=3%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&_&HC&_)Cp En;destruct(HC Cp)as(j&Lj&Bj).
destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(Yfcp s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp).
Qed.
Theorem Yfcq {F}(en:state 64 F)(dw:word 64):code en=Yi ->FLOOKUP(locals en)(strlit "d")=Some(ValWord dw) ->Yl1 c scratchStart dw 384 ->VInv en -> (forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->YfJ(Yh guestFn_fq12_inv)en c.
Proof.
intros Ce Ld Rd I0 HA;rewrite fqB_eq.
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0.
assert(Site:forall p(s:state 64 F),lreach fqB en p s ->code s=Yi/\FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) /\NI p s).
{ intros p s R;split;[exact(Ydb _ _ _ _ Ce R)|split;[rewrite(YjI(strlit "d")fqB en p s ltac:(vm_compute;reflexivity)R);exact Ld|exact(f_inv en p s Ce I0 HA R)]]. }
assert(W:forall dst v,Yl1 c scratchStart dst(8*N.of_nat(length(flatten v))) ->misses_words c dst(flatten v)).
{ intros dst v B;unfold Yl1 in B;apply YdI9;lia. }
apply(YfJl isWF fqB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Lds&H);pose proof H as(I&_&HB&_&HD).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qca.subs app]in I1.
apply W;unfold Yl1 in Rd|-*.
repeat(destruct I1 as[E|I1];[first[discriminate E|injection E as<- <-]|]);[..|destruct I1].
+cbn[eval]in D;destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)D)as(p&Q&Rp);unfold Yl1 in Rp;injection Q as<-.
cbn in V;injection V as<-;cbn;lia.
+cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p& -> &Rp);unfold Yl1 in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-;cbn in V;injection V as<-;cbn.
rewrite N.mod_small;unfold scratchStart in*;lia.
+cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p& -> &Rp);unfold Yl1 in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-;cbn in V;injection V as<-;cbn.
rewrite N.mod_small;unfold scratchStart in*;lia.
+cbn[eval]in D;destruct(group_room s(strlit "s1")_ I ltac:(vm_compute;reflexivity)D)as(p&Q&Rp);unfold Yl1 in Rp;injection Q as<-.
cbn in V;injection V as<-;cbn;lia.
+destruct(HB eq_refl)as(w0&w1&L0&L1&B1&B01&B0).
cbn[eval]in V;pose proof(Yfcl v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Lq;[|discriminate D].
destruct(group_room s(strlit "q")_ I ltac:(vm_compute;reflexivity)Lq)as(p& -> &Rp);unfold Yl1 in Rp.
rewrite L0,L1 in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
assert(Mu:w2n((w0-w1)*n2w 32)%w=(w2n w0-w2n w1)*32)by(rewrite w2n_mul_small;rewrite Sub;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia].
+destruct(HD eq_refl)as(iw&Li&Bi).
cbn[eval]in V;pose proof(Yfcl v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Lds,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(Mu:w2n(iw*n2w 32)%w=w2n iw*32)by(rewrite w2n_mul_small;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(f_act en _ _ _ _ A))as I1;cbv[fqB Qca.subs app]in I1;repeat(destruct I1 as[I1|I1];[discriminate I1|]);destruct I1.
- intros b0 e0 p s f args bd ls rt A Here Wf En;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Lds&H);pose proof H as(I&_).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qca.subs app]in I1.
repeat(destruct I1 as[<-|I1];[cbn[YJ]in Here;try contradiction|]);[..|destruct I1];destruct Here as[<- <-].
all:first[exact(Yfcj s _ _ bd ls rt c Cs En ltac:(vm_compute;reflexivity)) |match goal with En:QJ.entry_call _ ?f _ _ _ _|- _=>exact(YeRI s f _ bd ls rt Cs ltac:(vm_compute;reflexivity)En c)end|exact(mem_site s _ _ bd ls rt dw Cs I Lds Rd En ltac:(vm_compute;reflexivity)) |exact(sub_B s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En) |exact(sub_C s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En)].
Qed.
Example fq_decl:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
  Theorem Yfcr {F}(s:state 64 F)args bd ls rt d dw:code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args bd ls rt ->nth_error args 0=Some d ->eval s d=Some(ValWord dw) ->Yl1 c scratchStart dw 384 -> (forall y sh a tl(u:state 64 F),reached bd(set_locals ls(dec_clock s))(DecCall y sh(strlit "alloc")a tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Nd Ed Rd HA;pose proof En as(vs&Av&_).
destruct(entry2 s _ _ _ _ args vs bd ls rt C fq_decl Av En)as(wd&wa& -> & -> & ->).
destruct(mmap_nth _ _ _ 0 _ Av Nd)as(y&Ny&Ey);rewrite Ed in Ey;injection Ey as<-;cbn in Ny;injection Ny as<-.
match goal with|- YfJ _ ?en c=>refine(Yfcq en _ C _ Rd _ _)end; [cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity| |intros y sh a tl u R;exact(HA y sh a tl u(Y8 _ _ _ _ R))].
intros x v L;destruct(vcons x)eqn:V;[exfalso|exact(good_free x v V)].
cbn[set_locals locals]in L;rewrite FLOOKUP_FUPDATE_LIST in L.
unfold vcons,inG,inD,inC in V;repeat rewrite orb_true_iff in V;destruct V as[[V|V]|V];apply existsb_exists in V as(g&Ig&Eg);apply bool_decide_spec in Eg;subst g;repeat(destruct Ig as[<-|Ig];[vm_compute in L;discriminate L|]);destruct Ig.
Qed.
End Protected.
End QbH4.
Module QbH5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qeh PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe QwN Qq3 CoreSites3 QeS QcI Qc0 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qr8 QEr QAe QbEr QZE QFE Qk2 Qf9.
Import Q8x QFt Qca QeS Qjy SiteTracker Qc0 QaN QbH2 QbEx QwN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Gv:=map strlit["r0";"r1";"s0";"s1";"q";"tmp";"t"].
Definition Dv:=map strlit["d0";"d1"].
Definition inG(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Gv.
Definition inD(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Dv.
Definition Cv:=map strlit["cf";"ri"].
Definition inC(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Cv.
Definition is_c4(sh:shape):bool:=match sh with Comb[One;One;One;One]=>true|_=>false end.
Definition degv(v:panSem.v 64):=exists w,v=ValWord w/\(w2n w<=12 \/w=(n2w 0-n2w 1)%w).
Definition roomv(v:panSem.v 64):=exists p,v=ValWord p/\w2n p+416<=scratchStart.
Definition good(x:varname)(v:panSem.v 64):=(inG x=true ->roomv v) /\(inD x=true ->degv v) /\(inC x=true ->shape_of v=Comb[One;One;One;One]).
Definition VInv {F}(s:state 64 F):=forall x v,FLOOKUP(locals s)x=Some v ->good x v.
Definition vcons(x:varname):bool:=inG x||inD x||inC x.
Definition degcall(f:funname)(args:list(exp 64)):bool:=bool_decide(f=strlit "fq_poly_deg") &&match args with[_;panLang.Const k]=>w2n k=?13|_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x&&inG y|_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with|Assign Local x e=>if vcons x then copyok x e else true|Dec x _ e b=>(if vcons x then copyok x e else true) &&vframed b|DecCall x sh f args b=>(if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 sh)else true) &&vframed b|While _ b=>vframed b|Seq a b|If _ a b=>vframed a&&vframed b|panLang.Call(Some(None,None))_ _=>true|panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x&&degcall f args else true|panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N&N3);apply orb_false_iff in N as(N1&N2);split;[|split];intro Q;congruence. Qed.
Lemma VInv_set {F}(s:state 64 F)x v:VInv s ->good x v ->VInv(set_var x v s).
Proof.
intros I G y w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[<-|N];[intros[= <-];exact G|exact(I y w)].
Qed.
Lemma VInv_restore {F}(s u:state 64 F)x:VInv s ->VInv u ->VInv(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros Is Iu y w;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Ex|N];[subst;exact(Is _ w)|exact(Iu y w)].
Qed.
Example pd_decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma degcall_ret {F}(s:state 64 F)f args vs b ls sh v z:code s=Yi ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df&Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:QJ.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa&wb& -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _<-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY|++list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yfch _ _ w v Ln E)as(w' & -> &B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F)r,code s=Yi ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;exact I0].
destruct(negb _);[|injection E as<- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(body(dec_clock s)_ _ Cs B Logic.I I0)|exact(IH(clock u)ltac:(lia)u eq_refl t r Cu E ok(body(dec_clock s)_ _ Cs B Logic.I I0))].
Qed.
Lemma GD_disj x:inG x=true ->inD x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma D_disj x:inD x=true ->inG x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma C_disj x:inC x=true ->inG x=false/\inD x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma copy_good {F}(st:state 64 F)x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx&Gy).
cbn[eval]in E;destruct(I _ _ E)as(R&_);destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F)x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F)x f args vs b ls sh v z:code st=Yi ->(if vcons x then inD x&&degcall f args else true)=true ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx&Dc);destruct(D_disj _ Dx)as(Gx&Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F)x shd f args vs b ls sh v z:code st=Yi -> (if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 shd)else true)=true ->shape_of v=shd ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Sh Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply orb_true_iff in C as[C|C].
- apply(ret_good st x f args vs b ls sh v z Cs);[rewrite V;exact C|exact Av|exact L|exact Ck|exact E].
- apply andb_true_iff in C as(Cx&S4);destruct(C_disj _ Cx)as(Gx&Dx).
split;[intro G;congruence|split;[intro D;congruence|intros _;rewrite Sh;exact(c4_eq shd S4)]].
Qed.
Lemma vframed_sound {F} p:vframed p=true ->@vkeeps F p.
Proof.
induction p;intro Cv;try discriminate Cv;try solve[apply while_vkeeps,IHp,Cv].
all:intros st t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[exact I0|contradiction]].
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Ce&Cb).
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
apply(VInv_restore st u m I0).
exact(IHp Cb(set_var m val st)u res Cs B ok(VInv_set st m val I0(assign_good st m e val I0 Ce V))).
-   destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[|discriminate Cv];cbn[set_kvar].
exact(VInv_set st m val I0(assign_good st m e val I0 Cv V)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IHp1 A _ _ _ Cs U ok I0).
+assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
exact(IHp2 B _ _ _ Cu E ok(IHp1 A _ _ _ Cs U Logic.I I0)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ Cs E ok I0)|exact(IHp2 B _ _ _ Cs E ok I0)].
-   destruct o as[[[[kind x]|][handler|]]|];try destruct kind;try discriminate Cv.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction];destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction];destruct(negb _);[injection E as<- <-;contradiction|].
+destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-;cbn[set_kvar].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(ret_good st _ _ _ vs b ls sh _ z Cs Cv Av L Ck Rb)).
+injection E as<- <-;exact I0.
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Cx&Cb).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction].
match type of E with context[if ?cc then _ else _]=>destruct cc eqn:Shc end;[|injection E as<- <-;contradiction];assert(ShE:shape_of v=s)by(apply andb_true_iff in Shc as(S1&_);apply bool_decide_spec in S1;exact S1);destruct(evaluate(p,_))as[o u]eqn:U;cbv beta iota zeta in E;injection E as<- <-.
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
apply(VInv_restore st u _ I0).
refine(IHp Cb _ u o _ U ok _);[exact Cz|].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(dret_good st _ _ _ _ vs b ls sh _ z Cs Cx ShE Av L Ck Rb)).
Qed.
  Lemma msb_small(w:word 64):w2n w<=12 ->word_msb w=false.
Proof. intro B;rewrite word_msb_w2n;apply N.leb_gt;change(INT_MIN 64)with 9223372036854775808;lia. Qed.
Lemma lt_small(a b:word 64):w2n a<=12 ->w2n b<=12 ->(word_lt a b=true<->w2n a<w2n b).
Proof.
intros Ba Bb;rewrite(WORD_LT a b),(msb_small a Ba),(msb_small b Bb);split;[intros[(_&L)|(Q&_)];[exact L|discriminate Q]|intro L;left;split;[reflexivity|exact L]].
Qed.
Lemma lt_m1_small(b:word 64):w2n b<=12 ->word_lt(n2w 0-n2w 1)b=true.
Proof. intro Bb;apply WORD_LT;right;rewrite(msb_small b Bb);split;[vm_compute;reflexivity|discriminate]. Qed.
Lemma nlt_small_m1(a:word 64):w2n a<=12 ->word_lt a(n2w 0-n2w 1)=false.
Proof.
intro Ba;destruct(word_lt a(n2w 0-n2w 1))eqn:L;[|reflexivity];exfalso.
apply WORD_LT in L;rewrite(msb_small a Ba)in L;destruct L as[(Q&_)|(Q&_)];[vm_compute in Q;discriminate Q|discriminate Q].
Qed.
  Lemma deg_pos(w:word 64):degv(ValWord w) ->word_lt(n2w 0)w=true ->1<=w2n w<=12.
Proof.
intros(w' &Q& [B|M])L;injection Q as<-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia)B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
  Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' &Q& [B|M])B1 L;injection Q as<-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
  Definition fqB:prog 64:=Eval cbv[Yh guestFn_fq12_inv]in Yh guestFn_fq12_inv.
Lemma fqB_eq:Yh guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x|_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x|[]=>false end.
Definition fcls(q:prog 64):nat:=match q with|DecCall x _ _ _ _=>if bool_decide(x=strlit "d0")then 1 else if bool_decide(x=strlit "linv")then 1 else if bool_decide(x=strlit "cf")then 2 else if bool_decide(x=strlit "qz")then 3 else if bool_decide(x=strlit "ri")then 4 else 0|Dec x _ _ _=>if bool_decide(x=strlit "lead")then 1 else if bool_decide(x=strlit "top")then 2 else if bool_decide(x=strlit "qj")then 3 else if bool_decide(x=strlit "si")then 4 else 0|Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0|panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else if callhead f args "fq_poly_submul" "tmp" then 3 else 0|Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1|Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0|Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz")then 3 else 0|_=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\ 1<=w2n w1/\w2n w1<=w2n w0/\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u/\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[]end.
Lemma NI_zero {F} q(u:state 64 F):fcls q=0%nat ->VInv u ->NI q u.
Proof. intros Z Iu;split;[exact Iu|rewrite Z;split;[intro N;discriminate N|split;[intro N;discriminate N|split;intro N;discriminate N]]]. Qed.
Lemma NI_same {F} p q(s u:state 64 F):fcls q=fcls p -> (forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros Eq K Iu(_&HA&HB&HC&HD);unfold NI;rewrite Eq in K|-*.
split;[exact Iu|split;[|split;[|split]]];intro N;rewrite N in K;cbn[ckeys]in K.
- destruct(HA N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HB N)as(w0&w1&L0&L1&B);exists w0,w1;rewrite(K(strlit "d0")ltac:(cbn;tauto)),(K(strlit "d1")ltac:(cbn;tauto));auto.
- destruct(HC N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HD N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
Qed.
Lemma NI_tr {F} p q(s u:state 64 F)(kk:bool):((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&kk))=true -> (kk=true ->forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros C K Iu H;apply orb_true_iff in C as[Z|C];[apply Nat.eqb_eq in Z;exact(NI_zero q u Z Iu)|].
apply andb_true_iff in C as(Eq&Kt);apply Nat.eqb_eq in Eq;exact(NI_same p q s u Eq(K Kt)Iu H).
Qed.
Lemma keys_kept_r {F} a(s u:state 64 F)r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(YeO k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=Yi ->evaluate(a,s)=(None,u) -> ((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F)r:vframed b=true ->code s=Yi ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) -> ((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F)x v:good x v ->((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite YuO by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F)x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as<-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(YdOM asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F)w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I&HA&_).
destruct(HA Cp)as(w1&L1&B1).
destruct(cmp_words _ _ _ _ _ G)as(w0&w1' &L0&L1');rewrite L1 in L1';injection L1' as<-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(YdOL asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F)x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(YdOL asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F)x sh f args q body ls rt val u0:code s=Yi ->vframed(DecCall x sh f args q)=true ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs&Av&L&Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V&_).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F)x k body ls rt val u0:inG x=true ->code s=Yi ->QJ.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k -> (exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(YdNB s u0 _ body ls rt k val C En eq_refl HA E)as(p& -> &B).
destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exists p;split;[reflexivity|lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F)q u:code en=Yi ->VInv en -> (forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(Ydb _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qca.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[match goal with Hx:eval _ ?e=Some ?v|- NI _(set_var ?x ?v _)=>refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end|match goal with En:QJ.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val= ?sh|- NI ?qq(set_var ?x ?val(set_locals _ _))=>first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]]end|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity]end|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue|- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0|- NI _(dec_clock _)=>first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity]end|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F)b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YK4 _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qca.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F)x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p/\w2n p+416<=scratchStart.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
  Lemma mem_call {F}(s:state 64 F)f args bd ls rt c x p k:code s=Yi ->QJ.entry_call s f args bd ls rt -> (f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+w2n k<=scratchStart ->scratchStart<=w2n c ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room Hc;pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0.
destruct(ProofBatch0084.QbEr.helper_decls)as(_&Dz&Dc).
destruct Cs as[(-> & ->)|(sr& -> & ->)].
- destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(YdG s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(YcOs _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
- destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(YdG s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(YbfE _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x&& (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") &&roomok x k| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") &&roomok x k|_=>false end.
Lemma mem_site {F}(s:state 64 F)f args bd ls rt c dw:code s=Yi ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->w2n dw+384<=scratchStart ->QJ.entry_call s f args bd ls rt ->memok f args=true ->scratchStart<=w2n c ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M Hc;destruct(ProofBatch0084.QbEr.helper_decls)as(_&Dz&Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->YfJ bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr& -> & ->)]; [destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base&_&Eb&_) |destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base&_&Eb&_)];cbn[eval]in Eb;exists base;exact Eb. }
destruct Ex as(p&Lx).
unfold roomok in Rk;apply orb_true_iff in Rk as[Rk|Rk];apply andb_true_iff in Rk as(Rx&Kk);apply N.leb_le in Kk.
- destruct(group_room s x _ I Rx Lx)as(p' &Q&Rp);injection Q as<-.
exact(mem_call s f args bd ls rt c x p k C En Cs Lx ltac:(lia)Hc).
- apply bool_decide_spec in Rx;subst x;rewrite Ld in Lx;injection Lx as<-.
exact(mem_call s f args bd ls rt c _ dw k C En Cs Ld ltac:(lia)Hc). }
unfold memok in M;repeat match type of M with context[match ?y with _=>_ end]=>destruct y end;try discriminate M;apply andb_true_iff in M as(Fz&Rk);apply bool_decide_spec in Fz;first[exact(Gen _ _ Rk(or_introl(conj Fz eq_refl)))|exact(Gen _ _ Rk(or_intror(ex_intro _ _(conj Fz eq_refl))))].
Qed.
Lemma sub_B {F}(s:state 64 F)bd ls rt c p:code s=Yi ->NI p s ->fcls p=2%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->scratchStart<=w2n c ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&HB&_)Cp En Hc;destruct(HB Cp)as(w0&w1&L0&L1&B1&B01&B0).
destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(Yfcn s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp Hc).
Qed.
Lemma sub_C {F}(s:state 64 F)bd ls rt c p:code s=Yi ->NI p s ->fcls p=3%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->scratchStart<=w2n c ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&_&HC&_)Cp En Hc;destruct(HC Cp)as(j&Lj&Bj).
destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(Yfcn s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp Hc).
Qed.
Example fq_decl:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
  End QbH5.
Module QbH6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav Qeh PlacedSites HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qrv QbEq QEr QZE Qta QFE Qk2 Qav QBx Qf9 Q8x QIq QbGq QcK.
Open Scope N_scope.
  Definition pR:=strlit "pre_alt_bn128_pairing_check".
Definition handledP(f:funname):bool:=handled5 f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Definition hardP_call(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isWB f&&negb(handledP f) |_=>false end.
Definition hc_tableP:=filter(fun it=>negb(handledP(fst it)))YfUb.
Fixpoint hc_growP(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_growP n(bad++map fst(filter(fun it=>negb(YfUa(fst it)bad) &&existsb(fun g=>YfUa g bad)(snd it))hc_tableP))end.
Definition hardP_reachers:=Eval vm_compute in hc_growP 40(filter(fun f=>isWB f&&negb(handledP f))(map fst(functions guestAst))).
Definition hardP_allowed f:=negb(YfUa f hardP_reachers).
Definition bnI:=strlit "bn254_init".
Local Example pm_ok:forallb(YaD hardP_call hardP_allowed)(functions guestAst)=true/\excludes_site hardP_call hardP_allowed(bodyof pR)=true/\ In pR closed5/\Yqy pR=true/\ chkA isW1 wreq1 nalts(fun g=>memb g[])statB[] [] [] [] (bodyof bnI)=true/\ forallb(fun f=>isW1 f)(Qca.callees(bodyof bnI))=true/\ forallb(fun p=>match p with panLang.Store de _=>match Ykr de with Some _=>false|None=>true end|_=>true end)(Qca.subs(bodyof bnI))=true/\ wreqB(strlit "fq12_inv")=fun args=>match args with[d;_]=>Some[(d,384)] |_=>None end.
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;auto 10|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|reflexivity]]]]]]]. Qed.
Local Opaque Yi guestAst evaluate dispatcher.
Section Pairing.
Context {F:Type}(caller:state 64 F)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis C:code caller=Yi.
Hypothesis Entry:QJ.entry_call caller pR args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YNa rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
  Hypothesis HGB:forall q(u:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))q u ->okG scratchStart statB u.
End Pairing.
End QbH6.
Module QbH7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbI Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal QY.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QbI QcI Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg Qrv QbEq Qr8 QEr QbEr QZE QFE QG0 Qk2 Qayq Qav Qf9.
Open Scope N_scope.
Import QbGa QJV QbGd QbGi QbGe QzX QKJ QIq QbGp QbGq QbGr QbGs Q8x QbH1 QbH4 QbH6 QbBv QbBx Qca.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem Yfcs {F}(caller:state 64 F)args ls rt ev c:code caller=Yi ->QJ.entry_call caller pR args(bodyof pR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof pR)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) -> (forall q u,reached(bodyof pR)en q u ->YfF7 u) ->YpO c caller(bodyof pR)ls.
Proof.
intros C Entry Ev Fr Below en HAall Warm res last Run Flow.
destruct QbH6.pm_ok as(Cl&X&_&Port&_&_&_&Wfq).
pose proof(proj1(forallb_forall _ _)(proj1 pair_check)pR(or_introl eq_refl))as Root;cbv beta in Root.
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0084.QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof pR)en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[]en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
destruct QbGs.serial_ok as(_&_&S64&S32&U256).
refine(YeR3 isWB(bodyof pR)en c Ce(checked_callee _ _ _ _ _ _ C Entry) (YeR7 _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Ykr de)as[k|]eqn:K end.
*exact(YeR9 caller s pR args(bodyof pR)ls rt _ _ k dst v ev c C Port Entry Ev(Yk1 _ _ _ _ _ _ _ A)Fr Out K D V).
*pose proof(sep_actA_store c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs Yfcf b0 e0 _ _ s dst v A K D V)as Le.
destruct Le as(Fit& [Under|Over]);[apply Y1M;exact Under|apply YeLJ;lia].
+intros dst D E.
pose proof(sep_actA_byte c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs Yfcf b0 e0 _ _ s dst A D)as Le.
destruct Le as(_& [Under|Over]);[subst c;pose proof(YeOk dst);lia|exact(YeLK c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YN _ _ Ce _ _(Yk1 _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs Yfcf b0 e0 p s f args' A Here Wf)as(ie&rs&Ii&Wq&Rg&Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(handledP f)eqn:Hp.
2:{ exfalso;pose proof(YaR hardP_call hardP_allowed Cl _ _ _ _ Ce X(Yk1 _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[hardP_call]in M;rewrite Wf,Hp in M;discriminate M. }
unfold handledP in Hp;apply orb_true_iff in Hp as[Hp|Bf];[apply orb_true_iff in Hp as[H5|Bb]|].
2:{ apply bool_decide_spec in Bb;subst f.
pose proof(Qca.entry_body s _ args' bd ls' rt' Cs En)as Eb.
assert(Eb':bd=bodyof bnI)by(rewrite Eb;reflexivity);clear Eb;subst bd.
intros rr t Eval _.
pose proof(YfFY(set_locals ls'(dec_clock s)) (Warm _ _(Yk1 _ _ _ _ _ _ _ A)))as G.
change(evaluate(bodyof bnI,set_locals ls'(dec_clock s))=(Some(panSem.Return(ValWord(n2w 0))),empty_locals(set_locals ls'(dec_clock s))))in G.
rewrite G in Eval;injection Eval as<- <-;reflexivity. }
all:assert(Whole:YfJ bd(set_locals ls'(dec_clock s))c ->YpO c s bd ls')by(intros Writes rr t Eval _;exact(Yh0 bd(set_locals ls'(dec_clock s))c Cs Writes(bd,set_locals ls'(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)rr t Eval)).
all:apply Whole.
2:{ apply bool_decide_spec in Bf;subst f;rewrite Wfq in Wq.
destruct args' as[|d[|a[|x r]]];cbn in Wq;try discriminate Wq;injection Wq as<-.
destruct(YdG s _ _ bd ls' rt' _ _ _ 0%nat(strlit "d")d Cs En ltac:(vm_compute;reflexivity)eq_refl eq_refl)as(dw&_&Ed&_).
refine(Yfcr c s _ bd ls' rt' d dw Cs En eq_refl Ed(Rg _ 384 dw(or_introl eq_refl)(Same _ _ Ed))_).
intros y sh a2 tl u R1;apply HAall with(y:=y)(sh:=sh)(args':=a2)(tl:=tl).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(Yk1 _ _ _ _ _ _ _ A)(call_child p s _ _ _ _ _ Here En))R1).
}
destruct(YfUY f)eqn:Ez.
+apply orb_true_iff in Ez as[Cg|Hh].
*apply bool_decide_spec in Cg;subst f.
pose proof(YEF caller pR args(bodyof pR)ls rt ev C Port Entry Ev _ _(Yk1 _ _ _ _ _ _ _ A))as Evs.
exact(YfUZ s args' bd ls' rt' ev c Cs Evs En Fr Out).
*exact(YeRI s f args' bd ls' rt' Cs Hh En c).
+rewrite(wreqB_handled f _ H5 Ez)in Wq.
set(a2:=map(csub ie)args')in*;clearbody a2.
pose proof H5 as Hf';unfold handled5,YfUg in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(YfbV s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(YfbS s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfUe a2 rs Wq)as(d&v& -> & ->).
destruct(YdG s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0084.QbEr.helper_decls)eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfc9 in S64;apply andb_true_iff in S64 as(Rt&Xs).
exact(YfcA(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw(Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfUf a2 rs Wq)as(d&v& -> & ->).
destruct(YdG s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0084.QbEr.sb32_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfc9 in S32;apply andb_true_iff in S32 as(Rt&Xs).
exact(YfcA(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw(Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(Yfc6 s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(Yfbd a2 rs Wq)as(a0&d& -> & ->).
destruct(YdG s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 QbGi.u256_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfc9 in U256;apply andb_true_iff in U256 as(Rt&Xs).
exact(YfcA(set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Rg d 32 w(or_introl eq_refl)Ew)).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbH7.
Module QbH8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QeS Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qk2 Qy9 LinDom Qjy QeS.
Local Opaque Yi guestAst evaluate.
Import LinRel QbGa.
Section SeparatedLinearRooms.
Variable cell:word 64.
  Definition Yfct(H:N)(p:word 64)(n:Z):Prop:= (Z.of_N(w2n p)+n<=Z.of_N H/\ (Z.of_N(w2n p)+n<=Z.of_N(w2n cell) \/Z.of_N(w2n cell)+8<=Z.of_N(w2n p)))%Z.
Lemma Yfcu H p n:Yfct H p(Z.of_N n) <->Yl1 cell H p n.
Proof. unfold Yfct,Yl1;lia. Qed.
Definition sepRm {F} H(rm:rmE)(s:state 64 F):=forall x L px,In(x,L)rm ->FLOOKUP(locals s)x=Some(ValWord px) ->exists v,leval s L=Some v/\Yfct H px v.
Lemma Yfcv {F} H env rm(s:state 64 F)x L px:sepH cell H env s ->sepRm H rm s ->In L(YeQ4 env rm x) ->FLOOKUP(locals s)x=Some(ValWord px) ->exists v,leval s L=Some v/\Yfct H px v.
Proof.
intros O Om I Lx;unfold YeQ4 in I;apply in_app_or in I as[I|I];apply in_map_iff in I as([x' c] & <- &I);apply filter_In in I as(I&B);apply bool_decide_spec in B;cbn in B;subst x'.
- exists(Z.of_N c);rewrite YePj;split;[reflexivity|];apply Yfcu;exact(O x c px I Lx).
- exact(Om x c px I Lx).
Qed.
Section Rooms.
Variable env:renv.
Variable rm:rmE.
Variable ie:ienv.
Variable R:list lin.
Lemma pokR_apart {F} H(s:state 64 F)de n d:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->Y4f R s ->pokR env rm ie R de n=true ->(0<=n)%Z ->eval s de=Some(ValWord d) ->Yfct H d n.
Proof.
intros Hd O Om Ii Rk P Np E;unfold pokR in P;destruct(pdec de)as[[x o]|]eqn:Pd;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx&I&En).
destruct(YeQ6 s de x o d Pd E)as(px&ov&Lx' &Eo& ->).
destruct(Yfcv H env rm s x Lx px O Om I Lx')as(vx&Ex&Bx).
destruct(YePu ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
pose proof(YePi ie R s _ _ Ii Rk En(YePZ s _ _ _ _(Y1H s _ _ _ _ Ub Ex)(YePj s n)))as W.
destruct(YeQ7 px ov H vx b n Hd(proj1 Bx)(proj2 Bo)ltac:(lia)Np)as(Ad&_);unfold Yfct in*;rewrite Ad;lia.
Qed.
Lemma Yfcw {F} H(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->Y4f R s ->eval s e=Some val ->sepRm H(drm env rm ie R y e)(set_var y val s).
Proof.
intros Hd O Om Ii Rk E x L px I Lx;unfold drm in I;destruct(pdec e)as[[x0 o]|]eqn:Pd;[|destruct I].
destruct(bool_decide(x0=y))eqn:Xy;[destruct I|];assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xy;discriminate Xy).
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|destruct I];destruct(memv y Uo)eqn:My;[destruct I|].
apply in_flat_map in I as(L0&I0&I);destruct(negb(memv y L0) &&ent ie R(lsub Uo L0))eqn:C;[|destruct I].
destruct I as[Eq|[]];injection Eq as<- <-;apply andb_true_iff in C as(M0&En);apply negb_true_iff in M0.
rewrite Ypo in Lx;injection Lx as ->.
destruct(YeQ6 s e x0 o px Pd E)as(p0&ov&Lx0&Eo&Qd).
destruct(Yfcv H env rm s x0 L0 p0 O Om I0 Lx0)as(vx&Ex&Bx).
destruct(YePu ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
pose proof(YePi ie R s _ _ Ii Rk En(Y1H s _ _ _ _ Ub Ex))as W.
destruct(YeQ7 p0 ov H vx b 0 Hd(proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad&_).
exists(vx-b)%Z;split;[|unfold Yfct in*;rewrite Qd,Ad;lia].
assert(Ml:memv y(lsub L0 Uo)=false)by exact(YePy y L0 Uo M0 My).
rewrite(YeQ2 s y _ _ Ml);exact(Y1H s _ _ _ _ Ex Ub).
Qed.
End Rooms.
Definition Yfcx(H:N)(jp:nat*plin)(vs:list(panSem.v 64)):=forall p,nth_error vs(fst jp)=Some(ValWord p) ->exists pv,pval(snd jp)vs=Some pv/\Yfct H p pv.
Lemma Yfcy {F} H env rm ie R(s:state 64 F)args vs jp:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->Y4f R s ->extra.OPT_MMAP(eval s)args=Some vs ->prelok env rm ie R args jp=true ->Yfcx H jp vs.
Proof.
intros Hd O Om Ii Rk Av P p Np;unfold prelok in P;destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P].
destruct(pdec e)as[[x o]|]eqn:Pd;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx&I&C);apply andb_true_iff in C as(E1&E2).
destruct(mmap_nth _ _ _ _ e Av Ne)as(v&Nv&Ev);rewrite Np in Nv;injection Nv as<-.
destruct(YeQ6 s e x o p Pd Ev)as(px&ov&Lx' &Eo& ->).
destruct(Yfcv H env rm s x Lx px O Om I Lx')as(vx&Ex&Bx).
destruct(YePu ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
destruct(YeQB ie R args s vs true _ U Ii Rk Av Ps)as(pv&u&Pv&Eu&Bu).
pose proof(YePi ie R s _ _ Ii Rk E1(Y1H s _ _ _ _ Ub Ex))as W1.
pose proof(YePi ie R s _ _ Ii Rk E2(Y1H s _ _ _ _(YePZ s _ _ _ _ Ub Eu)Ex))as W2.
destruct(YeQ7 px ov H vx b 0 Hd(proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad&_).
exists pv;split;[exact Pv|unfold Yfct in*;rewrite Ad;lia].
Qed.
End SeparatedLinearRooms.
End QbH8.
