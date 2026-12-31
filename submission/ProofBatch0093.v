From Candidate Require Import ProofBatch0067 ProofBatch0002 ProofBatch0023 ProofBatch0054 ProofBatch0066 ProofBatch0036 ProofBatch0000 ProofBatch0022 ProofBatch0092 ProofBatch0086 ProofBatch0090 ProofBatch0058 ProofBatch0014 ProofBatch0018 ProofBatch0007 ProofBatch0003 ProofBatch0021 ProofBatch0004 ProofBatch0083 ProofBatch0024 ProofBatch0013 ProofBatch0006 ProofBatch0034 ProofBatch0084 ProofBatch0035 ProofBatch0091 ProofBatch0077 ProofBatch0005 ProofBatch0057 ProofBatch0025 ProofBatch0043 ProofBatch0062 ProofBatch0046 ProofBatch0040 ProofBatch0045 ProofBatch0065 ProofBatch0012 ProofBatch0032 ProofBatch0059 ProofBatch0081 ProofBatch0011 ProofBatch0082 ProofBatch0085 ProofBatch0056 ProofBatch0060 ProofBatch0047 ProofBatch0051 ProofBatch0063 ProofBatch0073 ProofBatch0055 ProofBatch0039 ProofBatch0080 ProofBatch0019 ProofBatch0074 ProofBatch0079 ProofBatch0001 ProofBatch0071 ProofBatch0037 ProofBatch0008 ProofBatch0010 ProofBatch0078 ProofBatch0028 ProofBatch0009 ProofBatch0089 ProofBatch0069 ProofBatch0070 ProofBatch0068 ProofBatch0029 ProofBatch0044 ProofBatch0026 ProofBatch0033 ProofBatch0052 ProofBatch0049 ProofBatch0064 ProofBatch0072 ProofBatch0053 ProofBatch0038 ProofBatch0048 ProofBatch0030 ProofBatch0031 ProofBatch0041 ProofBatch0020 ProofBatch0061 ProofBatch0075 ProofBatch0042.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib.Logic Require FunctionalExtensionality.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module QbSf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgz Qhw Qaa QbN QaG Qbz QoS QN Qjs Qa3 Qf3 Qio.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
  Theorem YgCB {F}(s t:state 64 F)ev rec tail origin stack n:nested_frames origin stack((ev,rec)::tail) ->YaH s ev rec tail ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yei s t ev rec ->Ygv s ev rec=1 ->spendable t ev<=spendable s ev ->Ye5 s n ->exists next,Ye5 t next/\next<=n.
Proof.
intros Nest(Es&Rs&Spill)Et Rt Obs On Drop Input.
destruct(YaL _ _ _ Nest)as((_&Gap&_) &_).
assert(High:YWN tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaL _ _ _ Old)as(G&_);exact(YbUT parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Yg1 t tail=Yg1 s tail).
{ apply(Y6T s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Yqs s t ev rec _ _ Spill(proj1(YqG _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Yg1 s((ev,rec)::tail)).
{ apply(YE5 s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(P:Ye5 t(Yg1 t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
exists(Yg1 t((ev,rec)::tail));split;[exact P|].
rewrite N.
change(spendable t ev+1+Ygv t ev rec+Yg1 t tail<=spendable s ev+1+Ygv s ev rec+Yg1 s tail).
assert(Bit:Ygv t ev rec<=1)by(unfold Ygv;destruct(_&&_)%bool;lia).
lia.
Qed.
End QbSf.
Module QbSg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSX QbSe QlR QbSV Qhn Qep QzC QbSf QbI7 QbSd QcI Qgz Ql9 QbW Qem QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QaG QbE Qcm Qbq QaR QQ QaH Qbz Qb6 Qbd QhK Qgk Qac Qaz QlQ QJ Qab Qaj QY QVQ QN QG Qap Qf3 Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Definition YgCC {F}(start:state 64 F)byte:Prop:=forall s t ev rec,reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w byte)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Yae s ev ->YZ s ->forall origin,Yln origin ->Yj s=Yj origin ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\YdK t ev/\spendable t ev<=spendable s ev.
Lemma YgCD input ctxt s0 k rev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YgCC start(YMO rev).
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin _ _ Run.
split;[exact(YfNY input ctxt s0 k s t rev ev rec D At Fetch Ms Fr Gap(proj1 Live)Buf Arena Run)|].
split;[exact(YffH start s t rev ev rec M At Fetch Ms Fr Gap Live Buf Arena Run)|].
exact(YgBS start s t rev ev rec M At Fetch Ms Fr Gap Live Buf Arena Run).
Qed.
Lemma YgCE {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yb8 s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->YbZ start s ->YZ s ->YDy s base credit ->credit<=30000002 ->source_work YE YR(dec_clock s)=Some j ->~YbH(dec_clock s)t j ->eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->YgCC start(w2n b) ->YCn t base/\YFY s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfe s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Ykm _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(YlZ(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdK s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybj(YaX(dec_clock s))pc)in*.
destruct(Rule en u ev rec Caller Fetch Ms Fr Gap(conj Live Aligned)Buf Arena s(ex_intro _ base(ex_intro _ credit(conj Meter Limit)))eq_refl Call)as((Next&Keep) &Len&Pay).
destruct(proj1(YeA u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
assert(Obs:Yei s t ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a A). }
split.
- refine(YgBa s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(YsK u t ev Len);now rewrite(f_equal(@memory 64 _)End:memory t=memory u).
- intros _ _ _ _ _.
destruct(YDa(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgCB s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yj t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
Definition YgCF:=filter(fun v=>negb((v=?243)||(v=?253)))YgBt.
Lemma YgCG:YgCF= [32;49;55;57;59;60;62;63;71;84;85;93;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. unfold YgCF;rewrite YgBu;reflexivity. Qed.
Definition YgCH {F}(bytes:list N)(s t:state 64 F)j:Prop:=YbH s t j \/exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ List.In(w2n b)bytes.
Definition YgCI {F} (bytes:list N)(start head:state 64 F)cut:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDy x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->YgCH bytes(dec_clock x)y j ->YCn y base/\YFY x y credit.
Theorem YgCJ {F}(start head:state 64 F)cut bytes(test:N->bool):mapped start ->reached QG.entry_call start driver head -> (forall v,List.In v bytes ->test v=true ->YgCC start v) ->YgCI(filter(fun v=>negb(test v))bytes)start head cut ->YgCI bytes start head cut.
Proof.
intros M Root Rule Rest x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Rest x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as H.
destruct(classical_dec(YbH(dec_clock x)y j))as[Done|NC];[exact(H(or_introl Done))|].
destruct Pending as[Done|(pc&b&Pc&Fetch&Byte)];[contradiction|].
destruct(test(w2n b))eqn:C.
- pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head x Prefix))as At.
exact(YgCE start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch(Rule _ Byte C)).
- apply H;right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
apply filter_In;split;[exact Byte|now rewrite C].
Qed.
Definition YgCK {F}:=@YgCI F YgCF.
Theorem YgCL input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->YgBV x) ->YgCK start head cut ->YgBM start head cut.
Proof.
intros D start M Root Block Steps.
apply(YgCA input ctxt s0 k head cut D M Root Block).
change(YgCI YgBt start head cut).
refine(YgCJ start head cut YgBt(fun v=>(v=?243)||(v=?253))M Root _ Steps).
intros v _ Test;apply orb_true_iff in Test as[T|T];apply N.eqb_eq in T;subst v.
- exact(YgCD input ctxt s0 k false D M).
- exact(YgCD input ctxt s0 k true D M).
Qed.
End QbSg.
Module QbSh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlR QbSV QbSW Qhn QLz QzC QbI8 QbI7 QbSg QZ Qaw Qe0 Qan Qem QaF Qaa Qa4 Qao QbE Qns QmA QCS QXL Qbn Qbq QaR QQ QaH Qbd QJ QN QG Qar Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Lemma YgCM {F}(start e y:state 64 F)ev rec o:mapped start ->reached QG.entry_call start Ysn e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yae e ev ->YZ e ->Y5Q e ->Yid e ev rec ->evaluate(Ysn,e)=(o,y) ->YaZ o ->Yik e y ev rec.
Proof.
intros M Root Me Fr Gap Rlo Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YgBT start e y ev rec hp0 Yc1 Yc0 _ o(proj1 M)Root Me Fr Gap Rlo(fun x z E=>YnH e x z ev rec E) (YffK _ e ev rec Me Fr Gap) (Y10 start e ev rec M Fr Gap)_ Ptr Hf Hlim Ste Pde As Ap Sp Pf(conj Live(N.le_refl _)) (proj1 Live)Buf Arena Run Flow).
intros x z Limit G Keep Sx Sz((_&L) &B).
change(w2n Yy)with scratchStart in Limit.
assert(Cells:forall i,i<=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply Keep;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(YsK x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YO2 x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.
Lemma YgCN input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YgCC start 32.
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin _ _ Run.
pose proof(YcS s ev rec(proj1 Live))as Low.
pose proof(YUi start s M(Qaw.Yac guestAst _ s0 D)At)as Ready.
split;[exact(YfWX input ctxt s0 k s t ev rec D At Fetch Ms Fr Gap Low(proj1 Live)Buf Arena Ready Run)|].
pose proof(YffG start s t _ _ _ YfWT YfWS At Fetch Ms Run)as Hit.
set(e:=set_locals FEMPTY(dec_clock(YaY s(n2w 32))))in*.
pose proof(YgCM start e)as K.
assert(Body:forall o y,evaluate(Ysn,e)=(o,y) ->YaZ o ->Yik e y ev rec)by(intros o y;exact(K y ev rec o M Hit Ms Fr Gap Low Buf Arena Ready Live)).
split.
- refine(proj2(Yff8 s t ev rec _ _ _ YfWT YfWS _ Fetch Ms Fr Gap Live Run)).
intros o y E F;exact(proj1(Body o y E F)).
- refine(YgBR s t ev rec _ _ _ YfWT YfWS _ Fetch Ms Fr Gap Run).
intros o y E F;destruct(Body o y E F)as((L&_) &B);exact(conj L B).
Qed.
Definition YgCO:=filter(fun v=>negb(v=?32))YgCF.
Lemma YgCP:YgCO= [49;55;57;59;60;62;63;71;84;85;93;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. unfold YgCO;rewrite YgCG;reflexivity. Qed.
Definition YgCQ {F}:=@YgCI F YgCO.
Theorem YgCR input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->YgBV x) ->YgCQ start head cut ->YgBM start head cut.
Proof.
intros D start M Root Block Steps.
apply(YgCL input ctxt s0 k head cut D M Root Block).
refine(YgCJ start head cut YgCF(fun v=>v=?32)M Root _ Steps).
intros v _ Test;apply N.eqb_eq in Test;subst v;exact(YgCN input ctxt s0 k D M).
Qed.
End QbSh.
Module QbSi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QlR QbSU QbSV QbSh Qhn Qep QLz QzC QbI8 QbI7 QbSg QbDO QZ Ql8 Qe0 Qem QaF Qaa Qa4 Qao QbE Qbn Qbq QaR QQ QbCr Qnu QaH Qbd QJ QN QG Qmp Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Lemma YgCS {F}(start e y:state 64 F)ev rec cur gas o:mapped start ->reached QG.entry_call start YOR e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yid e ev rec ->evaluate(YOR,e)=(o,y) ->YaZ o ->Yik e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YgBO start e y YOR YfNb ev rec _ o rdc_copy_checked(proj1 Cs)Root M Fr Gap(fun x z E=>YnH e x z ev rec E) (YffK _ e ev rec M Fr Gap) (Y10 start e ev rec Cs Fr Gap)_ _(conj Live(N.le_refl _))(proj1 Live)Buf Arena Run Flow).
- intros q Mark x r z At Bx Body Fl;exact(YfNn e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz((_&L) &B).
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo&Hi).
assert(Cells:forall i,i<=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply W;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(YsK x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YO2 x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.
Lemma YgCT input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YgCC start 62.
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin Meter Eq Run.
pose proof(YcS s ev rec(proj1 Live))as Low.
destruct(Yvw s ev Buf Arena(proj1(YrF origin s Meter Eq)ev(proj1(proj1(proj1 Live)))))as(Lc&Gc&Gc2&Alc&Rfc).
split;[exact(YfNv input ctxt s0 k s t ev rec _ _ D At Fetch Ms Fr Gap(proj1 Live)Buf Arena Lc Gc Gc2 Alc Rfc Run)|].
pose proof(YffG start s t _ _ _ rdc_nullary rdc_lookup At Fetch Ms Run)as Hit.
set(e:=set_locals FEMPTY(dec_clock(YaY s(n2w 62))))in*.
pose proof(YgCS start e)as K.
assert(Body:forall o y,evaluate(YOR,e)=(o,y) ->YaZ o ->Yik e y ev rec)by(intros o y;exact(K y ev rec _ _ o M Hit Ms Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live)).
split.
- refine(proj2(Yff8 s t ev rec _ _ _ rdc_nullary rdc_lookup _ Fetch Ms Fr Gap Live Run)).
intros o y E F;exact(proj1(Body o y E F)).
- refine(YgBR s t ev rec _ _ _ rdc_nullary rdc_lookup _ Fetch Ms Fr Gap Run).
intros o y E F;destruct(Body o y E F)as((L&_) &B);exact(conj L B).
Qed.
Lemma YgCU {F}(start e y:state 64 F)ev rec cur gas o:mapped start ->reached QG.entry_call start Ywy e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yid e ev rec ->evaluate(Ywy,e)=(o,y) ->YaZ o ->Yik e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YgBP start e y ev rec hp0 cur gas _ o(proj1 Cs)Root M Fr Gap Rlo(fun x z E=>YnH e x z ev rec E) (YffK _ e ev rec M Fr Gap) (Y10 start e ev rec Cs Fr Gap)_ Lc Gc Gc2 Alc Rfc Ptr High(conj Live(N.le_refl _))(proj1 Live)Buf Arena Run Flow).
- intros x z Gl W Sx Sz((_&L) &B).
assert(Cells:forall i,i<=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply W;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(YsK x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YO2 x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.
Lemma YgCV input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YgCC start 94.
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin Meter Eq Run.
pose proof(YcS s ev rec(proj1 Live))as Low.
destruct(Yvw s ev Buf Arena(proj1(YrF origin s Meter Eq)ev(proj1(proj1(proj1 Live)))))as(Lc&Gc&Gc2&Alc&Rfc).
split;[exact(YfU2 input ctxt s0 k s t ev rec _ _ D At Fetch Ms Fr Gap Low(proj1 Live)Buf Arena Lc Gc Gc2 Alc Rfc Run)|].
pose proof(YffG start s t _ _ _ mcopy_nullary mcopy_lookup At Fetch Ms Run)as Hit.
set(e:=set_locals FEMPTY(dec_clock(YaY s(n2w 94))))in*.
pose proof(YgCU start e)as K.
assert(Body:forall o y,evaluate(Ywy,e)=(o,y) ->YaZ o ->Yik e y ev rec)by(intros o y;exact(K y ev rec _ _ o M Hit Ms Fr Gap Low Buf Arena Lc Gc Gc2 Alc Rfc Live)).
split.
- refine(proj2(Yff8 s t ev rec _ _ _ mcopy_nullary mcopy_lookup _ Fetch Ms Fr Gap Live Run)).
intros o y E F;exact(proj1(Body o y E F)).
- refine(YgBR s t ev rec _ _ _ mcopy_nullary mcopy_lookup _ Fetch Ms Fr Gap Run).
intros o y E F;destruct(Body o y E F)as((L&_) &B);exact(conj L B).
Qed.
Definition YgCW:=filter(fun v=>negb((v=?62)||(v=?94)))YgCO.
Lemma YgCX:YgCW= [49;55;57;59;60;63;71;84;85;93;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. unfold YgCW;rewrite YgCP;reflexivity. Qed.
Definition YgCY {F}:=@YgCI F YgCW.
Theorem YgCZ input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->YgBV x) ->YgCY start head cut ->YgBM start head cut.
Proof.
intros D start M Root Block Steps.
apply(YgCR input ctxt s0 k head cut D M Root Block).
refine(YgCJ start head cut YgCO(fun v=>(v=?62)||(v=?94))M Root _ Steps).
intros v _ Test;apply orb_true_iff in Test as[T|T];apply N.eqb_eq in T;subst v.
- exact(YgCT input ctxt s0 k D M).
- exact(YgCV input ctxt s0 k D M).
Qed.
End QbSi.
Module QbSj.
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
Import Qq0 Q1V QNz QBj QT Ql8 QU QbW QiH Qaa Qao QbE Qzn QaU Qbn QQ QzB Qbb Qbd Qff QhK Qac Qaq QJ QbD Qaj Qbu QY QN QG QdS QHJ QGa Qmp Qak Qo3 Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YgCa {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop)o:Yjp mark(effect_function(YfO0 w)5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(YAl f=true \/f=strlit "charge_gas") ->YN site f args ->YcR body e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydc u ->mapped u ->P u ->YaB u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->YjC e x ev rec ->evaluate(q,x)=(r,z) ->YaZ r ->globals z=globals x/\YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall site args x p ls rt r z,reached body e site x ->YN site w args ->YjC e x ev rec ->QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->globals z=globals x/\YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall x z,globals z=globals x ->YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->P e ->YaB e ev rec ->Yae e ev ->YZ e ->evaluate(body,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDJ e x z ev rec D Bx))).
refine(proj1(YBB body e Q T _(YpZ _ _ Q T(YfO0 w)_ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfO0,YX8 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkT body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGu Look)as ->.
exact(Y6j(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkT body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkT body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO6 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRd _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkE 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G&W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:YjC e z ev rec)by(apply(Y7Y e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:YjC e z ev rec)by(apply(Y7Y e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
End QbSj.
Module QXW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QlR QbSi QbSV Qhn Qep QLz QzC QbI8 QbSg QeO QbSj QV5 QZ Ql8 Qf6 QbW Qem QaF Qaa Qa4 Qao QbE QaU Qbn QTJ Qbq QaR QQ QaH Qbd Qac Qaz QJ Qaj QY QN QG Qap Qmp QfN Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Lemma YgCb {F}(start e y:state 64 F)ev rec cur gas bs o:mapped start ->reached QG.entry_call start YH8 e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->Yid e ev rec ->evaluate(YH8,e)=(o,y) ->YaZ o ->Yik e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YgCa start e y YH8(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked(proj1 Cs)Root M Fr Gap(fun x z E=>YnH e x z ev rec E) (YffK _ e ev rec M Fr Gap) (Y10 start e ev rec Cs Fr Gap)_ _ _(conj Live(N.le_refl _))(proj1 Live)Buf Arena Run Flow).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfNz e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz((_&L) &B).
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo&Hi).
assert(Cells:forall i,i<=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply W;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(YsK x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YO2 x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.
Lemma metered_dispatch {F}(s t:state 64 F)ev rec op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->Yik s z ev rec) ->evaluate(Yz,s)=(None,t) ->Yik s t ev rec.
Proof.
intros Fetch M Fr Gap Action Call.
set(en:=YaY s op)in*.
destruct(YaC YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as((Lz&Al) &Pay);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(QfN.exception_table_frame entry u ev rec err v Mz Empty Ev Cur Fr Gap Arg Body)as(_&Kept).
apply(YnH s u t ev rec(f_equal(@Yx _)End));split.
2:{ exact(N.le_trans _ _ _(YgBQ entry u ev rec err v Mz Fr Gap Lz Arg Body)Pay). }
split.
+exact(Y90 entry u ev rec err v Mz Fr Gap Lz Arg Body).
+apply(YsK z u ev Al);apply Kept.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq.
*cbn in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
*rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgCc input ctxt s0 k(data:bool):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YgCC start(if data then 55 else 57).
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin Meter Eq Run.
assert(Fetch':eval s Yaq=Some(ValWord(copy_code data)))by(destruct data;exact Fetch).
destruct(Yvw s ev Buf Arena(proj1(YrF origin s Meter Eq)ev(proj1(proj1(proj1 Live)))))as(Lc&Gc&Gc2&Alc&Rfc).
split;[exact(YfOD input ctxt s0 k s t data ev rec _ _ D At Fetch' Ms Fr Gap(proj1 Live)Buf Arena Lc Gc Gc2 Alc Rfc Run)|].
assert(Action:forall z r,evaluate(dispatcher,YaY s(copy_code data))=(r,z) ->Yah r ->Yik s z ev rec).
{ intros z r Step Flow.
apply(YfO9 s t data _ z r Ms Fetch' Run(fun x y E=>YnH s x y ev rec(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaZ o)by(destruct o;exact Good||contradiction).
destruct(YgCb start e y ev rec _ _(n2w 3)o M(reached_trans _ _ _ _ _ _ At Hit)(path_mapped _ _ _ _ Ms Hit)Fr Gap Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(Yry s e ev rec MG Live)Body Fl)as(L&Pay).
split;[exact L|].
rewrite(YO2 s e ev(Gs 64)(Gs 192))in Pay;exact Pay. }
destruct(metered_dispatch s t ev rec _ Fetch' Ms Fr Gap Action Run)as((_&Al) &Pay);exact(conj Al Pay).
Qed.
Definition YgCd:=filter(fun v=>negb((v=?55)||(v=?57)))YgCW.
Lemma YgCe:YgCd=YfS.
Proof. unfold YgCd;rewrite YgCX;reflexivity. Qed.
Definition YgCf {F}:=@YgCI F YfS.
Theorem YgCg input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->YgBV x) ->YgCf start head cut ->YgBM start head cut.
Proof.
intros D start M Root Block Steps.
apply(YgCZ input ctxt s0 k head cut D M Root Block).
unfold YgCf in Steps;rewrite<-YgCe in Steps.
refine(YgCJ start head cut YgCW(fun v=>(v=?55)||(v=?57))M Root _ Steps).
intros v _ Test;apply orb_true_iff in Test as[T|T];apply N.eqb_eq in T;subst v.
- exact(YgCc input ctxt s0 k true D M).
- exact(YgCc input ctxt s0 k false D M).
Qed.
End QXW.
Module QbSk.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Import QbDW QbAr.
Import QbDX QbDd Qbn Qi7 QU QQ Qao QaG.
Import Parameters.
Import QbDf Qac Qey QaG QU Qab.
Import finite_map alist.
Import list.
Theorem YgCh {F}(en x t:state 64 F)args ev r:mapped en ->YF x ev ->lreach log_body en(panLang.Call(Some(None,None))(strlit "log_append")args)x ->evaluate(panLang.Call(Some(None,None))(strlit "log_append")args,x)=(r,t) ->YaZ r ->exists u z log rv,Ya u(strlit "e")ev/\Ya u(strlit "log")log/\mapped u/\ Yj u=Yj x/\evaluate(Yh guestFn_log_append,u)=(Some(panSem.Return rv),z) /\Yj t=Yj z.
Proof.
intros M Ev At Run Flow.
pose proof(Yaa _ _ _ _ At)as R;pose proof(path_mapped _ _ _ _ M R)as X.
pose proof(Yf2 _ _ _ _ _ _ At(conj eq_refl eq_refl))as Sites.
change(List.In args[[Var Global(strlit "ev");Var Local(strlit "log")]])in Sites;destruct Sites as[<-|[]].
destruct(YfPi x t _ _ r(proj1 X) (or_intror(or_intror(or_introl eq_refl)))Run Flow)as(body&ls&rt&rv&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold YF in Ev;rewrite Ev in Args.
destruct(FLOOKUP(locals x)(strlit "log"))as[value|]eqn:Read;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 X:code x=Yi),Fn in Look.
destruct(_&&_)%bool eqn:B in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as(_&Sh);apply bool_decide_spec in Sh.
assert(Shv:One=shape_of value)by(inversion Sh as[|? ? ? ? ? Tail];subst;inversion Tail;subst;assumption).
destruct value as[[log]|fields|name fields];cbn[shape_of]in Shv;try discriminate Shv.
lazymatch type of Exec with evaluate(_,?u)=_=>exists u,z,log,rv end.
split;[|split;[|exact(conj X(conj eq_refl(conj Exec eq_refl)))]];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QbSk.
Module QbSl.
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
Import QbAZ QbAD QZ QT QU QbB4 Qao QQ QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Definition YgCi {F}(en x:state 64 F)l(floor:N)(hp:word 64):Prop:=forall data cap,Yl x l 0=panSem.Word data ->Yl x l 16=panSem.Word(n2w cap) ->cap<dimword 64 -> (Yl en l 0=panSem.Word data/\Yl en l 16=panSem.Word(n2w cap)) \/ (floor<=w2n data/\w2n data+8*cap<=w2n hp/\2<=cap/\(3<=cap \/Yl en l 16=panSem.Word(n2w 1))).
Lemma YgCj {F}(s:state 64 F)l floor hp:YgCi s s l floor hp.
Proof. intros d c D C _;now left. Qed.
Lemma YgCk {F}(en s t:state 64 F)l floor hp top:YgCi en s l floor hp ->w2n hp<=w2n top -> (forall i,i=0 \/i=16 ->Yl t l i=Yl s l i) ->YgCi en t l floor top.
Proof.
intros O Grow Keep d c D C Small.
rewrite Keep in D,C by auto.
destruct(O d c D C Small)as[Old|(Low&Bound&Size)];[now left|right;split;[exact Low|split;[lia|exact Size]]].
Qed.
Lemma YgCl {F}(en s t:state 64 F)ev l floor hp stop P entry rv:mapped s ->YH ev ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yl s ev 88=panSem.Word l ->floor<=w2n hp ->YHm s ev l hp P ->YgCi en s l floor hp ->Yn t stop ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YgCi en t l floor stop.
Proof.
intros M Fe E Log L Low(data&n&c&H&Lim&V&Pos&Fit&Sl&Le&Span&_)O End Run.
pose proof Fe as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Size:16*c<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
pose proof V as(V0&V8&V16).
destruct(Yf6Y s t ev entry l data hp n c rv M H Lim Sl Pos Fit Span ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log L V Run)as((H0&_&H16) &_).
destruct(Yf8Q s t ev l hp n c rv M E L V8 V16 Fit Size H Lim Run)as(top&Ptr&Gain).
unfold Yn in Ptr,End;rewrite End in Ptr;injection Ptr as<-.
intros d cap D C Small.
rewrite H0 in D;injection D as<-.
destruct(n<?c)eqn:Spare.
- assert(H16':Yl t l 16=panSem.Word(n2w c))by exact H16.
assert(Ec:(n2w c:word 64)=n2w cap)by congruence.
apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by lia;subst cap.
destruct(O data c V0 V16 Small)as[Old|(Bound&Hi&Rest)];[now left|right;split;[exact Bound|split;[lia|exact Rest]]].
- assert(H16':Yl t l 16=panSem.Word(n2w(2*c)))by exact H16.
assert(Ec:(n2w(2*c):word 64)=n2w cap)by congruence.
apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by lia;subst cap.
right;split;[exact Low|split;[lia|split;[lia|]]].
destruct(N.eq_dec c 1)as[One|Big];[right|left;lia].
destruct(O data c V0 V16 ltac:(lia))as[(_&Cap)|(_&_&N&_)];[now rewrite One in Cap|lia].
Qed.
End QbSl.
Module QbSm.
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
Import QbB5 QZ QT QU Qgz Qaa QbB4 Qao QbDV QQ QN QbOZ QbFn Qae QbSl.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Definition log_guard {F}(en:state 64 F)ev rec l(floor:N)(P:word 64->Prop)(x:state 64 F):=Y5X en ev rec l x/\ FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\ FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ (forall a,P a ->memory x a=memory en a) /\ (forall i,i=112 \/i=168 \/i=176 ->Yl x ev i=Yl en ev i) /\ exists hp,floor<=w2n hp/\YgCi en x l floor hp/\YHm x ev l hp P.
Lemma YgCm {F}(en x t:state 64 F)ev rec l floor P:log_guard en ev rec l floor P x ->Y5X en ev rec l t ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") -> (forall a,P a ->memory t a=memory x a) -> (forall i,i=112 \/i=168 \/i=176 ->Yl t ev i=Yl x ev i) -> (forall i,i=0 \/i=8 \/i=16 ->Yl t l i=Yl x l i) -> (forall hp,Yn x hp ->w2n hp<=scratchStart ->exists stop,Yn t stop/\w2n hp<=w2n stop<=scratchStart) ->log_guard en ev rec l floor P t.
Proof.
intros(_&B&T&Keep&Slots&hp&Low&Origin&St)Meter Bs Ts Mem K Header Grow.
pose proof St as(_&_&_&H&Hi&_).
destruct(Grow hp H Hi)as(stop&Ptr&R).
split;[exact Meter|rewrite Bs,Ts;split;[exact B|split;[exact T|split]]].
- intros a A;rewrite Mem by assumption;auto.
- split;[intros i I;rewrite K by assumption;auto|].
exists stop;split;[lia|split].
+exact(YgCk en x t l floor hp stop Origin(proj1 R) (fun i I=>Header i ltac:(tauto))).
+exact(YfZr x t ev l hp stop P P St Ptr R(fun _ A=>A)Header).
Qed.
Lemma YgCn {F}(en s t:state 64 F)ev rec l floor P entry rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->log_guard en ev rec l floor P s ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->log_guard en ev rec l floor P t.
Proof.
intros M Fe Gap E Log(Meter&B&T&W&Slots&hp&Low&Origin&St)Run.
pose proof Meter as((_&_&_&L) &_).
pose proof Fe as(_&Top&_).
destruct(YfBr s t ev entry l hp rv P M Top E Log L St Run)as(stop&Storage&_&Growth&_&Keep).
split;[exact(YfzY en s t ev rec l entry rv M Fe Gap E Log Meter Run)|].
rewrite(YfP1 s t _(strlit "bs")(proj1 M)ltac:(cbn;tauto)Run), (YfP1 s t _(strlit "ts")(proj1 M)ltac:(cbn;tauto)Run).
split;[exact B|split;[exact T|split]].
- intros a A;rewrite Keep by(now left);auto.
- split.
2:{ exists stop;split;[lia|split;[|exact Storage]].
pose proof Storage as(_&_&_&End&_).
exact(YgCl en s t ev l floor hp stop P entry rv M Fe E Log L Low St Origin End Run). }
intros i I;rewrite<-(Slots i I);unfold Yl;apply Keep;right.
change scratchEnd with 2965299200 in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbSm.
Module QbSn.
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
Import Qbw QeU Qq0 QZ QT QiH Qaa Qao Qb9 Qzn QCS QAe QbDX QQ Qbz Qax QhK Qac QeL Qaq QJ QbD QY QN QG Qkj Qak Qad QbSm QbOa QLm Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YgCo {F}(start en:state 64 F)ev rec l floor(P:word 64->Prop): (forall a,P a ->w2n a+8<=floor) ->floor<=scratchStart ->mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,YfPF f=true ->YN site f args ->YcR(Yh guestFn_op_log)en(log_guard en ev rec l floor P)site f args.
Proof.
intros Below Bound Ms Root M Fe Gap site f args B Here x p ls rt r t At Guard Enter Body Fl.
pose proof Guard as(Meter&_).
pose proof Meter as((Sx& (Low&Own) &Pl&L) &Bf&Ba&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Yfza start en ev rec l Ms Root M Fe Gap site f args B Here x p ls rt r t At Meter Enter Body Fl)as Mt.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Own as(l0&d&n&c&LL&_&_&Top&_);rewrite L in LL;injection LL as<-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Header:forall i,i<=16 ->w2n(l+n2w i)%w=w2n l+i)by(intros;apply Yo;pose proof(w2n_lt ev);lia).
assert(Same:memory t=memory x/\globals t=globals x ->log_guard en ev rec l floor P t).
{ intros(Mem&G);eapply(YgCm en x t ev rec l floor P Guard Mt);try now rewrite G.
- intros;now rewrite Mem.
- intros;unfold Yl;now rewrite Mem.
- intros;unfold Yl;now rewrite Mem.
- intros h H R;exists h;unfold Yn;rewrite G;split;[exact H|lia]. }
assert(Stack:YcP f=true ->log_guard en ev rec l floor P t).
{ intros Se.
destruct(YEH _ en x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_&Keys&Heap).
apply(YgCm en x t ev rec l floor P Guard Mt).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a A;apply Heap;specialize(Below a A);lia.
- intros i I.
assert(K:YmS ev rec(ev+n2w i)%w).
{ split;[right;rewrite Off by lia;lia|intros j J E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J;intuition lia);cbn in J;intuition lia]. }
assert(Bank:YuS x ev(ev+n2w i)%w).
{ intros base cap H T.
destruct(proj1 Sx)as(_&_&_&base' &sp&cap' &fp&top&B1&_&B2&_&_&_&Fit&_).
rewrite H in B1;rewrite T in B2;injection B1 as<-;injection B2 as<-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(YDC _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
- intros i I;specialize(Header i ltac:(lia)).
assert(K:YmS ev rec(l+n2w i)%w).
{ split;[right;lia|intros j J E;apply(f_equal w2n)in E;rewrite Header,Off in E by(cbn in J;intuition lia);lia]. }
assert(Bank:YuS x ev(l+n2w i)%w).
{ intros base cap H T;destruct(Pl base cap H T);lia. }
exact(proj2(proj2(YDC _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
- intros h H R;exists h;unfold Yn;rewrite Keys by(cbn;tauto);split;[exact H|lia]. }
apply Ym0 in B;cbn in B.
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- apply Stack;reflexivity.
- exact(Same(YAm x t _ args p ls rt r YfOo(proj1 Mx)Enter Body)).
- apply Stack;reflexivity.
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfOW _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Yez Look)as(bytes& -> &Arg& ->).
destruct(YdX(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&Ptr&Grow&Hi&_&Mem&G).
apply(YgCm en x t ev rec l floor P Guard Mt).
+rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|];[discriminate|reflexivity].
+rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|];[discriminate|reflexivity].
+intros;rewrite Mem;reflexivity.
+intros;unfold Yl;rewrite Mem;reflexivity.
+intros;unfold Yl;rewrite Mem;reflexivity.
+intros h H R;change(Yn x h1)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists(Yab h bytes);split;[unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[|Ne];[reflexivity|contradiction Ne;reflexivity]|].
change scratchStart with(w2n Yy)in*;specialize(Grow R);lia.
- set(u:=set_locals ls(dec_clock x))in*.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(YsH start u(proj1 Ms)Hit)as(amount&Arg&Small).
destruct(Yqo u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Keys&Hz&Heap).
apply(YgCm en x t ev rec l floor P Guard Mt).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros a A;apply Heap;specialize(Below a A);lia.
+intros i I;unfold Yl;apply Hz;[rewrite Off by lia;lia|..];intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
+intros i I;unfold Yl;apply Hz;[rewrite Header by lia;lia|..];intro E;apply(f_equal w2n)in E;rewrite Header,Off in E by lia;lia.
+intros h H R;exists h;unfold Yn;rewrite Keys by(cbn;tauto);split;[exact H|lia].
- exact(Same(YAm x t _ args p ls rt r YfOp(proj1 Mx)Enter Body)).
- apply Stack;reflexivity.
Qed.
End QbSn.
Module QbSo.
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
Import Qzq QbOZ QbOa QtO QLz QXW QZ QT QU Ql9 Qe0 QdU Qem QaF Qaa Qao QaG QbE QaU Qbn QbDh QbDk QbDU QQ Qbz Qbd QbSk QJ QbD Qab Qaj QaS QgH QY QN QG Qf3 QdS Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgCp {F}(en x t:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->globals t=globals x -> (forall a,scratchStart<=w2n a ->memory t a=memory x a) ->Y5X en ev rec l x ->Y5X en ev rec l t.
Proof.
intros Fe Gap G K((Sx&Logs) &Buf&Arena&Obs&Gas).
pose proof(YcS x ev rec Sx)as Low.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(YdzQ x t ev rec Fe Gap G(fun a B=>K a ltac:(lia))Sx)as St.
destruct(YfOy x t ev Fe G K Buf Arena)as(Bt&At).
split;[split;[exact St|]|split;[exact Bt|split;[exact At|split]]].
- apply(YfzZ x t ev rec l Fe Logs);[intros i I;apply K;rewrite Off by(cbn in I;intuition lia);lia|intros a H;apply K;lia].
- intros a A;rewrite K;[exact(Obs a A)|].
destruct A as([(i&H& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- refine(YqF en x t ev rec Gas St _);intros i H;apply K;rewrite Off by lia;lia.
Qed.
Lemma YgCq {F}(start en:state 64 F)ev rec l nt gas height:mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YF en ev ->YZ en ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->Yej(Yh guestFn_op_log)en(Y5X en ev rec l)(Yh guestFn_op_log).
Proof.
intros Ms Root M Fe Gap Nt Bound Ev(hp&fp&sp& (H&_) & (_&Hi&_))Height G Gas.
assert(Al:YaK(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
apply(YfPt en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq _ _;exact(YgCp en x y ev rec l Fe Gap(f_equal snd Eq) (fun a _=>f_equal(fun m=>fst m a)Eq)).
- intros x y Eq _ _ Keep;exact(YgCp en x y ev rec l Fe Gap Eq(fun a A=>Keep a(or_intror A))).
- exact(Yfza start en ev rec l Ms Root M Fe Gap).
- intros x r y R Lx Run Flow.
destruct(YgCh en x y _ ev r M(proj1(proj1(proj1(proj1 Lx))))R Run Flow)as(u&z&entry&rv&E&Lg&Mu&Pre&Exec&Post).
assert(Lu:Y5X en ev rec l u)by(change(Y5X en ev rec l(Yj u));rewrite Pre;exact Lx).
change(Y5X en ev rec l(Yj y));rewrite Post;exact(YfzY en u z ev rec l entry rv Mu Fe Gap E Lg Lu Exec).
Qed.
Theorem YgCr {F}(start a out:state 64 F)root stack ev rec tail l op gas height:mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yae a ev ->YZ a ->Yl a ev 16=Word height ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->YdK a ev ->evaluate(Yz,a)=(None,out) ->YdO a out ev rec/\YdK out ev/\spendable out ev<=spendable a ev.
Proof.
intros Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
set(P:=fun z:state 64 F=>YdO a z ev rec/\Yik a z ev rec).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y SF(B&G);split;[exact(Ysj a x y ev rec(f_equal(@Yx _)SF)B)|exact(YnH a x y ev rec(f_equal(@Yx _)SF)G)]. }
set(en_d:=YaY a(n2w op)).
pose proof(YiG _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQ0 en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Ygk a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen&Pen&_).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yae en ev)by exact(Yee a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaI in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y5X en ev rec l en).
{ split;[exact(conj Sen(YfzX en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(YnH a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(YgCq start en ev rec l _ gas height Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaZ o)by(destruct o;[exact Fl|contradiction Fl]).
destruct(PP en o zz(reached_root _ _)L0 Body Lf)as((Sz&_) &_&_&Oz&Wz).
split;[split;[exact Sz|intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem)]|].
exact(YHr a en zz ev rec(YnH a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _)))Wz). }
split;[exact(Y7R a out ev rec _ Fetch M Fe Gap(fun z r E G=>proj1(Transfer z r E G))Call)|].
destruct(metered_dispatch a out ev rec _ Fetch M Fe Gap(fun z r E G=>proj2(Transfer z r E G))Call)as((_&L) &B).
exact(conj L B).
Qed.
End QbSo.
Module QbSp.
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
Import QZ QT QU Qem Qaa Qao QaG QbDh QQ Qbz Qbd QbSk QJ QbD Qab QaS QN QG Qar QbSm QbSn QbSo Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgCs {F}(en x t:state 64 F)ev rec l floor(P:word 64->Prop):YH ev ->w2n rec+104<=w2n ev ->(forall a,P a ->w2n a+8<=floor) ->globals t=globals x ->(forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory t a=memory x a) ->log_guard en ev rec l floor P x ->log_guard en ev rec l floor P t.
Proof.
intros Fe Gap Low G K Guard.
pose proof Fe as(Pf&Top&_);change scratchEnd with 2965299200 in Top.
pose proof Guard as(_&_&_&_&_&hp&_&_&St).
pose proof St as(d&n&c&_&_&_&_&_&Sl&Le&_).
apply(YgCm en x t ev rec l floor P Guard(YgCp en x t ev rec l Fe Gap G(fun a A=>K a(or_intror A))(proj1 Guard))).
- now rewrite G.
- now rewrite G.
- intros;apply K;left;auto.
- intros i I;unfold Yl;apply K;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;unfold Yl;apply K;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros h H R;exists h;unfold Yn;rewrite G;split;[exact H|lia].
Qed.
Lemma YgCt {F}(start en:state 64 F)ev rec l nt gas height hp(P:word 64->Prop):Yn en hp ->w2n hp<=scratchStart ->(forall a,P a ->w2n a+8<=w2n hp) ->mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YF en ev ->YZ en ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->Yej(Yh guestFn_op_log)en(log_guard en ev rec l(w2n hp)P)(Yh guestFn_op_log).
Proof.
intros H Hi Below Ms Root M Fe Gap Nt Bound Ev Arena Height G Gas.
assert(Al:YaK(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
apply(YfPt en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq _ _;exact(YgCs en x y ev rec l _ P Fe Gap Below(f_equal snd Eq) (fun a _=>f_equal(fun m=>fst m a)Eq)).
- intros x y Eq _ _ Keep;exact(YgCs en x y ev rec l _ P Fe Gap Below Eq Keep).
- exact(YgCo start en ev rec l _ P Below Hi Ms Root M Fe Gap).
- intros x r y R Lx Run Flow.
destruct(YgCh en x y _ ev r M(proj1(proj1(proj1(proj1(proj1 Lx)))))R Run Flow)as(u&z&entry&rv&E&Lg&Mu&Pre&Exec&Post).
assert(Lu:log_guard en ev rec l(w2n hp)P u)by(change(log_guard en ev rec l(w2n hp)P(Yj u));rewrite Pre;exact Lx).
change(log_guard en ev rec l(w2n hp)P(Yj y));rewrite Post;exact(YgCn en u z ev rec l _ P entry rv Mu Fe Gap E Lg Lu Exec).
Qed.
End QbSp.
Module QbSq.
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
Import QZ QT QU Qem Qao QaG QbDh QQ Qbz Qbd QbSk QJ QbD Qab QaS QN QG QbSm QbSn Qae QbSp QbDV QAt QaQ Qb4l.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgCu op:160<=op<=164 ->YTW(n2w op)=true.
Proof.
intros R;assert(op=160 \/op=161 \/op=162 \/op=163 \/op=164)by lia.
destruct H as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity.
Qed.
Definition YgCv(hp a:word 64):=w2n a+8<=w2n hp.
Lemma YgCw {F}(en x:state 64 F)ev rec tail l hp bs tx msg fence first owns:Y7 en bs tx msg fence first owns ->Yn en hp ->Yu1 en ev rec tail ->YfPm en hp bs tx msg owns ev rec tail l x ->log_guard en ev rec l(w2n hp)(YfP2 en hp bs tx msg owns tail)x ->YfP3 en x ev hp bs tx msg owns tail.
Proof.
intros Rt H Pen((_& (Act&_) &_&L) &_) (_&_&_&_&_&h&_&_&d&n&c&_&_& (Data&_&Cap) &Pos&_&_&_&End&Clear)l0 data count cap Slot(D&_&C)Fit Low.
rewrite L in Slot;injection Slot as<-.
rewrite Data in D;injection D as<-.
rewrite Cap in C;injection C as Eq.
assert(Small:cap<dimword 64/\c<dimword 64)by(pose proof(w2n_lt l);lia).
rewrite !N.mod_small in Eq by lia;subst cap.
split.
- destruct Act as(tab&keys&nodes&ord&max&size&stride&_&_&_&_&_&_&Cl).
destruct(proj2(Cl l d c L Data Cap(proj2 Small))Low(c-1)ltac:(lia))as((cursor&_&Bound&Limit) &_).
change(w2n cursor<=scratchStart)in Limit;lia.
- intros a A;exact(proj2(Clear a A)).
Qed.
Lemma YgCx {F}(start en:state 64 F)root stack ev rec tail l hp bs tx msg fence first owns nt gas height:mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->nested_frames root stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yn en hp ->w2n hp<=scratchStart ->Yu1 en ev rec tail ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YF en ev ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->Yej(Yh guestFn_op_log)en(fun x=>YfPm en hp bs tx msg owns ev rec tail l x/\ log_guard en ev rec l(w2n hp)(YfP2 en hp bs tx msg owns tail)x)(Yh guestFn_op_log).
Proof.
intros Ms Root M N Rt H Hi Pen Nt Bound Ev Height G Gas.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Al:YaK(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
pose proof(YfP4 en hp bs tx msg fence first owns ev rec tail Rt H Pen)as Below.
apply(YfPt en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq D B(L&W);split;[exact(YfPn en x y root stack hp bs tx msg owns ev rec tail l N Eq D B L)|].
exact(YgCs en x y ev rec l _(YfP2 en hp bs tx msg owns tail)Fe Gap Below(f_equal snd Eq) (fun a _=>f_equal(fun m=>fst m a)Eq)W).
- intros x y Eq D B Keep(L&W);split;[exact(YfPo en x y root stack hp bs tx msg fence first owns ev rec tail l N Rt H Pen Eq D B Keep L)|].
exact(YgCs en x y ev rec l _(YfP2 en hp bs tx msg owns tail)Fe Gap Below Eq Keep W).
- intros site f args B Here x p ls rt r t At(L&W)Enter Body Fl;split.
+exact(log_calls start en root stack ev rec tail l hp bs tx msg fence first owns(proj1 Ms)Root M N Rt H site f args B Here x p ls rt r t At L Enter Body Fl).
+exact(YgCo start en ev rec l _(YfP2 en hp bs tx msg owns tail)Below Hi Ms Root M Fe Gap site f args B Here x p ls rt r t At W Enter Body Fl).
- intros x r y R(L&Lx)Run Flow;split.
{ exact(YfPv en x y root stack ev rec tail l hp bs tx msg fence first owns r M N Rt H Pen R L(YgCw en x ev rec tail l hp bs tx msg fence first owns Rt H Pen L Lx)Run Flow). }
destruct(YgCh en x y _ ev r M(proj1(proj1(proj1(proj1(proj1 Lx)))))R Run Flow)as(u&z&entry&rv&E&Lg&Mu&Pre&Exec&Post).
assert(Lu:log_guard en ev rec l(w2n hp)(YfP2 en hp bs tx msg owns tail)u)by(change(log_guard en ev rec l(w2n hp)(YfP2 en hp bs tx msg owns tail)(Yj u));rewrite Pre;exact Lx).
change(log_guard en ev rec l(w2n hp)(YfP2 en hp bs tx msg owns tail)(Yj y));rewrite Post;exact(YgCn en u z ev rec l _(YfP2 en hp bs tx msg owns tail)entry rv Mu Fe Gap E Lg Lu Exec).
Qed.
End QbSq.
Module QbSr.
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
Import QbOZ QLz QZ QT QU Qe0 QdU Qem QaF Qaa Qao QbE QaU Qbn QbDk QQ Qbz Qbd QJ Qab Qaj QgH QY QN QG QdS Qar QbSm QbSo Qae QbSp QbB4 Qcn Qf6 QfN Qaz Qap QbSl.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YgCy {F}(a z:state 64 F)ev rec(hp:word 64) (Q:word 64->Prop):=Ya7 z ev rec/\ FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals a)(strlit "bs") /\ FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals a)(strlit "ts") /\ (forall c,Q c ->memory z c=memory a c) /\ (forall i,i=112 \/i=168 \/i=176 ->Yl z ev i=Yl a ev i) /\ exists stop,Yn z stop/\aligned 3 stop/\w2n hp<=w2n stop<=scratchStart.
Theorem Y8f {F}(start a out:state 64 F)root stack ev rec tail l op gas height(hp:word 64) (Q:word 64->Prop):YHm a ev l hp Q ->mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yae a ev ->YZ a ->Yl a ev 16=Word height ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->YdK a ev ->evaluate(Yz,a)=(None,out) ->YgCy a out ev rec hp Q.
Proof.
intros Storage Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Storage as(data&count&cap&H&Hi&_&_&_&_&_&_&Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c A;exact(proj1(Cells c A))).
set(P:=fun z:state 64 F=>YgCy a(Yj z)ev rec hp Q).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y)by(unfold P;intros x y E;now rewrite E).
set(en_d:=YaY a(n2w op)).
pose proof(YiG _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQ0 en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Ygk a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen&Pen&_).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yae en ev)by exact(Yee a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaI in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y5X en ev rec l en).
{ split;[exact(conj Sen(YfzX en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(YnH a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yn en hp)by(unfold Yn;rewrite G;exact H).
pose proof(YgCt start en ev rec l _ gas height hp Q Hen Hi Below Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaZ o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)Q en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgCj|]. change(YHm(Yj en)ev l hp Q);rewrite SFa;exact Storage. }
destruct(PP en o zz(reached_root _ _)Init Body Lf)as(((Sz&_) &_&Arena&_) &B&T&Keep&Slots&stop&Le&_&_&_&_&Hs&Lim&_).
destruct Arena as(h&fp&sp& (Hh&_) &_&_&_&_&_&Align&_).
unfold Yn in Hs;rewrite Hh in Hs;injection Hs as<-.
rewrite G in B,T;rewrite Mem in Keep;unfold Yl in Slots;rewrite Mem in Slots.
exact(conj(proj1 Sz)(conj B(conj T(conj Keep(conj Slots(ex_intro _ h(conj Hh(conj Align(conj Le Lim))))))))). }
destruct(YaC YE Yz a)as(kk&W).
destruct(Yg2 a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Transfer z _ Run Logic.I).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Mz:mapped z)by exact(YI _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(Yie u out exn(proj1 Mz)Er Handler)as(err&ls&v&rv& -> &Arg&Body&End).
set(entry:=set_locals ls(dec_clock u))in*.
assert(Pre:YgCy a entry ev rec hp Q)by exact(Transfer z _ Run eq_refl).
destruct Pre as((Ev&Cur&Empty&_) &B&T&Keep&Slots&stop&Hs&Align&Bounds).
destruct(YoY entry v ev rec err rv(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Body)as(Keys&Words).
pose proof(YcS a ev rec(proj1 Lx))as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(MemO:memory out=memory v)by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals v)by exact(f_equal(@globals 64 F)End).
split;[exact(proj1(proj1(proj1(YgCr start a out root stack ev rec tail l op gas height Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call))))|].
rewrite GO,(Keys(strlit "bs")ltac:(cbn;tauto)),(Keys(strlit "ts")ltac:(cbn;tauto)).
split;[exact B|split;[exact T|split]].
+intros c A;rewrite MemO,Words;[exact(Keep c A)|].
specialize(Below c A);split;[intros i I E;subst c;rewrite Off in Below by(cbn in I;intuition lia);lia|intros ->;lia].
+split.
*intros i I;rewrite<-(Slots i I);unfold Yl;rewrite MemO;apply Words;split.
-- intros j' J' E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J';intuition lia);cbn in J';intuition lia.
-- intro E;apply(f_equal w2n)in E;rewrite Off,R32 in E by lia;lia.
*exists stop;split;[unfold Yn;rewrite GO,Keys by(cbn;tauto);exact Hs|exact(conj Align Bounds)].
Qed.
End QbSr.
Module QpA.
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
Import QbOZ QLz QZ QT QU QdU Qem QaF Qao QaG QbE QaU Qbn QbDh QbDk QQ Qbz Qbd QJ Qab Qaj QgH QY QN QG QdS Qar QbSm Qae QbB4 Qf6 Qaz Qap QbDV QaQ QAt QbSq QeC QbDT QbF4 QsY Qky QGK Qo9 QbSl.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YgCz {F}(x:state 64 F):Prop:=forall ev,YF x ev ->forall l data,Yl x ev 88=panSem.Word l ->Yl x l 0=panSem.Word data ->scratchStart<=w2n data.
Lemma YgD0 {F}(s:state 64 F)ev rec tail l hp:xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart ->YgCz s ->YHm s ev l hp(YgCv hp).
Proof.
intros(((E&_) &_) & ((tab&keys&nodes&ord&max&size&stride&_&_&_& (l0&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_) &_) &_&L)H Hi Ready.
rewrite L in Slot;injection Slot as<-.
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
specialize(Ready ev E l data L(proj1 Vec)).
unfold YgCv;intros;lia.
Qed.
Theorem YgD1 {F}(start a out:state 64 F)root stack ev rec tail l op gas height bs tx msg fence first hp:Ycx a bs tx msg fence first((ev,rec)::tail) ->Yn a hp ->w2n hp<=scratchStart -> (forall en owns,Yj en=Yj a ->Y7 en bs tx msg fence first owns ->Yu1 en ev rec tail ->YHm en ev l hp(YfP2 en hp bs tx msg owns tail)) ->mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yae a ev ->YZ a ->Yl a ev 16=Word height ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->YdK a ev ->evaluate(Yz,a)=(None,out) ->rj_inv a ev rec tail l bs tx msg fence first out/\Yae out ev.
Proof.
intros C H Hi Storage Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z/\Yae z ev).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y SF(I&B);split;[exact(Yj0 x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(Yae(Yj y)ev);rewrite SF;exact B. }
set(en_d:=YaY a(n2w op)).
pose proof(YiG _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQ0 en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Ygk a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen&Pen&_).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yae en ev)by exact(Yee a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaI in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y5X en ev rec l en).
{ split;[exact(conj Sen(YfzX en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(YnH a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yn en hp)by(unfold Yn;rewrite G;exact H).
pose proof(YiH a en _ _ _ _ _ _ Mem G Dom Be C)as(owns&Ren&Res).
pose proof(YgCx start en root stack ev rec tail l hp bs tx msg fence first owns _ gas height Ms Root Men N Ren Hen Hi Pen Nt Nb Ev H16e G64e Gas)as PP.
pose proof(YfPw en hp bs tx msg fence first owns ev rec tail l Xen Bfen Baen Ren Hen)as Base.
assert(Lf:YaZ o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)(YfP2 en hp bs tx msg owns tail)en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgCj|]. exact(Storage en owns SFa Ren Pen). }
destruct(PP en o zz(reached_root _ _)(conj Base Init)Body Lf)as((Xz&Bfz&Baz& (Fz&Ff) &Kb&Kt&Dz&Bez&stop&Hst&Ast&Sp) & (_&_&_&Oz&_) &_).
split;[split;[exact Xz|split]|exact Bfz].
- apply(YfOm en zz hp stop bs tx msg fence first((ev,rec)::tail)owns Ren Res);[|exact Hen|exact Hst|exact Ast|exact Sp|exact Kb|exact Kt|exact Dz|exact Bez|exact Fz|exact Ff].
pose proof Pen as(ActE&TlE&_).
intros pp qq[E|I];[injection E as<- <-;exact ActE|exact(TlE pp qq I)].
- intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem). }
destruct(YaC YE Yz a)as(kk&W).
destruct(Yg2 a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(Pcl z u eq_refl(Transfer z _ Run eq_refl))as((Xu&Cu&Ou) &Bu).
assert(Mu:mapped u)by exact(YI _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split;[exact(YfXX a u out root stack ev rec tail l bs tx msg fence first exn Mu N Xu Cu Ou Er Handler)|].
destruct(Yie u out exn(proj1 Mu)Er Handler)as(err&ls&z' &v& -> &Arg&Body&End).
pose proof Xu as(((Evu&Curu&Emu&_) &_&_) &_).
change(Yae(Yj out)ev);rewrite End.
exact(YdcY(set_locals ls(dec_clock u))z' ev rec err v Mu Emu Evu Curu Fe Gap Arg Body Bu).
Qed.
Theorem YgD2 {F}(start a out:state 64 F)root stack ev rec tail l op gas height bs tx msg fence first hp:Ycx a bs tx msg fence first((ev,rec)::tail) ->YHm a ev l hp(YgCv hp) ->mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yae a ev ->YZ a ->Yl a ev 16=Word height ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->YdK a ev ->evaluate(Yz,a)=(None,out) ->rj_inv a ev rec tail l bs tx msg fence first out/\Yae out ev.
Proof.
intros C Storage.
pose proof Storage as(d&n&c&H&Hi&_).
refine(YgD1 start a out root stack ev rec tail l op gas height bs tx msg fence first hp C H Hi _).
intros en owns Eq Rt Pen.
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Eq;exact H).
assert(St:YHm en ev l hp(YgCv hp))by(change(YHm(Yj en)ev l hp(YgCv hp));rewrite Eq;exact Storage).
destruct St as(data&count&cap&_&_&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;split;[exact Ptr|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros q Q;exact(Clear q(YfP4 en hp bs tx msg fence first owns ev rec tail Rt Ptr Pen q Q)).
Qed.
End QpA.
Module Qnd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qjl QbST QmI QeO Qos QcI Qas Qa4 QaR QaH Qcm QaJ Qbq.
Open Scope N_scope.
Section Coupled.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Read:=(YgBG bs pl rows n bo arr tx log builder msg fence first head).
Local Abbreviation Pack:=(fun cut=>YgB7 start head cut bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Sep:=(Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YBa cut:Prop:=forall pre,driver_prefix head pre ->Yan Yar pre=true ->cut<clock pre ->Sep pre/\YbZ start pre/\Yfj bs pl rows n bo arr tx log builder msg fence first(dec_clock pre).
Definition YgD3 lower:Prop:=forall cut,lower<=cut ->YBa cut ->Pack cut/\Read cut.
  Theorem YgD4 lower: (forall cut,lower<=cut ->Pack cut ->forall pre,driver_prefix head pre ->Yan Yar pre=true ->cut<=clock pre ->Sep pre/\YbZ start pre) -> (forall cut,lower<=cut ->Read cut ->forall pre,driver_prefix head pre ->Yan Yar pre=true ->cut<=clock pre ->YuC bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)) ->YgD3 lower ->Pack lower/\Read lower.
Proof.
intros Packets Reads Steps.
assert(Ind:forall d cut,lower<=cut ->clock head<=cut+d ->Pack cut/\Read cut).
{ induction d as[|d IH]using N.peano_ind;intros cut Lo Bound;apply(Steps cut Lo);intros pre Prefix On High.
- pose proof(Yay _ _ _ _(Ycl head pre Prefix));lia.
- assert(Next:lower<=cut+1)by lia.
assert(Time:cut+1<=clock pre)by lia.
destruct(IH(cut+1)Next ltac:(lia))as(W&R).
destruct(Packets _ Next W pre Prefix On Time)as(S&B).
exact(conj S(conj B(Yg9V start pre bs pl rows n bo arr tx log builder msg fence first(Reads _ Next R pre Prefix On Time)B))). }
apply(Ind(clock head));lia.
Qed.
End Coupled.
End Qnd.
Module QbSs.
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
Import QN Qaa QZ Qao.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QeC QfB Qau QaK QJD QbSr QbB4 QUD QeG QdH QqO Qjm Qb0 QDX Qfk Qat QaT QcN Qbu.
Import ListNotations.
Lemma YgD5 {F}(s:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:YcF s ev rec ->Yl s ev 88=panSem.Word l ->Yko s bs tx msg fence first ev ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YHm s ev l hp(YiJ bs tx msg((old++fresh)++warm)).
Proof.
intros(tab&keys&nodes&ord&max&size&stride&_&_&_& (l0&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_)L Res Lay.
rewrite L in Slot;injection Slot as<-.
pose proof(Yt4 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
pose proof Lay as(Hp&Al&Hi&F1&F2&F3&F4&F5&Bs&Ts&L1&L2&L3&Gr&Nd&Bd).
change(w2n hp<=scratchStart)in Hi.
exists data,count,cap;split;[exact Hp|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a A;specialize(Below a A);split;[exact Below|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&owns&Rt&O).
destruct(YfGh s bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybi s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y3w s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y3w s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y3w s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
Lemma YgD6 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm:YYq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->memaddrs t=memaddrs s ->be t=be s ->YgCy s t ev rec hp(YiJ bs tx msg((old++fresh)++warm)) ->Yew t ev rec bs pl rows n bo arr tx log builder msg fence first/\ Ydh t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Layout0(_& (floor&R) &Links)Dom Byte(St&B&T&Keep&Slots&stop&Ht&Al&Bound).
pose proof(proj1 Layout0)as Layout.
destruct(YdeZ s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout0 Ht Al Bound B T Dom Byte Keep)as(_&It).
split;[exact(conj St It)|split;[exact(proj1(proj1 It))|]].
destruct Layout as(_&_&_&_&_&_&Top&First&_&_&_&_&Warm&Group&_).
destruct(YV8 s hp floor ev msg old fresh warm a b _ Warm Group R Links)as(-> &_).
assert(P:forall r,List.In r[a;b] ->YaR s floor r ->YaR t floor r).
{ intros r Member Row;apply(YeU s t floor r Row Dom Byte);intros base len addr Seg Cell.
apply Keep;right;right;right;exists r,base,len;split;[apply in_or_app;right;exact Member|auto]. }
assert(C:forall i,i=168 \/i=176 ->Y8(memory t)ev i=Y8(memory s)ev i)by(intros i J;unfold Y8;f_equal;exact(Slots i(or_intror J))).
assert(H:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i J;unfold Y8;f_equal;apply Keep;right;right;left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(Pa&Pb&Wa&Wb&Ra&Rb&Sep).
split;[exists floor;unfold Yfs;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a ltac:(cbn;auto)Ra)(conj(P b ltac:(cbn;auto)Rb)Sep))))))|].
unfold Ybh in*;rewrite !C,!H by auto;exact Links.
Qed.
End QbSs.
Module Qpo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qnd QbSr QbSs Qep Qjl QJD Qas Qky Qcl QaF Qa4 QbN QaG QbE Qcm Qbq QUD QaR QQ QaH Qbd Qac Qai Qci QJ Qab QY QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Definition log_ready {F}(s:state 64 F)bs tx msg fence first:Prop:=forall ev,YF s ev ->Yko s bs tx msg fence first ev.
Lemma YgD7 start head lower cut bs pl rows n bo arr tx log buf address msg fence first lo a b(op:word 8):let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Yln x) ->reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<=clock b ->Y0h head a b ->YuC bs pl rows n bo arr tx log builder msg fence first a ->160<=w2n op<=164 ->log_ready a bs tx msg fence first ->YuC bs pl rows n bo arr tx log builder msg fence first b.
Proof.
intros builder M Base U P Root Le Before Past At Fetch Run Time Origin Live Range Ready.
destruct Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(Before pre Prefix On ltac:(lia))as(((Full&C) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buffer&_) &_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0 pre a pre root stack ev rec tail l bs tx msg fence first N Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(proj1(proj1 Xa))as(E&R&_).
destruct Live as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head pre Prefix))as Visit.
pose proof(Ymi start pre Yb8 lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:Yae a ev)by(change(Yae(Yj a)ev);rewrite Frame;exact Buffer).
assert(Aa:YZ a)by(change(YZ(Yj a));rewrite Frame;exact Arena).
pose proof(proj1(YrF pre a(Past pre Prefix On ltac:(lia))Frame))as Span.
destruct(Yvw a ev Buf Aa(Span ev E))as(H32&H64&Gas&Align&_).
destruct(YB4 a _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&Layout).
pose proof Xa as(_& (Act&_) &_&L88).
pose proof(YgD5 a ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act L88(Ready ev E) (proj1 Layout))as Storage.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Y8f start a b root stack ev rec tail l(w2n op)_ _ hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)N Xa Buf Aa(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Run)as Protect.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YgD6 a b ev rec bs pl rows n bo arr tx log builder msg fence first aa ak hp old fresh warm Layout L Dom Byte Protect)as((St&Ib) &Lb).
split;[exact Ib|exists ev,rec,aa,ak;exact(conj Fr(conj Lo(conj Gap(conj St Lb))))].
Qed.
End Qpo.
Module Qqq.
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
Import QN QZ Qao.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QeC QaQ Qau QaK QJD QbB4 Qat QaT.
Import ListNotations.
Import QbDV QAt Qma Qnl Qab Qae.
Definition YVH {F}(s:state 64 F)ev(tail:list(word 64*word 64)):Prop:=forall l data cap,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->forall p r b len,List.In(p,r)tail ->YeO s p b len ->YU data(8*cap)b len.
Lemma Ys3 {F}(s t:state 64 F)bs tx msg fence first ev:Yj t=Yj s ->Yko s bs tx msg fence first ev ->Yko t bs tx msg fence first ev.
Proof.
intros Eq Res l data cap Slot Data Cap Small Low.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 F)Eq).
unfold Yl in Slot,Data,Cap;rewrite Mem in Slot,Data,Cap.
destruct(Res l data cap Slot Data Cap Small Low)as(Above&owns&Rt&O).
split;[exact Above|exists owns;split;[|exact O]].
apply(Yje s t bs tx msg fence first owns Rt(f_equal(@memaddrs 64 F)Eq)(f_equal(@be 64 F)Eq)).
- intros k _;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals s)k);now rewrite Eq.
- intros a _;change(memory(Yj t)a=memory s a);now rewrite Eq.
Qed.
Lemma YgD8 {F}(s:state 64 F)ev rec tail l bs tx msg fence first hp owns:Yu1 s ev rec tail ->Yl s ev 88=panSem.Word l ->Yko s bs tx msg fence first ev ->YVH s ev tail ->Y7 s bs tx msg fence first owns ->Yn s hp ->w2n hp<=scratchStart ->YHm s ev l hp(YfP2 s hp bs tx msg owns tail).
Proof.
intros Pen L Res Tail Rt0 Hp Hi.
pose proof(YfP4 s hp bs tx msg fence first owns ev rec tail Rt0 Hp Pen)as Below.
destruct(proj1 Pen)as(tab&keys&nodes&ord&max&size&stride&_&_&_& (l0&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_).
rewrite L in Slot;injection Slot as<-.
exists data,count,cap;split;[exact Hp|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a A;specialize(Below a A);split;[exact Below|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct A as[(old&fresh&warm&L1&L2&L3&Gr&A)|(p&r&b&len&I&Seg&Cell)].
2:{ specialize(Tail l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D p r b len I Seg).
unfold YU in Tail;unfold YC in Cell;lia. }
destruct(Res l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&own&Rt&O).
destruct(YfGh s bs tx msg fence first own data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybi s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y3w s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y3w s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y3w s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
End Qqq.
Module QbSt.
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
Import QaC QbSr QbSs QJD QZ QDN QP6 Qv8 Qvx QmN QbB4 QfB QaE Qng QeG Qbi QaK QN Qat Qau.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YgD9 bs tx msg log L a:Prop:=YiJ bs tx msg L a \/YC log YP a.
Lemma YgDA {F}(s:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:YcF s ev rec ->Yl s ev 88=panSem.Word l ->Yko s bs tx msg fence first ev ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->w2n log+YP<=w2n tx ->Yu9 s bs pl rows n bo arr tx log builder msg fence first L -> (forall r,List.In r L ->Yav(YcH s ev)r) ->YHm s ev l hp(YgD9 bs tx msg log(L++(old++fresh)++warm)).
Proof.
intros Act Slot Res Lay After Ext Apart.
destruct(YgD5 s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act Slot Res Lay)as(data&count&cap&H&Hi&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
pose proof Lay as(_&_&_&_&TX&FM&MF&FH&_).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
intros a[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J].
- apply Clear;now left.
- apply Clear;right;now left.
- apply Clear;right;right;now left.
- apply in_app_or in I as[I|I].
2:{ apply Clear;right;right;right;exists r,b,len;auto. }
destruct(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))as(B&W&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep B Wide b len Seg)as(_&_&End).
unfold YC in Cell;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Alloc:YcH s ev data(8*cap)).
{ right;exists l,cap;exact(conj Slot(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D eq_refl))))). }
specialize(Apart r I data _ b len Alloc Seg);unfold YU in Apart;lia.
- unfold YC in J;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Res l data cap Slot(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&_);lia.
Qed.
Lemma YgDB {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YgCy s t ev rec hp(YgD9 bs tx msg log(L++(old++fresh)++warm)) ->YbL t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters(_&Bs&Ts&Keep&_&stop&Pt&At&Span).
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:Yg0 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YrW s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r&b&len&I&Seg&Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r(in_or_app _ _ _(or_intror I))b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(Yf2O s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Ydd t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Ylx s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydf t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yzi t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yzi t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yzi t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End QbSt.
Module QbSu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qb4l QbSr QbSq QbSt QbSI QJD Qas QdU Qvx QbQw QmN Qcl QaF QbE QaE QQ Qbz Qbd QJ QN Qau QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Definition YgDC {F}(en:state 64 F)ev parent bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=exists L,YbL en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ (forall r,List.In r L ->Yav(YcH en ev)r) /\ (forall r,List.In r L ->Yav(YcH en parent)r).
Theorem YgDD {F}(start en u:state 64 F)root stack ev rec tail l op parent bs pl rows n bo arr tx log buf address msg fence first lo:mapped start ->reached QG.entry_call start Yz en ->160<=op<=164 ->eval en Yaq=Some(ValWord(n2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Yae en ev ->YZ en ->Yer en ->Yko en bs tx msg fence first ev ->w2n log+YP<=w2n tx ->YgDC en ev parent bs pl rows n bo arr tx log buf address msg fence first lo -> (forall b len,YcH u parent b len ->YcH en parent b len) ->evaluate(Yz,en)=(None,u) ->packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo.
Proof.
intros M Site Range Fetch Men N X Buf Arena Ready Res After(L&Rows&A&B)Back Call.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof X as(_& (Act&_) &_&L88).
pose proof(YgDA en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm L Act L88 Res Lay After Ext A)as Storage.
destruct(Yvw en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
pose proof(Y8f start en u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Men N X Buf Arena(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof(YT2 en u _ Men Fetch(YgCu op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(Y6d u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L).
- exact(YgDB en u ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm L Rows Lay After Dom Be J Foot).
- intros r I b len c k Alloc;exact(B r I b len c k(Back b len Alloc)).
Qed.
End QbSu.
Module QbSv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbSr QpA QbSG Qas QdU Qcl QaF QbE QsY QQ Qbz Qbd QJ QeC QN QG Qae Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qqq QJD QbRr QZ Qab Q3o.
Lemma YgDE {F}(start en u:state 64 F)root stack ev rec tail l op bs tx msg fence first:mapped start ->reached QG.entry_call start Yz en ->160<=op<=164 ->eval en Yaq=Some(ValWord(n2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yae en ev ->YZ en ->Yer en ->Yko en bs tx msg fence first ev ->YVH en ev tail ->Yg94 en bs tx msg fence first ->evaluate(Yz,en)=(None,u) -> (rj_inv en ev rec tail l bs tx msg fence first u/\Yae u ev) /\ Yg94 u bs tx msg fence first.
Proof.
intros M Site Range Fetch Men N X C Buf Arena Ready Res Tail(owns&Rt&Prefix)Call.
pose proof Rt as(hp&_&_&_&Ptr&_&Hi&_).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_&Pen&_&L).
destruct(Yvw en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
split.
- refine(YgD1 start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _ M Site Range Fetch Men N X Buf Arena(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
intros x more Eq Rtx Px.
assert(Top:Yn x hp)by(change(Yn(Yj x)hp);rewrite Eq;exact Ptr).
assert(Lx:Yl x ev 88=panSem.Word l)by(change(Yl(Yj x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:YVH x ev tail)by(change(YVH(Yj x)ev tail);rewrite Eq;exact Tail).
exact(YgD8 x ev rec tail l bs tx msg fence first hp more Px Lx(Ys3 en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi).
- pose proof(YgD8 en ev rec tail l bs tx msg fence first hp owns Pen L Res Tail Rt Ptr Hi)as Storage.
destruct(Y8f start en u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Men N X Buf Arena(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as(_&Bs&Ts&Keep&_&stop&Top&Al&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
exists owns;split;[|exact Prefix].
apply(Yewi en u bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Be).
intros old fresh warm B T W G a A;apply Keep;left;exists old,fresh,warm;auto.
Qed.
End QbSv.
Module QpT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnC QbSH Qqq QbSu Qpo QbSv Qep QmI QbRt QbRr QcI Qky Qaw Qgz Qhw QbW QdU QaF Qaa Qcp FrameIterationWork Qa4 QbT Qam QbN QaG QbE Qah Qcm QaE Qbq QaR QQ QaH Qbz Qb6 Qbd Qac QhM Qai Qci Qaz Qo9 QlQ QJ Qab Qaj Q4y QeC QY QN QG Qap Qa3 Qsf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Definition root_log {F}(en:state 64 F)bs tx msg fence first:Prop:=log_ready en bs tx msg fence first/\forall ev rec tail,YaH en ev rec tail ->tail=[].
Definition YgDF {F}(en:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=log_ready en bs tx msg fence first/\ forall ev rec tail,YaH en ev rec tail ->YVH en ev tail/\ forall parent prev,List.In(parent,prev)tail ->YgDC en ev parent bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YgDG input ctxt s0 k lower head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybj(YaX(dec_clock x))pc in eval en Yaq=Some(ValWord(w2w b)) ->160<=w2n b<=164 ->w2n log+YP<=w2n tx ->Yln x ->YgDF en bs pl rows n bo arr tx log buf address msg fence first lo ->Head y/\YbZ start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Range After Meter(Res&Protected).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Ymi start x Yb8 lower M(Yac guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
pose proof(proj1(YrF x en Meter eq_refl))as Ready.
pose proof Live as(Rd&Witness&Sep).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaH(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(Protected ev rec tail(conj Ev(conj Cur(YhF(dec_clock x)en ev rec _ eq_refl Spill))))as(Apart&Joint).
destruct(X ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first Nest eq_refl(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen&Cen&_).
assert(Buf:Yae en ev).
{ destruct Bx as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
pose proof(fun u(Site:reached QG.entry_call start Yz en) =>YgDE start en u root stack ev rec tail l(w2n b)bs tx msg fence first M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xen Cen Buf Arena Ready(Res ev(proj1(proj1(proj1 Xen))))Apart(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Witness))as Effects.
split.
2:{ apply(YgAS input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E&R&_).
change(YaB en child prev)in S.
pose proof(proj1 S)as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
destruct(Effects u Site Call)as((((St&_) &_&Obs) &Buffer) &_).
exact(conj(conj St Obs)Buffer). }
destruct(Yfe x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Ykm _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(YlZ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Effects u Site Call)as(((Xu&Cu&Ob) &_) &Owned).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(YiH u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(Ygk u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yei(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfWc start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YXf start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End Owned). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Ymx y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg99 u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
intros parent prev I.
destruct(Ymd _ _ _ _ _ Nest parent prev I)as(Above&Fp).
assert(Hi:YpH en u ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yo in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Y4d en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I))as Back.
exact(YgDD start en u root stack ev rec tail l(w2n b)parent bs pl rows n bo arr tx log buf address msg fence first lo M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xen Buf Arena Ready(Res ev(proj1(proj1(proj1 Xen))))After(Joint parent prev I)Back Call).
Qed.
End QpT.
Module QbSw.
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
Import QbSq QpA Qpo QbSs QpT QbSt QbFN Qas QZ QdU QzJ Qvx QmN QbB4 QbN QaG Qxr QaE QeG Qbi QN Qat Qau.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition YgDH {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=exists ev l data cap prior L r b len,YF s ev/\Yl s ev 88=panSem.Word l/\Yl s l 0=panSem.Word data/\ Yl s l 16=panSem.Word(n2w cap) /\cap<dimword 64/\w2n data<scratchStart/\ Ysg s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ Ygu prior(Yq r) /\lo<=w2n(Yq r) /\ YbL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ List.In r L/\YV r b len/\~YU data(8*cap)b len.
Definition YgDI {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=YgCz s \/ (log_ready s bs tx msg fence first/\ (~YgDH s bs pl rows n bo arr tx log buf address msg fence first lo \/forall ev,YF s ev ->exists L,YbL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ forall r,List.In r L ->Yav(YcH s ev)r)).
  Definition YgDJ {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:= ~YgDI s bs pl rows n bo arr tx log buf address msg fence first lo/\ (log_ready s bs tx msg fence first ->YgDH s bs pl rows n bo arr tx log buf address msg fence first lo) /\ (YgDF s bs pl rows n bo arr tx log buf address msg fence first lo ->forall ev rec tail,YaH s ev rec tail ->tail=nil).
Lemma YgDK {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo: ~YgDI s bs pl rows n bo arr tx log buf address msg fence first lo ->YgDJ s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros No;split;[exact No|split].
- intros R;destruct(classic(YgDH s bs pl rows n bo arr tx log buf address msg fence first lo))as[O|N].
+exact O.
+exfalso;apply No;right;split;[exact R|now left].
- intros(R&Parents)ev rec tail C;destruct tail as[|[parent prev]rest];[reflexivity|].
destruct(proj2(Parents ev rec _ C)parent prev(or_introl eq_refl))as(L&Rows&A&_).
exfalso;apply No;right;split;[exact R|right].
intros child H;unfold YF in H;rewrite(proj1 C)in H;injection H as<-.
exists L;auto.
Qed.
Lemma YgDL {F}(s:state 64 F)ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in xinv ev rec tail l s ->w2n log+YP<=w2n tx ->Yke s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->YgDI s bs pl rows n bo arr tx log buf address msg fence first lo ->exists L hp old fresh warm,YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ YHm s ev l hp(fun a=>YgD9 bs tx msg log(L++(old++fresh)++warm)a \/w2n a+8<=w2n fence).
Proof.
intros builder X After(prior& (rn&L&State) &Floor)Ready.
pose proof(proj1(proj1(proj1 X)))as E.
pose proof X as(_& (Act&_) &_&L88).
destruct Ready as[Scratch|(Res& [ClearRows|Apart])].
- pose proof State as(_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_).
pose proof Lay as(H&_&Max&BT&TF&FM&MF&FH&_).
exists L,hp,old,fresh,warm;split;[exists prior;split;[exists rn;exact State|exact Floor]|split;[exact Lay|]].
destruct(YgD0 s ev rec tail l hp X H Max Scratch)as(data&count&cap&Pt&Hi&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
intros a Case;apply Clear;unfold YgCv.
destruct Case as[[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J]|U];unfold YC in*;try lia.
destruct(proj1(proj1(Ext hp old fresh warm Lay))r I)as((Base&_&Wide&Rep) &_).
pose proof(YcI s hp _ _ _ _ Rep Base Wide b len Seg);lia.
- destruct(YfZ3 s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(ex_intro _ prior(conj(ex_intro _ rn(ex_intro _ L State))Floor)))as(items&Rows&Registered).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(_&_&_&_&TF&FM&MF&FH&_).
exists items,hp,old,fresh,warm;split;[exact Rows|split;[exact Lay|]].
specialize(Res ev E).
destruct(YgD5 s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act L88 Res Lay)as(data&count&cap&Pt&Hi&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
assert(Above:w2n fence<=w2n data).
{ destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Res l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D)as(A&_);lia. }
intros a[[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J]|U].
+apply Clear;now left.
+apply Clear;right;now left.
+apply Clear;right;right;now left.
+apply in_app_or in I as[I|I].
2:{ apply Clear;right;right;right;exists r,b,len;auto. }
destruct(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))as(B&W&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep B Wide b len Seg)as(_&_&End).
unfold YC in Cell;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Registered r I)as(LowR&pri&R&Reg).
destruct(classic(YU data(8*cap)b len))as[A|Bad];[unfold YU in A;lia|].
exfalso;apply ClearRows;exists ev,l,data,cap,pri,items,r,b,len.
exact(conj E(conj L88(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D(conj R(conj Reg(conj LowR(conj Rows(conj I(conj Seg Bad)))))))))))).
+unfold YC in J;lia.
+lia.
- destruct(Apart ev E)as(items&Rows&Sep).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(_&_&_&_&TF&FM&MF&FH&_).
exists items,hp,old,fresh,warm;split;[exact Rows|split;[exact Lay|]].
specialize(Res ev E).
destruct(YgDA s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items Act L88 Res Lay After Ext Sep)as(data&count&cap&Pt&Hi&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
intros a[Cell|Below];[exact(Clear a Cell)|].
split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Res l data cap L88(proj1 Vec)(proj2(proj2 Vec))ltac:(pose proof(w2n_lt l);lia)D)as(Above&_);lia.
Qed.
End QbSw.
Module QbSx.
Import Qad Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Open Scope N_scope.
Import Parameters.
Import QQ QY QG.
Import SourceSemantics.
Import QbFU QbFW QjI Qkl Qbz QsY Qky QaU Qao QdD QqO QdH QeY Qgo Qa9 Qan QaV Qah Qac QZ Qyl.
Local Opaque evaluate guestAst Yi.
Theorem YgDM input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl h ev 112=Word cm ->Yl h cm 32=Word target -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yem en bs tx target) ->let P:=fun s=>rj_inv h ev rec tail l bs tx msg fence first s/\ YeZ s bs pl rows n bo arr tx log builder msg fence first/\ Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
refine(YfZH body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
exact(conj(Yj0 x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkH x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(Yhl x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
exact(conj(Yue x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrM stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(Ytl stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfq en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yem en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(Yddc en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(Ygr en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split.
+exact(YPJ input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+exact(YfZD input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QbSx.
Module QbSy.
Import Qad Qai.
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
Import QQ QY QG.
Import SourceSemantics.
Import Qbz QsY Qky QaU Qao QdD QqO QdH QeY Qgo Qa9 Qan QaV Qah Qac QZ.
Local Opaque evaluate guestAst Yi.
Import Qjl QbSx QKi QaF QgH Qbd QYo Qab QaH FrameIterationWork.
Local Opaque dispatcher.
Import Qap Qaz QE8 Qf6 QadG QbI3 Qjc.
Lemma YgDN {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->exists a b,YgF z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->evaluate(Yz,s)=(None,t) ->exists a b,YgF t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=YaY s op)in*.
destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(a&b&Pre);exists a,b;exact(Yhl z(set_locals(locals s)z)ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Pre).
- destruct(Transfer z _ Run eq_refl)as(a&b&Pre);exists a,b.
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yhl z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Pre)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
apply(Yhl u t ev rec bs pl rows n bo arr tx log builder msg fence first a b End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(YdBq entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem YgDO {F} root(start s t:state 64 F)op ev rec bs pl rows n bo arr tx log builder msg fence first a b:List.In op YCf ->reached root start Yz s ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->let P:=fun x=>Yew x ev rec bs pl rows n bo arr tx log builder msg fence first/\ YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b in let Q:=fun x=>Yew x ev rec bs pl rows n bo arr tx log builder msg fence first/\ exists aa ak,YgF x ev rec bs pl rows n bo arr tx log builder msg fence first aa ak in P s -> (forall h y r,reached root start(Yh(YuQ op))h ->Yj h=Yj s ->P h ->evaluate(Yh(YuQ op),h)=(r,y) ->Yah r ->Q y) ->evaluate(Yz,s)=(None,t) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Byte Site Fetch M Fr Lo Gap P Q Live Body Call.
pose proof(YiG root start s t _(proj1 M)Site Fetch Call)as At.
set(en:=YaY s(n2w op))in*.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Move:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y Eq(Ix&L);exact(conj(YkH x y ev rec bs pl rows n bo arr tx log builder msg fence first Eq Ix) (Yhl x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq L)). }
assert(Post:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y Eq(Ix&aa&ak&L);split;[exact(YkH x y ev rec bs pl rows n bo arr tx log builder msg fence first Eq Ix)|].
exists aa,ak;exact(Yhl x y ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Eq L). }
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR root start en z op _ _ ret(YG6 op Byte)(YG5 op Byte)(proj1 M)Hop At Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Post y z Fin(Body h y _ Visit Eq(Move s h Eq Live)Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ root start en z op _ _ exn(YG6 op Byte)(YG5 op Byte)(proj1 M)Hop At Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Post y z Fin(Body h y _ Visit Eq(Move s h Eq Live)Eval eq_refl)). }
split.
- exact(proj2(Ydej s t ev rec _ bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Lo Gap(proj1 Live)(fun z r Run Good=>proj1(Transfer z r Run Good))Call)).
- destruct(YgDN s t ev rec _ bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Lo Gap(fun z r Run Good=>proj2(Transfer z r Run Good))Call)as(aa&ak&G).
exists ev,rec,aa,ak;exact(conj Fr(conj Lo(conj Gap G))).
Qed.
Theorem YgDP input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (forall h,reached main sys body h ->Yj h=Yj s ->w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yem en bs tx target) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeZ s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(YgDO main sys s t 71 ev rec bs pl rows n bo arr tx log builder msg fence first a b(or_introl eq_refl)At Fetch Ms Fr Lo Gap(conj(conj St Ix)(conj St L))_ Call).
intros h y r Site Eq((_&Ih) &_&Lh)Run Good.
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
destruct(YgDM input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b D Sys Site U V Time Floor Order N Lim Ch Th(TK h Site Eq) (conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh))Run Good)as(Jy&Iy&Ly).
pose proof(proj1(proj1(proj1 Jy)))as Sy;split;[exact(conj Sy Iy)|exists a,b;exact(conj Sy Ly)].
Qed.
Import QVM QfX Qff QeU QcV.
Lemma YzN:Yeh(effect_function YcP 2)Yj4=true/\ keeps_local(strlit "addr")Yj4=true/\keeps_local(strlit "c")Yj4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgDQ input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeZ s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YCf)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(YgDO main sys s t op ev rec bs pl rows n bo arr tx log builder msg fence first a b Byte At Fetch Ms Fr Lo Gap(conj(conj St Ix)(conj St L))_ Call).
intros h y r Site Eq((_&Ih) &LF)Run Good.
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(Yfex input ctxt s0 k _ YBy Yj4 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)YzN Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfex input ctxt s0 k _ hash_tail Yj4 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)YzN Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfex input ctxt s0 k _ size_tail YAs true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[exact(conj(proj1 Ly)Iy)|exists aa,ak;exact Ly].
Qed.
End QbSy.
Module QbSz.
Import asm.
Import Qad Qai Qaa.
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
Import Qbz QaU Qao Qa9 Qan Qah Qac.
Local Opaque evaluate guestAst Yi.
Import Qjc QiP Qar Qbk Qab.
Import extra.
Import Qak.
Import Qod QbM.
Import QfO QbE QXU QbI9 QbI2 QiH QdS QbH2.
Definition YyE:prog 64:=panLang.Call(Some(None,None))(strlit "extend_memory")[RField 1(panLang.Var Local(strlit "x"))].
Lemma YgDR {F}(s t:state 64 F)o:mapped s ->evaluate(YyE,s)=(Some o,t) ->Yah(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free YeY YyE=true)by(vm_compute;reflexivity).
exact(Yj1(YyE,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.
Import Qem QLz QtO Qzn.
Theorem YgDS input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yae h ev ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Yae t ev/\(YdK h ev ->Yik h t ev rec) \/YA4 fb h ev(strlit "warm_after_charge") /\YA4 fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAe u/\mapped u/\Yae u ev/\YZ u/\ Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\(YdK h ev ->Yik h u ev rec) /\ evaluate(YAe,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(YffM input ctxt s0 k Ytw h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Root Buf Bh U P Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytw in S,Rx.
destruct(YlG _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDR x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YyE x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(Y3j start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygq h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaI in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yee y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yiz _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypy(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygq h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
destruct(Yfeu input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(Yfd2 input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:YdK h ev ->Yik h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Ydc dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(YsH start dx C Inside)as(amount&Arg&Small).
pose proof(Y10 start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al) (proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(YnH h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(YqF h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygq h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj Gu(conj Tail(eq_trans F Ft)))]]].
Qed.
End QbSz.
Module QbT0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd Qao QZ QaG.
Open Scope N_scope.
Import Parameters.
Import QQ Qam Qaq Qh0 Qft QvZ Qc2 Qbm Qv7 Qwa Qwd QiH Qi7.
Import Qow SiteTracker Qwj QrP Qq6 QvJ QjF QuY Qvp QeL Qey.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Import QEN Q8L QbE Qbu Qcl.
  Theorem YgDT {F}(e u:state 64 F)q args(ev mem cur cap fp sp gas sp0:word 64):mapped e ->YH ev ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Yl e ev 16=panSem.Word sp0 ->Yl e ev 24=panSem.Word mem ->Yl e ev 32=panSem.Word cur ->Yl e ev 40=panSem.Word cap ->Yl e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n cur<=w2n cap ->w2n sp+64<=w2n ev ->xkeep(Yh guestFn_op_extcodecopy)e ev ->lreach(Yh guestFn_op_extcodecopy)e q u ->YN q(strlit "buffer_read")args ->Yae u ev ->copy_span u ev args.
Proof.
intros M Fr Ev S16 M24 M32 M40 M64 Gb Al Fp Sp Lm Lf Lc Lsp KW R Here Buf.
destruct(YtQ ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
pose proof(lr0(Yh guestFn_op_extcodecopy)e)as P.
unfold Yh in R;cbn[guestFn_op_extcodecopy body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_op_extcodecopy)e bd e)in P end.
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&P1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "av")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
set(s1:=set_var _ _ _)in R1,P1,W1,S1.
assert(Gs1:Yl s1 ev 64=panSem.Word gas)by(unfold Yl,s1;cbn[memory set_var set_locals];rewrite G1;exact M64).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> &_)|(b2&ls2&rt2&v2&z2&En2&E2&Sh2&P2&R2)];[notsite Here|].
pose proof(KW _ _ _ _ b2 ls2 rt2 v2 z2 P1(conj eq_refl eq_refl)(or_introl eq_refl)En2 E2)as K2.
destruct(W_writer ev mem cur cap _ s1 b2 ls2(strlit "addr")v2 z2 W1 E2 K2)as(W2&S2&Gs2&Key2).
set(s2:=set_var _ _ _)in R2,P2,W2,S2,Gs2.
rewrite S1 in S2;rewrite Gs1 in Gs2.
assert(Ev2:FLOOKUP(globals z2)(strlit "ev")=Some(ValWord ev))by(rewrite Key2 by(left;reflexivity);exact Ev).
assert(Fp2:FLOOKUP(globals z2)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Key2 by(right;left;reflexivity);exact Fp).
assert(Sp2:FLOOKUP(globals z2)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Key2 by(right;right;reflexivity);exact Sp).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&P3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "mstart")v3 z3 _ W2 Fr Ev2 S2 En3 E3)as(W3&S3&G3).
destruct(YFO v3 Sh3)as(a&b&c&d& ->).
set(s3:=set_var _ _ _)in R3,P3,W3,S3.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&P4&R4)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s3 b4 ls4 rt4(strlit "cstart")v4 z4 _ W3 Fr Ev2 S3 En4 E4)as(W4&S4&G4).
set(s4:=set_var _ _ _)in R4,P4,W4,S4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&P5&R5)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s4 b5 ls5 rt5(strlit "size")v5 z5 _ W4 Fr Ev2 S4 En5 E5)as(W5&S5&G5).
destruct(YFO v5 Sh5)as(h&i&j&k& ->).
set(s5:=set_var _ _ _)in R5,P5,W5,S5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d)).
{ unfold s5;rewrite Ykq by discriminate;unfold s4;rewrite Ykq by discriminate;unfold s3;exact(YqC _ _ _ _). }
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5;exact(YqC _ _ _ _)).
assert(La5:FLOOKUP(locals s5)(strlit "addr")=Some v2).
{ unfold s5;rewrite Ykq by discriminate;unfold s4;rewrite Ykq by discriminate;unfold s3;rewrite Ykq by discriminate;unfold s2;exact(YqC _ _ _ _). }
assert(Gs5:Yl s5 ev 64=panSem.Word gas).
{ unfold Yl,s5;cbn[memory set_var set_locals];rewrite G5;unfold s4;cbn[memory set_var set_locals];rewrite G4;unfold s3;cbn[memory set_var set_locals];rewrite G3;exact Gs2. }
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yht)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yht);(strlit "size",Yht)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P5 R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&P6&R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "sat_word")_ b6 ls6 rt6(strlit "n")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6&Mz6).
destruct(Yoy s5 _ _ b6 ls6 rt6 _ _ _[quad h i j k](proj1 W5)Dsat En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz5;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yht)],[quad h i j k]))(dec_clock s5)))(strlit "v")=Some(Yjv h i j k))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHT _ z6 h i j k v6 FLv E6)as ->.
set(s6:=set_var _ _ _)in R6,P6,W6.
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P6 R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&P7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "words_of")_ b7 ls7 rt7(strlit "w")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
destruct v7 as[[wv]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,P7,W7.
assert(Lm7:FLOOKUP(locals s7)(strlit "mstart")=Some(quad a b c d))by(unfold s7,s6;rewrite !Ykq by discriminate;exact Lm5).
assert(Lz7:FLOOKUP(locals s7)(strlit "size")=Some(quad h i j k))by(unfold s7,s6;rewrite !Ykq by discriminate;exact Lz5).
assert(Ln7:FLOOKUP(locals s7)(strlit "n")=Some(ValWord(Yhx h i j k)))by(unfold s7;rewrite Ykq by discriminate;unfold s6;exact(YqC _ _ _ _)).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P7 R7)as[(-> &_)|(b8&ls8&rt8&v8&z8&En8&E8&Sh8&P8&R8)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s7(strlit "extend_memory_cost1")_ b8 ls8 rt8(strlit "x")v8 z8 W7 ltac:(vm_compute;reflexivity)En8 E8)as(W8&Mz8).
destruct(Yoy s7 _ _ b8 ls8 rt8 _ _ _[quad a b c d;quad h i j k](proj1 W7)Dc1 En8 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm7,Lz7;reflexivity))as(-> & ->).
pose proof E8 as Q8;apply YdFl in Q8;[|exact(proj1 W7)];destruct Q8 as(fee&dl& -> &Bd).
assert(Cov:fee<>YjW ->Yhx h i j k=n2w 0 \/w2n(Yhx a b c d)+w2n(Yhx h i j k)<=w2n cur+w2n dl).
{ destruct W7 as(C7&M7&G7&C24&C32&C40).
refine(YdHW _ z8 ev cur a b c d h i j k fee dl(M7:mapped(set_locals _(dec_clock s7)))Fr _ C32 Al _ _ E8); [unfold YF;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev2|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s8:=set_var _ _ _)in R8,P8,W8.
assert(Gs8:Yl s8 ev 64=panSem.Word gas).
{ unfold Yl,s8;cbn[memory set_var set_locals];rewrite Mz8;unfold s7;cbn[memory set_var set_locals];rewrite Mz7;unfold s6;cbn[memory set_var set_locals];rewrite Mz6;exact Gs5. }
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P8 R8)as[(-> &_)|(b9&ls9&rt9&v9&z9&En9&E9&Sh9&P9&R9)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s8(strlit "access_gas_cost")_ b9 ls9 rt9(strlit "acc")v9 z9 W8 ltac:(vm_compute;reflexivity)En9 E9)as(W9&Mz9).
destruct v9 as[[accv]|fs9|nm9 fs9];try discriminate Sh9.
set(s9:=set_var _ _ _)in R9,P9,W9.
assert(Lc9:FLOOKUP(locals s9)(strlit "acc")=Some(ValWord accv))by(unfold s9;exact(YqC _ _ _ _)).
assert(Lw9:FLOOKUP(locals s9)(strlit "w")=Some(ValWord wv))by(unfold s9,s8;rewrite !Ykq by discriminate;unfold s7;exact(YqC _ _ _ _)).
assert(Lx9:FLOOKUP(locals s9)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s9;rewrite Ykq by discriminate;unfold s8;exact(YqC _ _ _ _)).
assert(Gs9:Yl s9 ev 64=panSem.Word gas)by(unfold Yl,s9;cbn[memory set_var set_locals];rewrite Mz9;exact Gs8).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P9 R9)as[(-> &_)|(b10&ls10&rt10&v10&z10&En10&E10&Sh10&P10&R10)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s9(strlit "add_sat")_ b10 ls10 rt10(strlit "cost")v10 z10 W9 ltac:(vm_compute;reflexivity)En10 E10)as(W10&Mz10).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En10 as(vs10&A10&_&_).
pose proof A10 as A10o;cbn[extra.OPT_MMAP eval]in A10;rewrite Lc9,Lw9,Lx9 in A10;cbn in A10.
destruct(Yoy s9 _ _ b10 ls10 rt10 _ _ _ vs10(proj1 W9)Dadd En10 A10o)as(-> & ->).
injection A10 as<-.
lazymatch type of E10 with evaluate(_,?en)=_=>set(aen:=en)in E10 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v10 as[[tot]|fs10|nm10 fs10];try discriminate Sh10.
set(s10:=set_var _ _ _)in R10,P10,W10.
assert(Gs10:Yl s10 ev 64=panSem.Word gas)by(unfold Yl,s10;cbn[memory set_var set_locals];rewrite Mz10;exact Gs9).
  destruct(tseq _ _ _ _ _ _ _ P10 R10)as[(-> &_)|[Rl|(w11&E11&P11&R11)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E11)as(b11&ls11&rt11&v11&z11&En11&Eb11& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(Yoy s10 _ _ b11 ls11 rt11 _ _ _[ValWord tot](proj1 W10)Dcg En11 ltac:(cbn[extra.OPT_MMAP eval];unfold s10;rewrite YqC;reflexivity))as(-> & ->).
lazymatch type of Eb11 with evaluate(_,?en)=_=>set(gen:=en)in Eb11 end.
destruct W10 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G10;exact Ev2).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Ybb(strlit "ev")64)=Some(ValWord gas)).
{ apply(Ye4 gen ev 64 gas EvG);[exact(Ycn gen ev 64(M10:mapped gen)Fr ltac:(lia)eq_refl)|exact Gs10]. }
destruct(YX2 gen z11 ev gas tot v11 EvG Amt Ld Eb11)as(after&_&Debit).
assert(Fin:fee<>YjW).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord YjW))as[Eq|NE].
- injection Eq as ->;change(w2n YjW)with 18446744073709551615 in Debit;lia.
- destruct(Y8t aen z10 xa YjW(ValWord tot)Ha Hb E10 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n YjW)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YI6 gen z11 ev v11 EvG Eb11)as(Gz11&Mz11).
set(s11:=set_locals(locals s10)z11)in R11,P11.
assert(W11:Wst ev mem cur cap(globals z2)s11).
{ split;[unfold s11;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb11);exact C10|].
split;[exact(YI _ _ _ _ Eb11(M10:mapped gen))|].
split;[unfold s11;cbn[globals set_locals];rewrite Gz11;exact G10|].
unfold Yl,s11;cbn[memory set_locals];rewrite !Mz11 by(apply NO;lia);repeat split;assumption. }
assert(Lx11:FLOOKUP(locals s11)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s11,s10;cbn[set_locals locals];rewrite Ykq by discriminate;exact Lx9).
  destruct(tseq _ _ _ _ _ _ _ P11 R11)as[(-> &_)|[Rl|(w12&E12&P12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
pose proof(KW _ _ _ _ b12 ls12 rt12 v12 z12(lrs _ _ _ _ _ _ P11(l_seql _ _ _))(conj eq_refl eq_refl)(or_intror(or_introl eq_refl))En12 Eb12)as K12.
destruct(W_stmt ev mem cur cap _ s11 b12 ls12 v12 z12 W11 Eb12 K12)as(W12&_&Key12).
set(s12:=set_locals(locals s11)z12)in R12,P12,W12.
assert(Ev12:FLOOKUP(globals z12)(strlit "ev")=Some(ValWord ev))by(rewrite Key12 by(left;reflexivity);exact Ev2).
assert(Fp12:FLOOKUP(globals z12)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Key12 by(right;left;reflexivity);exact Fp2).
assert(Sp12:FLOOKUP(globals z12)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Key12 by(right;right;reflexivity);exact Sp2).
assert(Lx12:FLOOKUP(locals s12)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s12;cbn[set_locals locals];exact Lx11).
  destruct(tseq _ _ _ _ _ _ _ P12 R12)as[(-> &_)|[Rl|(w13&E13&P13&R13)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E13)as(b13&ls13&rt13&v13&z13&En13&Eb13& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(Yoy s12 _ _ b13 ls13 rt13 _ _ _[ValWord dl](proj1 W12)Dem En13 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx12;reflexivity))as(-> & ->).
lazymatch type of Eb13 with evaluate(_,?en)=_=>set(een:=en)in Eb13 end.
change(evaluate(Ydc,een)=(Some(panSem.Return v13),z13))in Eb13;rewrite expand_is in Eb13.
destruct W12 as(C12&M12&G12&C24_12&C32_12&C40_12).
assert(Ge:globals een=globals z12)by exact G12.
destruct(YdGX mem cur cap fp sp dl Lm Lf ltac:(change scratchEnd with 2965299200;lia)Lc ltac:(lia))as(Bl&Bc).
destruct(YdHs een z13 ev mem cur cap dl fp sp v13 C12 ltac:(rewrite Ge;exact Ev12)ltac:(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)C24_12 C32_12 C40_12 ltac:(rewrite Ge;exact Fp12)ltac:(rewrite Ge;exact Sp12)Lm Lf Lc Lsp ltac:(lia)Bl Bc Eb13)as(len' &cap' &fp' &T24&T32&_&_&_&Te&_&_&_& ->).
set(s13:=set_locals(locals s12)z13)in R13,P13.
assert(C13:code s13=Yi)by(unfold s13;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb13);exact C12).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P13 R13)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&P14&R14)];[notsite Here|].
pose proof(KW _ _ _ _ b14 ls14 rt14 v14 z14 P13(conj eq_refl eq_refl)(or_intror(or_intror eq_refl))En14 E14)as(Kc14&Kg14).
set(s14:=set_var _ _ _)in R14,P14.
assert(C14:code s14=Yi)by(unfold s14;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E14);exact C13).
assert(Ln14:FLOOKUP(locals s14)(strlit "n")=Some(ValWord(Yhx h i j k))).
{ unfold s14;rewrite Ykq by discriminate;unfold s13,s12,s11;cbn[set_locals locals];unfold s10,s9,s8;rewrite !Ykq by discriminate;exact Ln7. }
assert(Lm14:FLOOKUP(locals s14)(strlit "mstart")=Some(quad a b c d)).
{ unfold s14;rewrite Ykq by discriminate;unfold s13,s12,s11;cbn[set_locals locals];unfold s10,s9,s8;rewrite !Ykq by discriminate;exact Lm7. }
  destruct(tseq _ _ _ _ _ _ _ P14 R14)as[(-> &_)|[Rl|(w15&E15&P15&R15)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R15)as[(-> &_)|[Rl|(w16&_&Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YJp in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YdMx _ _ _ _ _ _ Rl)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YJp in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(Yl9 _ _ _ _ _ _ _ _ Rb)as[(-> &_)|(b16&ls16&rt16&v16&z16&En16&E16&Sh16&R16)];[notsite Here|].
destruct(Yoy s14 _ _ b16 ls16 rt16 _ _ _[quad a b c d]C14 Dsat En16 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm14;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yht)],[quad a b c d]))(dec_clock s14)))(strlit "v")=Some(Yjv a b c d))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHT _ z16 a b c d v16 FLm E16)as ->.
destruct(YAm s14 z16(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C14 En16 E16)as(Mz16&Gz16).
set(s16:=set_var(strlit "ms")_ _)in R16.
assert(C16:code s16=Yi)by(unfold s16;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E16);exact C14).
destruct(Yl9 _ _ _ _ _ _ _ _ R16)as[(-> &_)|(b17&ls17&rt17&v17&z17&En17&E17&Sh17&R17)];[notsite Here|].
destruct(YAm s16 z17(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C16 En17 E17)as(Mz17&Gz17).
apply YFz in R17;destruct R17 as(-> & ->).
set(u:=set_var(strlit "cs")v17(set_locals(locals s16)z17)).
assert(NZ:Yhx h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln14,Z in Gw;vm_compute in Gw;injection Gw as<-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
assert(U24:Yl u ev 24=panSem.Word mem).
{ unfold Yl,u;cbn[memory set_var set_locals];rewrite Mz17;unfold s16;cbn[memory set_var set_locals];rewrite Mz16;unfold s14;cbn[memory set_var set_locals];rewrite Kc14 by lia;unfold s13;cbn[memory set_locals];exact T24. }
assert(U32:Yl u ev 32=panSem.Word(cur+dl)%w).
{ unfold Yl,u;cbn[memory set_var set_locals];rewrite Mz17;unfold s16;cbn[memory set_var set_locals];rewrite Mz16;unfold s14;cbn[memory set_var set_locals];rewrite Kc14 by lia;unfold s13;cbn[memory set_locals];exact T32. }
assert(Evu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)).
{ unfold u;cbn[globals set_var set_locals];rewrite Gz17;unfold s16;cbn[globals set_var set_locals];rewrite Gz16;unfold s14;cbn[globals set_var set_locals];rewrite Kg14 by(left;reflexivity);unfold s13;cbn[globals set_locals];exact Te. }
assert(Lnu:FLOOKUP(locals u)(strlit "n")=Some(ValWord(Yhx h i j k)))by(unfold u;rewrite Ykq by discriminate;unfold s16;rewrite Ykq by discriminate;exact Ln14).
assert(Lmu:FLOOKUP(locals u)(strlit "ms")=Some(ValWord(Yhx a b c d)))by(unfold u;rewrite Ykq by discriminate;unfold s16;exact(YqC _ _ _ _)).
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[YN]in Here;destruct Here as[_ Ea];subst args.
intros vs o sz Av N4 N3.
destruct(mmap_nth _ _ _ 3 _ Av eq_refl)as(y3&Y3&Ea3);rewrite N3 in Y3;injection Y3 as<-.
destruct(mmap_nth _ _ _ 4 _ Av eq_refl)as(y4&Y4&Ea4);rewrite N4 in Y4;injection Y4 as<-.
cbn[eval]in Ea3;rewrite Lnu in Ea3;injection Ea3 as<-.
destruct(YJH _ _ _ _ Ea4)as(aa1&bb1&L1&B1&Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem Evu L1 U24)as Ha1;injection Ha1 as ->.
cbn[eval]in B1;rewrite Lmu in B1;injection B1 as<-.
change(Yae u ev)in Buf.
destruct Buf as(endptr&_&_&Cap&Roof).
assert(Mem:Y8(memory u)ev 24=mem)by(rewrite Ybt in U24;now injection U24).
assert(Len:Y8(memory u)ev 32=(cur+dl)%w)by(rewrite Ybt in U32;now injection U32).
rewrite Mem,Len in*.
assert(Sum:w2n(mem+Yhx a b c d)%w=w2n mem+w2n(Yhx a b c d)).
{ apply wadd;pose proof(w2n_lt endptr);change(dimword 64)with 18446744073709551616 in*;lia. }
rewrite Sum;lia.
Qed.
End QbT0.
Module QbT1.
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
Import Qb9 Qaq QN QT QJ Qav Qlo SiteTracker.
Import QTJ Q8L QXU QY.
Definition YgDU:=Eval vm_compute in grow_preparation 16(source_callees(Yh guestFn_op_extcodecopy)).
Definition YgDV:=YdB YgDU.
Example extcopy_lexical_scope:forallb(YaF YfJN YgDV)(functions guestAst)=true/\ forallb(YaF(fun _=>false)YgDV)(functions guestAst)=true/\excludes_site(fun _=>false)YgDV(Yh guestFn_op_extcodecopy)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YgDW {F}(en u:state 64 F)q:code en=Yi ->reached(Yh guestFn_op_extcodecopy)en q u ->YfJN q=true ->lreach(Yh guestFn_op_extcodecopy)en q u.
Proof. destruct extcopy_lexical_scope as(M&C&B);exact(YNS _ _ _ _ _ _ M C B). Qed.
Lemma YgDX {F}(en x u:state 64 F)site args:code en=Yi ->reached(Yh guestFn_op_extcodecopy)en YAe x ->reached copy_guard x site u ->YN site(strlit "buffer_read")args ->lreach(Yh guestFn_op_extcodecopy)en site u.
Proof.
intros C At Sub Here;apply(YgDW en u site C).
- eapply reached_trans;[|exact Sub].
eapply reached_child;[exact At|apply seq_left_run].
- destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity.
Qed.
End QbT1.
Module QbT2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qey QT Qag Qlo QeL Qaq QJ QN SiteTracker.
Local Abbreviation body:=(Yh guestFn_op_extcodecopy).
Local Definition YgDY:=strlit "ext_code_of".
Local Definition scratch_key:=strlit "scratch_ptr".
Local Opaque evaluate Yi.
Local Definition YgDZ(p:prog 64):bool:=match allcalls YgDY p with[]=>true|_=>false end.
Local Definition YgDa:=Eval vm_compute in grow_preparation 16(List.map strlit["stack_pop";"to_address_masked";"sat_word";"words_of";"extend_memory_cost1";
"access_gas_cost";"add_sat";"charge_gas";"warm_after_charge";"extend_memory"]).
Local Definition YgDb f:=List.existsb(fun g=>bool_decide(f=g))YgDa.
Local Fixpoint lookup_prefix(p:prog 64):bool:=match p with|Seq a b=>YgDZ a&&keeps_key scratch_key YgDb a&&lookup_prefix b|DecCall _ _ f _ b=>if bool_decide(f=YgDY)then YgDZ b else YgDb f&&lookup_prefix b|_=>false end.
Local Example lookup_prefix_checked:forallb(Qag.entry_ok scratch_key YgDb)(functions guestAst)=true/\ lookup_prefix body=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YgDc {F}(en caller:state 64 F)p q args:YgDZ p=true ->lreach p en q caller ->YN q YgDY args ->False.
Proof.
unfold YgDZ;destruct(allcalls YgDY p)as[|a rest]eqn:NoneHere;[|discriminate].
intros _ At Here;pose proof(Yf2 _ _ _ _ _ _ At Here)as Present;now rewrite NoneHere in Present.
Qed.
Local Lemma YgDd {F} p:lookup_prefix p=true ->forall(en caller:state 64 F)q args,code en=Yi ->lreach p en q caller ->YN q YgDY args ->FLOOKUP(globals caller)scratch_key=FLOOKUP(globals en)scratch_key.
Proof.
induction p;intros Safe en caller q args Code At Here;cbn[lookup_prefix]in Safe;try discriminate Safe.
- apply andb_true_iff in Safe as[Before After];apply andb_true_iff in Before as[No Keep].
destruct(lreach_seq _ _ _ _ _ At)as[(-> &_)|[Left|(mid&Run&Right)]].
+contradiction.
+exact(False_rect _(YgDc en caller p1 q args No Left Here)).
+assert(MidCode:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code).
rewrite(IHp2 After mid caller q args MidCode Right Here).
exact(Yap scratch_key YgDb(proj1 lookup_prefix_checked) (p1,en)Code Keep None mid Run).
- destruct(Yl9 _ _ _ _ _ _ _ _ At)as[(-> & ->)|(b&ls&rt&value&last&Enter&Run&_&Suffix)];[reflexivity|].
destruct(bool_decide(m0=YgDY))eqn:IsLookup.
+exact(False_rect _(YgDc _ caller p q args Safe Suffix Here)).
+apply andb_true_iff in Safe as[Allow Rest].
set(next:=set_var _ _ _)in Suffix.
assert(NextCode:code next=Yi)by(unfold next;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code).
rewrite(IHp Rest next caller q args NextCode Suffix Here).
exact(Yap scratch_key YgDb(proj1 lookup_prefix_checked) (b,set_locals ls(dec_clock en))Code(YBv _ _(proj1 lookup_prefix_checked)_ _ _ _ _ _ Code Enter Allow)_ last Run).
Qed.
Theorem YgDe {F}(en caller:state 64 F)q args:code en=Yi ->lreach body en q caller ->YN q YgDY args ->FLOOKUP(globals caller)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr").
Proof. exact(YgDd body(proj2 lookup_prefix_checked)en caller q args). Qed.
End QbT2.
Module QbT3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QgS Qey QT Qag Qa2 Qaa QbT2 QMm Qao QQ Qbb Qac Qlo QeL Qaq QJ QN SiteTracker Qak QEN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation xcc:=(Yh guestFn_op_extcodecopy).
Local Definition YgDf f:=f=strlit "warm_after_charge" \/f=strlit "ext_code_of".
Local Definition YgDg k:=k=strlit "ev" \/k=strlit "frame_mem_ptr".
Local Definition YgDh i:=i=16 \/i=24 \/i=32 \/i=40 \/i=64.
Local Definition YgDi:=Eval vm_compute in grow_preparation 16[strlit "warm_after_charge";strlit "ext_code_of"].
Local Definition YgDj f:=List.existsb(fun g=>bool_decide(f=g))YgDi.
Local Example extcopy_closed_keys k:YgDg k ->forallb(Qag.entry_ok k YgDj)(functions guestAst)=true.
Proof.
intros[->| ->];vm_compute;reflexivity.
Qed.
Local Example extcopy_writer_entry f:YgDf f ->YgDj f=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Local Example address_mask_decl:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example pop_keeps_ev:preserves_key(strlit "ev")16(strlit "stack_pop")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YgDk {F}(en caller:state 64 F)ev q args:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->lreach xcc en q caller ->YN q(strlit "to_address_masked")args ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Ev At Here;cbn[Yh guestFn_op_extcodecopy body]in At.
destruct(Yl9 _ _ _ _ _ _ _ _ At)as[(-> &_)|(body&ls&rt&val&returned&Enter&Run&_&Route)].
{ cbn[YN]in Here;destruct Here as[Impossible _];discriminate Impossible. }
destruct(Yl9 _ _ _ _ _ _ _ _ Route)as[(_& ->)|(mask_body&mask_locals&mask_shape&YgDl&mask_return&_&_&_&Later)].
- destruct Enter as(vs&_&Found&_);rewrite Code in Found.
cbn[globals set_var set_locals].
rewrite(YbK(strlit "ev")16(strlit "stack_pop")pop_keeps_ev vs body ls rt Found(set_locals ls(dec_clock en))returned _ Code Run).
exact Ev.
- pose proof(Yf2 _ _ _ _ _ _ Later Here)as Impossible.
vm_compute in Impossible;contradiction.
Qed.
Local Example warm_keeps_scratch:preserves_key(strlit "scratch_ptr")16(strlit "warm_after_charge")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example ext_code_decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YgDm {F}(en:state 64 F)ev:Prop:=forall q s f args body ls rt v z,lreach xcc en q s ->YN q f args ->YgDf f ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->forall i,YgDh i ->memory z(ev+n2w i)%w=memory s(ev+n2w i)%w.
Theorem YgDn {F}(en:state 64 F)ev top:mapped en ->YH ev ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord top) ->YgDm en ev ->xkeep xcc en ev.
Proof.
intros Map Fr Ev Scratch Cells q s f args body ls rt v z At Here Which Enter Run.
pose proof(path_mapped _ _ _ _ Map(Yaa _ _ _ _ At))as SiteMap.
pose proof(proj1 SiteMap)as C.
pose proof Enter as(vs&_&Found&_).
destruct Which as[->|Other].
- pose proof(Yak _ _ _ _ _ _ _ _ _ C address_mask_decl Found)as ->.
assert(Room:w2n ev+280<=dimword 64).
{ destruct Fr as(_&Limit&_);change(w2n ev+280<=2965299200)in Limit;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yxl(set_locals ls(dec_clock s))z ev v C(YgDk en s ev q args(proj1 Map)Ev At Here)ltac:(lia)Run)as(Globals&MaskCells).
split.
+intros i Index;apply MaskCells;left;unfold YgDh in Index.
rewrite Yo by lia;lia.
+intros k _;now rewrite Globals.
- split.
+exact(Cells q s f args body ls rt v z At Here Other Enter Run).
+intros k Key.
destruct Key as[IsEv|[IsFrame| ->]].
*pose proof(extcopy_closed_keys k(or_introl IsEv))as Closed.
exact(Yap k YgDj Closed(body,set_locals ls(dec_clock s))C(YBv k YgDj Closed _ _ _ _ _ _ C Enter(extcopy_writer_entry f Other))_ z Run).
*pose proof(extcopy_closed_keys k(or_intror IsFrame))as Closed.
exact(Yap k YgDj Closed(body,set_locals ls(dec_clock s))C(YBv k YgDj Closed _ _ _ _ _ _ C Enter(extcopy_writer_entry f Other))_ z Run).
*destruct Other as[->| ->].
-- rewrite C in Found.
exact(YbK(strlit "scratch_ptr")16(strlit "warm_after_charge")warm_keeps_scratch vs body ls rt Found(set_locals ls(dec_clock s))z _ C Run).
-- pose proof(Yak _ _ _ _ _ _ _ _ _ C ext_code_decl Found)as ->.
assert(Top:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top)).
{ rewrite(YgDe en s q args(proj1 Map)At Here);exact Scratch. }
rewrite Top;exact(YdcH(set_locals ls(dec_clock s))z top v SiteMap Top Run).
Qed.
End QbT3.
Module QbT4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Open Scope N_scope.
Import Parameters.
Import QQ.
Import SourceSemantics.
Import Qkl Qbz Qao QZ.
Local Opaque evaluate guestAst Yi.
Import Qbd Qab QaH FrameIterationWork.
Local Opaque dispatcher.
Import QXU Q8L QbE Qaq.
Import QbT0 QbT1 QbT3 BBCopy Qbu Qcl QbW.
Lemma Y9G {F}(s:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yae s ev ->Yer s ->forall h,Yj h=Yj s ->YgDm h ev ->forall x,reached(Yh guestFn_op_extcodecopy)h YAe x ->forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yae u ev ->copy_span u ev args.
Proof.
intros M Fr Gap St Buf Check h Eq Writers x At site args u Sub Here Placed.
pose proof(proj1 St)as(Ev&_&_&base&ht&cap&fp&top&_&H&_&_&_&_&_&T&Fp&_&Le&_).
destruct(Yfq s ev rec St)as(sp&Top&_&Bound).
rewrite T in Top;injection Top as<-.
destruct Buf as(endptr&Ptr&_&Len&Fit);rewrite Fp in Ptr;injection Ptr as<-.
pose proof(Check ev Ev)as Ck;unfold Yzr in Ck;apply Bool.andb_true_iff in Ck as[Al Gb].
apply N.eqb_eq in Al;apply N.leb_le in Gb.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite Eq;exact M).
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
pose proof(YgDn h ev top Mh Fr ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact T)Writers)as KW.
refine(YgDT h u site args ev(Y8(memory s)ev 24)(Y8(memory s)ev 32)(Y8(memory s)ev 40)fp top(Y8(memory s)ev 64)ht Mh Fr _ _ _ _ _ _ Gb Al _ _ Fit Le Len _ KW(YgDX h x u site args(proj1 Mh)At Sub Here)Here Placed).
- rewrite G;exact Ev.
- unfold Yl;rewrite Mem;exact H.
- rewrite Ybt,Mem;reflexivity.
- rewrite Ybt,Mem;reflexivity.
- rewrite Ybt,Mem;reflexivity.
- rewrite Ybt,Mem;reflexivity.
- rewrite G;exact Fp.
- rewrite G;exact T.
- lia.
Qed.
End QbT4.
Module QbT5.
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
Import Qaq QN QT QJ Qav SiteTracker.
Import QTJ QXU.
Import QeL.
Local Opaque evaluate Yi guestAst.
Section UniqueCall.
Variable name:funname.
Definition mark_call(p:prog 64):=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=name) |_=>false end.
Definition absent:=excludes_site mark_call(fun _=>true).
Lemma YgDo {F} p(s:state 64 F)q u:lreach p s q u ->absent p=true ->absent q=true.
Proof.
intros R A;induction R;[exact A|].
unfold absent in*;inversion H;subst;cbn[excludes_site]in IHR;repeat rewrite Bool.andb_true_iff in IHR;try tauto.
destruct(negb _);tauto.
Qed.
Lemma no_call {F} p(s:state 64 F)q u args:absent p=true ->lreach p s q u ->YN q name args ->False.
Proof.
intros A R C;pose proof(YgDo _ _ _ _ R A)as Q.
destruct q;cbn[YN]in C;try contradiction;destruct C as[-> ->];unfold absent in Q;cbn[excludes_site mark_call]in Q;assert(Yes:bool_decide(name=name)=true)by(apply bool_decide_spec;reflexivity);rewrite Yes in Q;discriminate.
Qed.
Definition YgDp(p:prog 64):Prop:=forall F(s:state 64 F)q u args q' u' args',lreach p s q u ->YN q name args ->lreach p s q' u' ->YN q' name args' ->u=u' /\args=args'.
Lemma YgDq o args:YgDp(panLang.Call(Some(o,None))name args).
Proof.
intros F s q u a q' u' a' R H R' H'.
destruct(YFz _ _ _ _ _ _ R)as(-> & ->);destruct(YFz _ _ _ _ _ _ R')as(-> & ->).
destruct H as(_& ->);destruct H' as(_& ->);auto.
Qed.
Lemma YgDr k sh args p:absent p=true ->YgDp(panLang.DecCall k sh name args p).
Proof.
intros A F s q u a q' u' a' R H R' H'.
destruct(Yl9 _ _ _ _ _ _ _ _ R)as[(-> & ->)|(b&ls&rt&v&z&_&_&_&T)]; [|exfalso;exact(no_call _ _ _ _ _ A T H)].
destruct(Yl9 _ _ _ _ _ _ _ _ R')as[(-> & ->)|(b&ls&rt&v&z&_&_&_&T)]; [|exfalso;exact(no_call _ _ _ _ _ A T H')].
destruct H as(_& ->);destruct H' as(_& ->);auto.
Qed.
Lemma YgDs k sh f args p:f<>name ->YgDp p ->YgDp(panLang.DecCall k sh f args p).
Proof.
intros Diff IH F s q u a q' u' a' R H R' H'.
destruct(Yl9 _ _ _ _ _ _ _ _ R)as[(-> &_)|(b&ls&rt&v&z& (vs&A&L&_) &E&_&T)]; [exfalso;exact(Diff(proj1 H))|].
destruct(Yl9 _ _ _ _ _ _ _ _ R')as[(-> &_)|(b' &ls' &rt' &v' &z' & (vs' &A' &L' &_) &E' &_&T')]; [exfalso;exact(Diff(proj1 H'))|].
rewrite A in A';injection A' as<-;rewrite L in L';injection L' as<- <- <-;rewrite E in E';injection E' as<- <-.
exact(IH _ _ _ _ _ _ _ _ T H T' H').
Qed.
Lemma YgDt p t:absent p=true ->YgDp t ->YgDp(panLang.Seq p t).
Proof.
intros A IH F s q u a q' u' a' R H R' H'.
destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[L|(w&E&T)]];[contradiction|exfalso;exact(no_call _ _ _ _ _ A L H)|].
destruct(lreach_seq _ _ _ _ _ R')as[(-> &_)|[L|(w' &E' &T')]];[contradiction|exfalso;exact(no_call _ _ _ _ _ A L H')|].
rewrite E in E';injection E' as<-;exact(IH _ _ _ _ _ _ _ _ T H T' H').
Qed.
Lemma YgDu p t:YgDp p ->absent t=true ->YgDp(panLang.Seq p t).
Proof.
intros IH A F s q u a q' u' a' R H R' H'.
destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[L|(w&E&T)]];[contradiction| |exfalso;exact(no_call _ _ _ _ _ A T H)].
destruct(lreach_seq _ _ _ _ _ R')as[(-> &_)|[L'|(w' &E' &T')]];[contradiction| |exfalso;exact(no_call _ _ _ _ _ A T' H')].
exact(IH _ _ _ _ _ _ _ _ L H L' H').
Qed.
End UniqueCall.
Import QbT3 QbHy QbI4 QbT1.
Local Abbreviation body60:=(Yh guestFn_op_extcodecopy).
Definition writer60 f:=f=strlit "warm_after_charge" \/f=strlit "ext_code_of".
Lemma YgDv f:writer60 f ->YgDp f body60.
Proof.
intros[->| ->];rewrite YffN;unfold copy_prefix,copy_bindings,Ytw,YGC,YzK;do 10(apply YgDs;[vm_compute;discriminate|]);apply YgDt;[vm_compute;reflexivity| |vm_compute;reflexivity|].
- apply YgDu;[apply YgDq|vm_compute;reflexivity].
- do 2(apply YgDt;[vm_compute;reflexivity|]);apply YgDr;vm_compute;reflexivity.
Qed.
Lemma YgDw {F} f(h u:state 64 F)q args:writer60 f ->code h=Yi ->reached body60 h q u ->YN q f args ->lreach body60 h q u.
Proof.
intros Kind C R Here.
refine(YNS(mark_call f)YgDV _ _ _ _ _(proj1(proj2 extcopy_lexical_scope)) (proj2(proj2 extcopy_lexical_scope))C R _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[mark_call];apply bool_decide_spec;reflexivity.
Qed.
Theorem YgDx {F}(h:state 64 F)ev:code h=Yi ->YA4 body60 h ev(strlit "warm_after_charge") ->YA4 body60 h ev(strlit "ext_code_of") ->YgDm h ev.
Proof.
intros C W X q s f args p ls rt rv z Site Here Kind En Run.
assert(Seen:YA4 body60 h ev f)by(destruct Kind as[->| ->];assumption).
destruct Seen as(q' &s' &args' &p' &ls' &rt' &rv' &z' &R&A&E&Call&Cells).
destruct(YgDv f Kind _ h q s args q' s' args' Site Here(YgDw f h s' q' args' Kind C R A)A)as(<- & <-).
destruct En as(vs&V&L&_);destruct E as(vs' &V' &L' &_).
rewrite V in V';injection V' as<-;rewrite L in L';injection L' as<- <- <-;rewrite Run in Call;injection Call as<- <-.
exact Cells.
Qed.
End QbT5.
Module QbT6.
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
Import QGK QT QU Qky Qf6 QaF QbE QaU QbF4 QsY QQ Qbz Qbd Qaz QJ Qab QgH QN QKi Qap.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgDy {F} main(start a out:state 64 F)root stack ev rec tail l op bs tx msg fence first:List.In op YCf ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) -> (forall h y r,reached main start(Yh(YuQ op))h ->Yj h=Yj a ->evaluate(Yh(YuQ op),h)=(r,y) ->Yah r ->rj_inv h ev rec tail l bs tx msg fence first y/\Yae y ev) ->evaluate(Yz,a)=(None,out) ->rj_inv a ev rec tail l bs tx msg fence first out/\Yae out ev.
Proof.
intros Byte Site Fetch M N Body Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z/\Yae z ev).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y SF(I&B);split;[exact(Yj0 x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(Yae(Yj y)ev);rewrite SF;exact B. }
set(en_d:=YaY a(n2w op)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Post:forall h y r,reached main start(Yh(YuQ op))h ->Yj h=Yj a ->evaluate(Yh(YuQ op),h)=(r,y) ->Yah r ->P y).
{ intros h y o V Eq B G.
destruct(Body h y o V Eq B G)as((X&C&Obs) &Buf).
split;[split;[exact X|split;[exact C|]]|exact Buf].
intros addr H;rewrite(Obs addr H);exact(f_equal(fun x=>memory x addr)Eq). }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main start en_d z op _ _ ret(YG6 op Byte)(YG5 op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main start en_d z op _ _ exn(YG6 op Byte)(YG5 op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)). }
destruct(YaC YE Yz a)as(kk&W).
destruct(Yg2 a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(Pcl z u eq_refl(Transfer z _ Run eq_refl))as((Xu&Cu&Ou) &Bu).
assert(Mu:mapped u)by exact(YI _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split;[exact(YfXX a u out root stack ev rec tail l bs tx msg fence first exn Mu N Xu Cu Ou Er Handler)|].
destruct(Yie u out exn(proj1 Mu)Er Handler)as(err&ls&z' &v& -> &Arg&Exc&End).
pose proof Xu as(((Evu&Curu&Emu&_) &_&_) &_).
change(Yae(Yj out)ev);rewrite End.
exact(YdcY(set_locals ls(dec_clock u))z' ev rec err v Mu Emu Evu Curu Fe Gap Arg Exc Bu).
Qed.
End QbT6.
Module Q3x.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbz QsY Qky QaU Qao QdH QeY Qa9 Qan QaV Qah Qac QaG.
Local Opaque evaluate guestAst Yi.
Import Qjl QaF Qbd Qab QaH FrameIterationWork.
Local Opaque dispatcher.
Import Qjc QbSy QbSz Q8L QbE Qaq QdS.
Import QbT4 QbT5 BBCopy.
Import QLz Qem.
Theorem YgDz input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yer h ->Yae h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r -> (exists aa ak,Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y) /\ Yae y ev/\(YdK h ev ->Yik h y ev rec).
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgDS input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site Time Order Bh Live Floor U V Run Good Ty)as[(Done&Bt&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&G&Tail&Frame)].
- split;[exists a,b;exact Done|exact(conj Bt K)].
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yae v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9G h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgDx h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YffQ u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r Mu Iu Bu Span Tail Good)as(I&Bt&K).
split.
+exists aa,ak;exact(Ygq h last y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak Frame I).
+split;[exact(Yee last y ev(f_equal(@Yx _)Frame)Bt)|].
intro Al;exact(YnH h last y ev rec(f_equal(@Yx _)Frame)(K(G Al))).
Qed.
Theorem YgE0 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yer s ->Yae s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeZ s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(YgDO main sys s t 60 ev rec bs pl rows n bo arr tx log builder msg fence first a b ltac:(cbn;auto 8)At Fetch Ms Fr Lo Gap(conj(conj St Ix)(conj St L))_ Call).
intros h y r Site Eq((_&Ih) &LF)Run Good.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yee s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:Yer h).
{ intros child A;change(Yzr(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
destruct(YgDz input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Run Good)as(Post&_).
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[exact(conj(proj1 Ly)Iy)|exists aa,ak;exact Ly].
Qed.
Import QbT6.
Theorem YgE1 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yer s ->Yae s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeZ s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) -> (rj_inv s ev rec tail l bs tx msg fence first t/\Yae t ev) /\ YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
split.
2:{ exact(YgE0 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call). }
refine(YgDy main sys s t root stack ev rec tail l 60 bs tx msg fence first ltac:(cbn;auto 8)At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_&_&LF&Ih).
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yee s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:Yer h).
{ intros child A;change(Yzr(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
destruct(YgDz input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Run Good)as((_&_&_&Jy&_) &By&_).
exact(conj Jy By).
Qed.
End Q3x.
Module Qgx.
Import QU Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa4 Qao Qad Qmg QbE Qar Qci Qai Qcm QY Qjl Qnd QgR QaG QbW Qkj QdZ QZ QaF Qaa Qab Qac QhK Qgk Qmp QkE QdM Qfs Qcn Qds.
Import Ql8 Qnu BBCopy Qae Qlb.
Import QmA Qns Qan Qo5.
Definition Ynd {F}(s:state 64 F)(v:N):Prop:=v=32 \/((v=55 \/v=57 \/v=62 \/v=94) /\Yer s) \/v=81 \/(exists rev,v=YMO rev) \/((v=82 \/v=83) /\forall ev,YF s ev ->YMg(memory s)ev=true).
Lemma YgE2 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s ->Ynd s v ->QXL.Y5Q s ->mapped s ->YZ s ->YaB s ev rec ->Yae s ev ->eval s Yaq=Some(ValWord(n2w v)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall key,List.In key YmU ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call.
pose proof(proj1 X)as St;pose proof St as(E&R&_&Bank).
assert(Weaken:(Ya7 t ev rec/\(forall key,List.In key YmU ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Ya7 t ev rec/\(forall key,List.In key YmU ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros(S&K&Keep);split;[exact S|split;[exact K|]];intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia. }
destruct Kind as[->|Kind].
- destruct(YfWW input ctxt s0 k s t ev rec hp Decl Site Fetch M Fr Lo Gap X Buf A Ptr Kready Call)as(S&K&Keep).
split;[exact S|split;[exact K|]];intros;apply Keep;lia.
- destruct Kind as[(Copy&Ready)|Kind].
+destruct(Yvw s ev Buf A(Ready ev E))as(Lc&Gc&GM&Al&Roof).
destruct Copy as[->|[->|[->| ->]]].
*apply Weaken;exact(YfOC input ctxt s0 k s t true ev rec _ _ Decl Site Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
*apply Weaken;exact(YfOC input ctxt s0 k s t false ev rec _ _ Decl Site Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
*apply Weaken;exact(YfNu input ctxt s0 k s t ev rec _ _ Decl Site Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
*destruct(YfU1 input ctxt s0 k s t ev rec hp _ _ Decl Site Fetch M Fr Lo Gap X Buf A Ptr Lc Gc GM Al Roof Call)as(S&K&Keep).
exact(conj S(conj K(fun addr _=>Keep addr))).
+apply Weaken;destruct Kind as[->|[(rev& ->)|(Store&Check)]].
*exact(YfM1 s t ev rec Fetch M Fr Lo Gap St Buf A Call).
*exact(YfNW input ctxt s0 k s t rev ev rec Decl Site Fetch M Fr Lo Gap X Buf A Call).
*destruct(Ye2V s ev rec Fr St Buf(Check ev E))as(cur&gas&Lc&Gc&GM&Al&Roof).
destruct Store as[->| ->].
-- exact(YfN8 s t ev rec cur gas Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
-- exact(YfMy s t ev rec cur gas Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
Qed.
Lemma YgE3 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s ->Ynd s v ->w2n YG<=w2n bs ->QXL.Y5Q s ->mapped s ->YZ s ->YaB s ev rec ->Yae s ev ->eval s Yaq=Some(ValWord(n2w v)) ->YuC bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Decl Site Kind Sponge Kready M A X Buf Fetch(Ix&child&r&a&b&Fr&Lo&Gap&St&L)Call.
pose proof(proj1 X)as(E&R&_&Bank);pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Ptr&Align&Lim&_).
pose proof(YgE2 input ctxt s0 k s t v ev rec hp Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call)as(Stack&Keys&Interval).
assert(Low:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros addr Start Stop;apply Interval;lia).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Ht:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact Ptr).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;auto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;auto).
pose proof(YfZA s t bs pl rows n bo arr tx log builder msg fence first hp hp Ix Ptr Ht Align(conj(N.le_refl _)Lim)BG TG Dom Byte Low)as IxT.
split;[exact IxT|].
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap(conj Stack _)))).
destruct L as(G& (floor&Rows) &Links).
split;[exact(proj1(proj1 IxT))|].
assert(Slots:(forall off,off=168 \/off=176 ->Yl t ev off=Yl s ev off) -> (exists h,Qjm.Yfs t h ev a b) /\Qb0.Ybh t ev msg).
{ intro Keep;destruct(YfZB s t bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Ptr Rows Links Dom Byte Low Keep)as(Rt&Lt);split;[exists hp;exact Rt|exact Lt]. }
apply Slots.
intros off O.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Top&_);change scratchEnd with 2965299200 in Top;change(dimword 64)with 18446744073709551616;lia).
assert(H:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yo;lia).
assert(D:forall i,i<=232 ->i<>off ->(ev+n2w off)%w<>(ev+n2w i)%w).
{ intros i B N Eq;apply(f_equal w2n)in Eq;rewrite H,Yo in Eq by lia;lia. }
assert(Cls:YmS ev rec(ev+n2w off)%w).
{ split;[right;lia|intros i I;apply D;cbn in I;intuition lia]. }
assert(Out:Ye9 ev rec(ev+n2w off)%w).
{ split;[intros i I;apply D;cbn in I;intuition lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite H,Yo in Eq by lia;lia. }
assert(Cp:cellP s ev rec(ev+n2w off)%w(memory s(ev+n2w off)%w)).
{ split;[exact X|split;[|reflexivity]].
destruct Bank as(base&sp&cap&fp&top&B&_&C&_&_&_&End&_).
intros base' cap' B' C';rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia.
}
pose proof(D 32 ltac:(lia)ltac:(lia))as N32;pose proof(D 40 ltac:(lia)ltac:(lia))as N40.
unfold Yl;destruct Kind as[->|Kind].
- exact(YfWU input ctxt s0 k s t ev rec _ Decl Site Fetch M Fr Gap Lo Cls Out ltac:(lia)N32 N40 Buf A Cp Kready Call).
- destruct Kind as[(Copy&Ready)|Kind].
+destruct(Yvw s ev Buf A(Ready ev E))as(Lc&Gc&GM&Al&Roof).
destruct Copy as[->|[->|[->| ->]]].
*exact(YfOA input ctxt s0 k s t true ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(YfOA input ctxt s0 k s t false ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(YfNs input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
*exact(YfTz input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Lo Cls Out ltac:(lia)N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
+destruct Kind as[->|[(rev& ->)|(Store&Check)]].
*exact(YfLz s t ev rec _ Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Cp Call).
*assert(Away:forall i,List.In i YSI ->YmA(w2n ev+i)8(ev+n2w off)%w).
{ intros i I;unfold YmA;cbn in I;intuition lia. }
exact(YfNU input ctxt s0 k s t rev ev rec _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Away Buf A Cp Call).
*destruct(Ye2V s ev rec Fr St Buf(Check ev E))as(cur&gas&Lc&Gc&GM&Al&Roof).
destruct Store as[->| ->].
-- exact(YfN6 s t ev rec _ cur gas Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
-- exact(YfMw s t ev rec _ cur gas Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
Qed.
Import Qgw QeO Qa3 QnR QeY Qpe Qb5.
Definition YgE4 {F}(s:state 64 F)v:Prop:=List.In v YfS \/List.In v YgB3/\YgB5 s v.
Lemma YgE5 {F}(s:state 64 F)v: ~Ynd s v ->YH7 v ->YgE4 s v.
Proof.
intros No[W|[Range|[IsMload|[Hash|[Ret|Rev]]]]];[now left| | | | |].
- right;split;[exact Range|].
destruct(classic(YgB5 s v))as[Failed|Safe];[exact Failed|].
exfalso;apply No;right.
assert(Split:(v=55 \/v=57 \/v=62 \/v=94) \/v=82 \/v=83)by(cbn in Range;intuition congruence).
destruct Split as[Copy|Store].
+left;split;[exact Copy|];intros ev Active.
unfold Yzr;apply andb_true_iff;split.
*apply N.eqb_eq;apply NNPP;intro Bad;apply Safe;exists ev;split;[exact Active|now left].
*apply N.leb_le;apply N.nlt_ge;intro Bad;apply Safe;exists ev;split;[exact Active|].
right;right;split;[cbn;intuition congruence|exact Bad].
+right;right;right;split;[exact Store|];intros ev Active.
unfold YMg;apply andb_true_iff;split.
*apply N.eqb_eq;apply NNPP;intro Bad;apply Safe;exists ev;split;[exact Active|now left].
*apply N.ltb_lt;apply N.nle_gt;intro Bad;apply Safe;exists ev;split;[exact Active|].
right;left;split;[cbn;intuition congruence|exact Bad].
- exfalso;apply No;right;right;now left.
- exfalso;apply No;now left.
- exfalso;apply No;right;right;right;left;exists false;exact Ret.
- exfalso;apply No;right;right;right;left;exists true;exact Rev.
Qed.
Import QT Q3x QbSy Qgo Qzy Qad QbN Qky.
Definition selfbalance_ready(s:state 64 HostMemory.HostMemory)bs tx:Prop:=forall ev,YF s ev ->exists cm target,w2n cm+40<=scratchStart/\Yl s ev 112=Word cm/\Yl s cm 32=Word target/\ (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall h en,Yj h=Yj s ->reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en ->Yem en bs tx target).
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmQ HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>YeZ x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (YuC(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YgE6(head:state 64 HostMemory.HostMemory)lower:Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Y0h head a b ->~YeuT a -> ~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Y0h head a b ->RH a ->~Ynd a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->(w2n op=60 ->~Yer a) ->(w2n op=71 ->~selfbalance_ready a bs tx) -> (~Yk3 op ->w2n op<>64 ->w2n op<>92 ->~Yden a op ->~Yfd a op ->YgE4 a(w2n op) -> (forall ev,YF a ev ->Ybn a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->~Yf6E a op ->~Yfd a op ->YgE4 a(w2n op) ->W b)).
End Residual.
Section JointSteps.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Earlier:=(YBa start head bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgE7 lower:Prop:=forall cut,lower<=cut ->Earlier cut ->YgB7 start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\ YgE6 bs pl rows n bo arr tx log builder msg fence first head cut.
Theorem YgE8 lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YgE7 lower ->YgD3 start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros Decl Eq Sponge M Base Root U P Sys Path SysTime Steps cut Le Before.
destruct(Steps cut Le Before)as(Writers&Finish&Dispatch).
split;[exact Writers|split;[exact Finish|]].
intros a b op At Fetch Run Time Origin Live.
destruct(classic(Ynd a(w2n op)))as[H|No].
2:{ destruct(classic((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60/\Yer a \/w2n op=71/\selfbalance_ready a bs tx))as[Account|Other].
{ destruct Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(Before pre Prefix On ltac:(lia))as(((Full&C) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buffer&_) &_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0 pre a pre root stack ev rec tail l bs tx msg fence first N Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(proj1(proj1 Xa))as(E&R&_).
destruct Live as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Site:reached QG.entry_call(set_clock k s0)Yz a)by(rewrite<-Eq;exact(reached_trans _ _ _ _ _ _ Root At)).
pose proof(YfP input ctxt s0 k a bs tx Decl Site Bs Ts BT ltac:(lia))as Order.
assert(Sy:reached QG.entry_call(set_clock k s0) (Yh guestFn_process_unchecked_system_transaction)sys)by(now rewrite<-Eq).
unfold w2w in Fetch;destruct Account as[Code|[(Code&Span)|(Code&Ready)]].
{ destruct(YgDQ input ctxt s0 k sys a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak Decl Code Sy(reached_trans _ _ _ _ _ _ Path At)ltac:(rewrite<-Eq;exact U)ltac:(rewrite<-Eq;exact P)SysTime Sponge Order N Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run)as(I&W).
split;intros;assumption. }
{ rewrite Code in Fetch.
assert(Buf:Yae a ev)by(change(Yae(Yj a)ev);rewrite Frame;exact Buffer).
destruct(YgE0 input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak Decl Span Buf Sy(reached_trans _ _ _ _ _ _ Path At)ltac:(rewrite<-Eq;exact U)ltac:(rewrite<-Eq;exact P)SysTime Sponge Order N Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run)as(I&W).
split;intros;assumption. }
rewrite Code in Fetch;destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
destruct(YgDP input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak Decl Sy(reached_trans _ _ _ _ _ _ Path At)ltac:(rewrite<-Eq;exact U)ltac:(rewrite<-Eq;exact P)SysTime Sponge Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run)as(I&W).
split;intros;assumption. }
destruct(Dispatch a b op At Fetch Run Time Origin Live No(fun code=>Other(or_introl(or_introl code))) (fun code=>Other(or_introl(or_intror(or_introl code)))) (fun code=>Other(or_introl(or_intror(or_intror code)))) (fun code span=>Other(or_intror(or_introl(conj code span)))) (fun code ready=>Other(or_intror(or_intror(conj code ready)))))as(I&W).
split;[intros Ar B T N Pr C;exact(I Ar B T N Pr(YgE5 _ _ No C))|intros Ix Ar B T N Pr C;exact(W Ix Ar B T N Pr(YgE5 _ _ No C))]. }
destruct Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(Before pre Prefix On ltac:(lia))as(_& (ev&rec&tail&root&stack&X&_&_&_&_&Buf&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head pre Prefix))as Visit.
pose proof(Ymi start pre Yb8 lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Fr:Yj a=Yj pre)by exact Frame.
assert(A:YZ a)by(change(YZ(Yj a));now rewrite Fr).
assert(E:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Fr).
assert(B:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Fr).
unfold w2w in Fetch.
assert(Site:reached QG.entry_call(set_clock k s0)Yz a)by(rewrite<-Eq;exact(reached_trans _ _ _ _ _ _ Root At)).
destruct(YgE3 input ctxt s0 k a b(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first Decl Site H Sponge(YUi start a M Base(reached_trans _ _ _ _ _ _ Root At)) (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))A E B Fetch Live Run)as(I&W).
split;intros;assumption.
Qed.
End JointSteps.
End Qgx.
Module QbT7.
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
Import QjI QVg QtO QLz QzC Qas QZ QT QU Qky Qod Qan Qem Qaa Qah QqO Qgo QaU QsY Qyl QQ QbM Qbz Qbd Qac Qai QJ QY QN Qkl QG Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YgE9 input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_selfbalance)h ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->rj_inv h ev rec tail l bs tx msg fence first h ->Yew h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en ->Yem en bs tx target) ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->lower<=clock t ->YdK h ev ->Yik h t ev rec.
Proof.
intros D start Root N Lim Ptr Target Live IS Sponge U P TK Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Live0:Yid h ev rec)by exact(conj(proj1(proj1 Live))Al).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YsC,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(YEz YsC h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee);destruct o;exact Good||contradiction. }
pose proof(Yue h mid h root stack ev rec tail l bs tx msg fence first YsC 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(YEz YsC h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee Logic.I)as Credit.
pose proof(YrM YsC h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:Yl mid ev 112=Word cm).
{ unfold Yl;rewrite(YfZF h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid cm 32=Word target).
{ unfold Yl;rewrite(YfZF h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YGx]balance_tail)in*.
assert(At:reached(Yh guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YGx])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZG mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YGx](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(YkH mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(Yj0 mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Key:Yem en bs tx target).
{ destruct TK as[Lo|[(Hi&Fit)|Gen]].
- exact(Yddc en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo).
- left;exact(conj Hi Fit).
- exact(Gen en GetAt). }
destruct(Ygr en bs tx target(proj2(proj2(proj1(proj2 ISe))))Key)as(Kp&Kb).
assert(Ka:Ya en(strlit "addr")target)by(unfold Ya,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ya8 _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
pose proof(YPJ input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root GetAt)U P Body ltac:(lia)N Ien(proj1(proj1(proj2 ISe)))Sponge target Kp Kb Ka Spen SpLo SpRec)as Lz.
assert(Z:Yik h z ev rec).
{ apply(YqF h en z ev rec(YnH h mid en ev rec eq_refl Credit) (proj1(proj1 Lz))).
intros i I;unfold Yl.
assert(O:w2n(ev+n2w i)%w=w2n ev+i).
{ apply Yo;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
change(dimword 64)with 18446744073709551616;destruct I as[->|[->| ->]];lia. }
exact(Y5B input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root GetAt)(proj1(proj1(proj2 ISe)))target Kp Ka Spen ltac:(rewrite O;lia)ltac:(rewrite O;lia)U P Body ltac:(lia)). }
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as<- <-.
refine(YnH h fin _ ev rec eq_refl _).
pose proof(YnH h z last ev rec eq_refl Z)as Last.
apply(YHr h last fin ev rec Last).
apply(YEz balance_tail last fin ev rec 3 o selfbalance_tail_checked(YI _ _ _ _ Body Mm)Fr Gap(proj1 Last)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yis(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End QbT7.
Module QbT8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import QfD.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Definition YgEA:=strlit "op_selfbalance".
Example Yai0:exists cost,Yge(n2w 71)dispatcher=Some(cost,Some(Ykk YgEA)).
Proof. vm_compute;eexists;reflexivity. Qed.
Example balance_lookup:lookup_code Yi YgEA(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)).
Proof.
unfold lookup_code;assert(Fn:FLOOKUP Yi YgEA=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity);rewrite Fn.
match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;constructor);rewrite B end;reflexivity.
Qed.
End QbT8.
Module Qx3.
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
Import Qzq Qgx QLz QXW QbT7 Qas QOA QT Qky QfD Ql9 Qan Qem QaF QqO QbT8 Qgo QaU Qxe QsY QQ QbM Qbz Qbd Qac Qai Qaz QC7 QJ QgH QY QN Qkl QG Qap Qf3 QuN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Lemma YPO {F} root(start s t:state 64 F) (op:word 64)f body: (exists cost,Yge op dispatcher=Some(cost,Some(Ykk f))) ->FLOOKUP Yi f=Some([],(body,One)) ->reached root start Yz s ->eval s Yaq=Some(ValWord op) ->mapped s ->evaluate(Yz,s)=(None,t) ->reached root start body(set_locals FEMPTY(dec_clock(YaY s op))).
Proof.
intros(cost&R)Fn Root Fetch M Call.
set(en:=YaY s op).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->reached root start body(set_locals FEMPTY(dec_clock en))).
{ intros z r Run Good.
pose proof(YGY _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlD _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKk en z _ r LeafRun Good)]]. }
assert(Inside:reached root start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
exact Inside. }
destruct(YaC YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run&_)|(exn&h&Run&_)]).
- exact(Action z _ Run Logic.I).
- exact(Action z _ Run eq_refl).
Qed.
Theorem YgEB input ctxt s0 k s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->nested_frames root stack((ev,rec)::tail) ->selfbalance_ready s bs tx ->rj_inv s ev rec tail l bs tx msg fence first s ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YdK s ev ->YdO s t ev rec/\YdK t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start M Root N Ready Live IS Sponge U P Fetch Run Low Al.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Fn:FLOOKUP Yi YgEA=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(YPO _ _ s t _ _ _ QbT8.Yai0 Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 71))))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
destruct(Ready ev(proj1(proj1 IS)))as(cm&target&Lim&Ptr&Tgt&Key).
assert(K:w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en ->Yem en bs tx target).
{ destruct Key as[A|[A|A]];[now left|right;now left|right;right;intros en;exact(A h en eq_refl)]. }
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w 71))=(r,z) ->Yah r ->YdO s z ev rec/\Yik s z ev rec).
{ intros z r Step Good.
refine(YzX(YaY s(n2w 71))z _ _ _(fun x=>YdO s x ev rec/\Yik s x ev rec)r QbT8.Yai0 QbT8.balance_lookup eq_refl Ms _ _ Step Good).
- intros x y Eq(B&C);exact(conj(Ysj s x y ev rec Eq B)(YnH s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N eq_refl Live)as(Xh&Ch&_).
assert(J:rj_inv h ev rec tail l bs tx msg fence first h)by exact(conj Xh(conj Ch(fun _ _=>eq_refl))).
assert(Ix:Yew h ev rec bs pl rows n bo arr tx log builder msg fence first)by exact(YkH s h ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl IS).
destruct(YfeC input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target D Site N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time)as(X&_&Obs).
split;[exact(conj(proj1 X)Obs)|].
exact(YgE9 input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target D Site N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time Al). }
split;[exact(Y7R s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_&L) &B).
exact(conj L B).
Qed.
End Qx3.
Module QoP.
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
Import Qzq QLz QzC QXW Qx3 QbN8 QbN7 QbIb Qe0 QbIa QbIZ QbIT QbIO QT Qag QfD QYJ Ql9 QSn Qayw Qayv Qem QaF Qao Qayy Qzy QaxN QaU Qxe QdH QQ Qa9 Qbd Qac Qaf Qc4 QJ QY QaxM QN QG Qf3 Qay QuN Qby.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Example sload_route:exists cost,Yge(n2w 84)dispatcher=Some(cost,Some(Ykk(strlit "op_sload"))).
Proof. vm_compute;eexists;reflexivity. Qed.
Theorem YgEC {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb a b:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->let h:=set_locals FEMPTY(dec_clock(YaY s(n2w 84)))in(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YQ0 h rec bs pl rows n bo arr tx log builder msg fence first ev ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\YdK t ev/\spendable t ev<=spendable s ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Order h All Frames Fetch Run.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w 84))=(r,z) ->Yah r ->YdO s z ev rec/\Yik s z ev rec).
{ intros z r Step Good.
refine(YzX(YaY s(n2w 84))z _ _ _(fun x=>YdO s x ev rec/\Yik s x ev rec)r sload_route(Yxw _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq(B&C);exact(conj(Ysj s x y ev rec Eq B)(YnH s x y ev rec Eq C)).
- intros y o Body Flow.
exact(Yfgr h y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Kb Lo Hi All Order Frames Live Body Flow). }
split;[exact(Y7R s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_&L) &B).
exact(conj L B).
Qed.
Import Qai QaV.
Import Qjo Q0s QbNB QbIN QbX Qab SiteTracker.
Import QcD Qat.
Definition YO0 {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->exists ws item,Ya6 start ws/\ (forall b len,Yoo ws item b len ->YU b len bs 80) /\ YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Lemma YgED {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->YO0 start(Yj h)bs pl rows n bo arr tx log builder msg fence first ->YfvB start h bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M R Ev Fr Kb Lo Hi Sk Order Head site x args ls rt L Here En.
destruct(Head kb Kb)as(ws&item&Work&_&Start).
pose proof(YfZ1(Yj h)h ws item kb bs pl rows n bo arr tx log builder msg fence first Start Lo Hi Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YVF h bs pl rows n bo arr tx log builder msg fence first ev kb a b R Lo Hi)as Ready.
destruct(QbIN.Yfgf h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 R)Ev Fr(proj2(proj2 R))Kb Lo Hi Sk Order Ready x site(strlit "get_storage")args L Here(or_intror eq_refl))as((_&_& (_&Skx) &_) &Out).
split;[exact Skx|exists ws,item;split;[exact Work|]].
pose proof(proj1(proj2 Input))as Apart.
split;[exact Apart|].
exact(YfYx x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
Qed.
Theorem YgEE input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YO0 start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\YdK t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&_&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YLM input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YPO main sys s t _ _ _ sload_route Fn Path Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 84)))).
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(YgED start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Ms Ready(proj1(proj1(proj1 Live)))Fr Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi(proj2(All _ _ Path))Order Head)as Entry.
pose proof(YfvD input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfus start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfh5 start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfh8 input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(Yfup input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfh3 input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
refine(YgEC s t ev rec bs pl rows n bo arr tx log builder msg fence first kb a b Ms Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi Order _ Frames Fetch Run).
intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))).
Qed.
End QoP.
Module QbT9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC QcD QoP QeG QoN QbX Qab Qbi QaK QN Qat Qct QT Qf7 QhU QG QJ.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
  Theorem YgEF {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:Yb0 s bs ws item ->sourceBase<=w2n ws ->Ya6 start ws -> (forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n ws) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YO0 start(Yj s)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Low Work Keys(hp&old&fresh&warm&Layout)kb At.
specialize(Keys kb At).
pose proof Layout as(H&A&Cap&BT&TF&FM&MF&FH&_&_&_&_&_&Gr&_).
assert(Span:forall b len,Yoo ws item b len ->w2n ws<=w2n b/\w2n b+len<=w2n bs).
{ intros b len Seg;split.
- destruct Seg as[(-> &_)|S];[lia|].
pose proof Cache as(_&_&_&Gap&Ready).
pose proof(Yt3 s bs item Ready b len S);lia.
- exact(proj2(proj2(YlI s bs ws item Low Cache b len Seg))). }
exists ws,item;split;[exact Work|].
split;[intros b len S;left;exact(proj2(Span b len S))|].
split.
- exists hp;split;[exact H|split;[exact A|split;[exact Cap|split;[exact Low|]]]].
exact(YiZ s(Yj s)bs hp ws item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- split.
+intros b len S;destruct(Span b len S);pose proof(YlH bs ltac:(lia));left;lia.
+split.
*intros b len S;destruct(Span b len S);right;lia.
*exists hp,old,fresh,warm;split.
{ exact(YrW s(Yj s)bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout H A(conj(N.le_refl _)Cap)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
intros r I b len c k S T.
destruct(Span b len S).
destruct(proj1 Gr r I)as((Base&Width&Stride&Rep) &Away).
destruct(YcI s hp _ _ _ _ Rep Base Stride c k T)as(B&Min&End).
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early T).
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
left;lia.
Qed.
Theorem YgEG input ctxt s0 k sys p s bs pl rows n bo arr tx log builder msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->Yb0 s bs ws item ->Ya6 start ws ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YO0 start(Yj s)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Path Cache Work Run.
refine(YgEF start s bs pl rows n bo arr tx log builder msg fence first ws item Cache _ Work _ Run).
- eapply N.le_trans;[|exact(proj1 Work)];vm_compute;discriminate.
- intros kb At.
pose proof(YfYU input ctxt s0 k sys p s kb ws D Sys Path At(proj1 Cache));lia.
Qed.
End QbT9.
Module QbTA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QtN QLz QzC QN4 QbI8 QXW QZ Qgz Ql9 QbW Qem QaF Qaa Qao QbQA QaG QmH QaU QQ Qbd Qb4W Qb5 Qaj Qbu QN Q8V Qgp Qa3 Qf3 QYY.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Lemma YgEH {F}(s z:state 64 F)ev rec(b:word 8)r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ybn s ev 16<YuL(w2w b) ->evaluate(dispatcher,YaY s(w2w b))=(r,z) ->Yah r ->YdO s z ev rec.
Proof.
intros M Fr Gap(St&Bank&Record)Short Step Flow;set(en:=YaY s(w2w b))in*.
set(P:=fun x:state 64 F=>(YSd s x ev rec/\Yei s x ev rec) /\Yvi x ev rec).
assert(Data:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y Eq((Live&Watch) &B);split;[split;[exact(Ye1X s x y ev rec Eq Live)|]|exact(YdfK x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(Yeqp ev rec P(fun x H=>proj1(proj1(proj1 H)))Data _ en z(w2w b)r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last(Live&B)Entry Call Good;split.
- exact(Yg2I s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(Yg2J x ev rec f args cost p ls rt o last Price Mx Fx(proj1(proj1(proj1 Live)))Entry Call Good B). }
destruct Body as(((Live&_) &Watch) &B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e&c&E&C&Fe&Low&G&Old).
unfold YF in E;rewrite(proj1 St)in E;injection E as<-;rewrite(proj1(proj2 St))in C;injection C as<-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->Yl z rec i=Yl s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold Y8;change(theWord(memory z(rec+n2w 48)%w))with(theWord(Yl z rec 48));change(theWord(memory z(rec+n2w 56)%w))with(theWord(Yl z rec 56));rewrite !W by lia;exact Old.
Qed.
Lemma YgEI {F}(s t:state 64 F)ev rec(op:word 8): (YsF s op \/Yss s op) ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\YdK t ev/\spendable t ev<=spendable s ev.
Proof.
intros Case Fetch M Fr Gap(Stack&L)Call.
pose proof(proj1 Stack)as St.
split.
{ destruct Case as[E|(e&Active&Short)].
- exact(YfeQ s t ev rec op E Fetch M Fr Gap Stack Call).
- unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
exact(Yg2K s t ev rec op M Fr Gap Stack Short Fetch Call). }
assert(Action:forall z r,evaluate(dispatcher,YaY s(w2w op))=(r,z) ->Yah r ->Yik s z ev rec).
{ intros z r Step Flow.
assert(Sz:YaB z ev rec).
{ destruct Case as[E|(e&Active&Short)].
- exact(YeA s z ev rec(f_equal(@Yx _) (YfeP s z op r E M Step Flow))Stack).
- unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
exact(proj1(YgEH s z ev rec op r M Fr Gap Stack Short Step Flow)). }
set(en:=YaY s(w2w op))in*.
set(Q:=fun x:state 64 F=>YSd s x ev rec/\globals x=globals s/\ forall a,YNO ev a ->memory x a=memory s a).
assert(Act:Q z).
{ pose proof Step as Run;pose proof Flow as Good.
destruct Case as[Early|(e&Active&Short)].
{ pose proof(YfeP s z op r Early M Run Good)as Eq.
assert(G:globals z=globals s)by exact(f_equal(@globals 64 F)Eq).
assert(W:memory z=memory s)by exact(f_equal(@memory 64 F)Eq).
split;[apply(Ye1X s s z ev rec(f_equal(@Yx F)Eq));exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))|].
split;[exact G|intros a _;now rewrite W]. }
unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
refine(Yeqp ev rec Q(fun x H=>proj1(proj1 H))_ _ en z(w2w op)r Short eq_refl M Fr(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(conj eq_refl(fun _ _=>eq_refl)))Run Good).
- intros x y E(C&G&W);split;[exact(Ye1X s x y ev rec E C)|].
split;[exact(eq_trans(f_equal snd E)G)|intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A)].
- intros site x f args cost Price Mx Frame Here p ls rt res y(C&G&W)Entry Body End;split.
+exact(Yeqq s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+destruct(Y36 x ev f args cost p ls rt res y Price Mx Fr(proj1(proj1 C))Entry Body End)as(K&Keep).
split;[now rewrite K|intros a A;rewrite Keep by exact A;exact(W a A)]. }
destruct Act as(_&_&W).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Keep:forall i,32<=i<=192 ->Yl z ev i=Yl s ev i).
{ intros i I;apply W;split.
- intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(YsK s z ev L(Keep 32 ltac:(lia))))|].
rewrite(YO2 s z ev(Keep 64 ltac:(lia))(Keep 192 ltac:(lia)));lia. }
destruct(metered_dispatch s t ev rec _ Fetch M Fr Gap Action Call)as((_&Al) &Pay);exact(conj Al Pay).
Qed.
End QbTA.
Module Ql6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSX QlR Qhn Qep QbSf QeO QXW QbTA QcI Qgz QbW Qem QaF Qcp FrameIterationWork Qa4 QbT Qam QaG Qcm Qbq QaR QQ QaH Qbz Qb6 Qbd Qac Qaz Qb5 QlQ QJ Qab Qaj QY QVQ QN Qgp QG Qap Qf3 Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Definition YgEJ {F}(s t:state 64 F)j:=YbH s t j \/ (~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ ~YsF s b/\ ~Yss s b/\ (List.In(w2n b)YfS)).
Lemma YgEK {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yb8 s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->YbZ start s ->YZ s ->YDy s base credit ->credit<=30000002 ->source_work YE YR(dec_clock s)=Some j ->~YbH(dec_clock s)t j ->eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) -> (YsF(dec_clock s)b \/Yss(dec_clock s)b) ->YCn t base/\YFY s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfe s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Ykm _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(YlZ(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdK s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybj(YaX(dec_clock s))pc)in*.
destruct(YgEI en u ev rec b Rule Fetch Ms Fr Gap(conj Live Aligned)Call)as((Next&Keep) &Len&Pay).
destruct(proj1(YeA u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
assert(Obs:Yei s t ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a A). }
split.
- refine(YgBa s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(YsK u t ev Len);now rewrite(f_equal(@memory 64 _)End:memory t=memory u).
- intros _ _ _ _ _.
destruct(YDa(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgCB s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yj t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
Definition YgEL {F}(start head:state 64 F)cut:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDy x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->YgEJ(dec_clock x)y j ->YCn y base/\YFY x y credit.
Theorem YgEM input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->YgBV x) ->YgEL start head cut ->YgBM start head cut.
Proof.
intros D start M Root Block Steps.
apply(YgCg input ctxt s0 k head cut D M Root Block).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(YbH(dec_clock x)y j))as[Done|NC];[exact(Other(or_introl Done))|].
destruct Pending as[Done|(pc&b&Pc&Fetch&Byte)];[contradiction|].
destruct(classical_dec(YsF(dec_clock x)b \/Yss(dec_clock x)b))as[Short|Long].
- pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head x Prefix))as At.
exact(YgEK start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch Short).
- apply Other;right;split;[exact NC|];exists pc,b;split;[exact Pc|split;[exact Fetch|]].
exact(conj(fun E=>Long(or_introl E))(conj(fun S=>Long(or_intror S))Byte)).
Qed.
End Ql6.
Module QmK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSX QlR Qnd Qgx Qep QbSf Qx3 Ql6 QcI Qas QZ Qky Qgz Ql9 QbW Qan Qem QaF Qcp FrameIterationWork Qa4 QbT Qam QbN QaG QqO Qcm Qbq QaR QQ QbM QaH Qbz Qb6 Qbd Qac Qai Qaz QlQ QJ Qab Qaj QY QVQ QN QG Qap Qf3 Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Import QbE.
Lemma YgEN {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yb8 s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->YbZ start s ->YZ s ->YDy s base credit ->credit<=30000002 ->source_work YE YR(dec_clock s)=Some j ->~YbH(dec_clock s)t j ->eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) -> (forall en u root stack ev rec tail,reached QG.entry_call start Yz en ->reached YR(dec_clock s)Yz en ->Yae s ev ->Yj en=Yj s ->clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaH s ev rec tail ->YaB s ev rec ->YdK s ev ->eval en Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->YdO en u ev rec/\YdK u ev/\spendable u ev<=spendable en ev) ->YCn t base/\YFY s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfe s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Ykm _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(YlZ(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdK s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybj(YaX(dec_clock s))pc)in*.
pose proof(Ykm _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya8 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call)as((Next&Keep) &Len&Pay).
destruct(proj1(YeA u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
assert(Obs:Yei s t ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a A). }
split.
- refine(YgBa s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(YsK u t ev Len);now rewrite(f_equal(@memory 64 _)End:memory t=memory u).
- intros _ _ _ _ _.
destruct(YDa(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgCB s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yj t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
Definition YgEO(s t:state 64 HostMemory.HostMemory)j bs tx:=YgEJ s t j/\ (~YbH s t j ->forall pc,eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX s)pc)Yaq=Some(ValWord(n2w 71)) -> ~selfbalance_ready s bs tx).
Definition YgEP(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDy x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->YgEO(dec_clock x)y j bs tx ->YCn y base/\YFY x y credit.
Theorem YgEQ input ctxt s0 k head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->YgEP start head cut bs tx ->YgEL start head cut.
Proof.
intros D start M Root Sponge U P Le Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(YbH(dec_clock x)y j))as[Done|NC].
- apply Other;split;[exact Pending|contradiction].
- destruct(classical_dec(YgEO(dec_clock x)y j bs tx))as[Rest|Hit];[exact(Other Rest)|].
destruct Pending as[Done|(NCl&pc&b&Pc&Fetch&NE&NS&W)];[contradiction|].
assert(Ready:selfbalance_ready(dec_clock x)bs tx).
{ destruct(classical_dec(selfbalance_ready(dec_clock x)bs tx))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|intros;exact No]. }
assert(F71:eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(n2w 71))).
{ destruct(classical_dec(eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(n2w 71))))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|].
intros _ p E;rewrite Pc in E;injection E as<-;contradiction. }
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full&C) &_) &_&Ix&_).
refine(YgEN start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0 x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
assert(Id:Some(ValWord(w2w b:word 64))=Some(ValWord(n2w 71)))by exact(eq_trans(eq_sym Fetch)F71);pose proof(eq_trans Fe Id)as Fee.
assert(Rdy:selfbalance_ready en bs tx).
{ intros a A;assert(Ax:YF x a)by(change(YF(Yj x)a);rewrite<-Frame;exact A).
destruct(Ready a Ax)as(cm&target&Lim&Ptr&Tgt&Key).
exists cm,target;split;[exact Lim|].
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
unfold Yl;rewrite Mem;split;[exact Ptr|split;[exact Tgt|]].
destruct Key as[K|[K|K]];[now left|right;now left|right;right;intros h a0 E;apply(K h a0);now rewrite E,Frame]. }
exact(YgEB input ctxt s0 k en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D M Caller Nest Rdy(conj Xa(conj Ca(fun _ _=>eq_refl))) (YkH(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))Sponge U P Fee Call ltac:(lia)ltac:(change(YdK(Yj en)ev);rewrite Frame;exact Aligned)).
Qed.
End QmK.
Module QGz.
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
Import Qlk QaD Qjc Qas QZ QT QU QCb Qcl Qaa Qao QaG QQ Qbz Qbd Qbm Qab Qbu Qbk QDq QkQ QN Qau Qc2 QiF Qae QcN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Lemma warm_address_above {F}(s t:state 64 F)ev r hp addr ret:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yq r) ->YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(Y8(memory s)ev 168))by apply Ybt.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s ev 168(Y8(memory s)ev 168)Ev D(Ybt s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
intros a Hi.
rewrite(f_equal(@memory 64 _)EndFrame:memory t=memory mid),(f_equal(@memory 64 _)Inner:memory mid=memory fin).
exact(YM2 en fin hp r addr(n2w 1)rv(proj1(Yij s en hp r eq_refl eq_refl eq_refl Row))Hp Lim Men eq_refl eq_refl eq_refl SetCall a Hi).
Qed.
Lemma YgER {F}(s t:state 64 F)ev r hp addr c ret:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yq r) ->YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run a Hi.
change(evaluate(Seq(If YKz Y06 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(If YKz Y06 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
rewrite(f_equal(@memory 64 _)EndFrame:memory t=memory u).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YKz eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydi s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
rewrite(f_equal(@memory 64 _)Inner:memory u=memory fin).
exact(warm_address_above en fin ev r hp addr rv Fr M Ev S168(Yij s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall a Hi).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;reflexivity.
Qed.
Lemma YgES {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxL,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyQ s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
intros cell HiCell;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
exact(YgER en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(Yij s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.
End QGz.
Module Q56.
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
Import QjI Qxx Qjc Qas QT QU Qky QbI0 QbI1 Qan Qah Qgo QsY QtD QQ QbM Qa9 Qbz Qbd Qac Qai QJ Qeh QgT QY QajV QaK QN Qkl QG Qay Qak Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Theorem YgET input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Ygb ex tx(YD bs) ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run addr Above.
destruct(YaL _ _ _ N)as((_&Gap&_) &_).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Yj0 ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb2 en bs tx)by exact(Yd1 ex en _ _ eq_refl Idx).
assert(Key:Yem en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygr en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y5B input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
destruct(Yfem input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjJ ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPH input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Ydc2 en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yy)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End Q56.
Module QWH.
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
Import QjI QeU Qjc QtO QLz QGz Qas QfX QZ QT QU Qky Qod Qan Qem Qaa QcV Qah QqO Qgo QaU Qbn QsY QdD QQ QbM Qbz Qbd Qff Qac Qai QJ Qeh QgT Qaj QY QN Qkl QG Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Import QXk Q56 QVM Qxx Qay Qa9.
Example size_meter_checks:Yeh(effect_function Yt5 3)size_tail=true/\ Yeh(effect_function Yt5 2)YAs=true.
Proof. vm_compute;split;reflexivity. Qed.
Example account_tail_meter_checks:Yeh(effect_function Yt5 3)YBy=true/\ Yeh(effect_function Yt5 3)Qjc.hash_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YgEU(ext:bool)input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxL(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function Yt5 3)T=true ->Yeh(effect_function YcP 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->Yeh(effect_function Yt5 2)chg=true ->(ext=true ->Yal bs tx) ->reached QG.entry_call start fb h ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->YdK h ev ->Yik h t ev rec.
Proof.
intros D start Shape Ct Cc Ka Kc Fee Order Root Bh Sponge U P Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:Yik h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(YfeY _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done& (K&_) &_)|(u1&l1&_&S1&M1&B1& (K1&_) &_&_&R1&F1)].
{ exact(YqF h h t ev rec Mh(proj1(proj1(proj1(proj2 Done))))K). }
apply(YnH h l1 t ev rec(f_equal(@Yx _)F1)).
pose proof(YqF h h u1 ev rec Mh(proj1(proj1(proj1(proj2 B1))))K1)as G1.
destruct(Yfeb _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (K2&_) &_&A2&_&R2&F2).
apply(YnH h l2 l1 ev rec(f_equal(@Yx _)F2)).
pose proof(YqF h u1 u2 ev rec G1(proj1(proj1(proj1(proj2 B2))))K2)as G2.
destruct(YfeZ _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Done& (K&_) &_)|(u3&l3&c&S3&M3&B3& (K3&_) &_&Loc3&R3&F3)].
{ exact(YqF h u2 l2 ev rec G2(proj1(proj1(proj1(proj2 Done))))K). }
apply(YnH h l3 l2 ev rec(f_equal(@Yx _)F3)).
pose proof(YqF h u2 u3 ev rec G2(proj1(proj1(proj1(proj2 B3))))K3)as G3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlG _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YHr h u3 l3 ev rec G3(YEz chg u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1 G3)E Lf)). }
pose proof(YHr h u3 u4 ev rec G3(YEz chg u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as G4.
pose proof(Yue u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrM chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytl chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeN _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlG _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWC u4 l3 o M4 E5 Good). }
destruct(YfeL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(YgES u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor&Top&_);change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:Yik h u5 ev rec).
{ apply(YqF h u4 u5 ev rec G4(proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;change(w2n Yy)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(Yfer u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YD bs)M4(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypy(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YnH h last l3 ev rec(f_equal(@Yx _)Ft)).
pose proof(Yj0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfeo input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (YjJ u5 en _ _ eq_refl Cache5)(Yd1 u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:Yik h z ev rec).
{ apply(YqF h en z ev rec(YnH h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yl.
exact(YgET input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (YjJ u5 en _ _ eq_refl Cache5)(Yd1 u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body _ ltac:(rewrite Slot by exact I;lia)). }
pose proof(YnH h z u6 ev rec eq_refl Z)as G6.
exact(YHr h u6 last ev rec G6(YEz T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
- destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YnH h last l3 ev rec(f_equal(@Yx _)Ft)).
pose proof(Yj0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yem en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygr en bs tx _(Yd1 u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YPJ input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:Yik h z ev rec).
{ apply(YqF h en z ev rec(YnH h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yl.
exact(Y5B input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia)ltac:(rewrite Slot by exact I;lia)U P Body ltac:(lia)). }
pose proof(YnH h z u6 ev rec eq_refl Z)as G6.
exact(YHr h u6 last ev rec G6(YEz T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.
End QWH.
Module QW5.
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
Import Qzq Qjc QWH QLz QXW Qx3 Qas QT QfD Ql9 Qan Qem QaF QaU Qxe QQ QbM Qbz Qbd Qac Qai QJ QY QN QG Qf3 QuN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import QVM Qzy.
Import Q3x BBCopy QbE QdS QaH.
Inductive account_operation:=ReadHash|ReadBalance|ReadSize|ReadCopy.
Definition YTE(op:account_operation):word 64:=n2w(match op with ReadHash=>63|ReadBalance=>49|ReadSize=>59|ReadCopy=>60 end).
Definition YgEV(op:account_operation):=match op with ReadHash=>guestFn_op_extcodehash|ReadBalance=>guestFn_op_balance|ReadSize=>guestFn_op_extcodesize|ReadCopy=>guestFn_op_extcodecopy end.
Definition Yekp(op:account_operation):=strlit(match op with ReadHash=>"op_extcodehash"|ReadBalance=>"op_balance"|ReadSize=>"op_extcodesize"|ReadCopy=>"op_extcodecopy" end).
Theorem YgEW(op:account_operation)input ctxt s0 k sys s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yer s ->Yae s ev ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->eval s Yaq=Some(ValWord(YTE op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YdK s ev ->YdO s t ev rec/\YdK t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start main M Sys RunAt GlobalTime Ready Buf Live Sponge U P Fetch Run Low Al.
pose proof(reached_trans _ _ _ _ _ _ Sys RunAt)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Live)as N.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Route:exists cost,Yge(YTE op)dispatcher=Some(cost,Some(Ykk(Yekp op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(Yekp op)=Some([],(Yh(YgEV op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(YPO _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(YaY s(YTE op))))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Action:forall z r,evaluate(dispatcher,YaY s(YTE op))=(r,z) ->Yah r ->YdO s z ev rec/\Yik s z ev rec).
{ intros z r Step Good.
refine(YzX(YaY s(YTE op))z _ _ _(fun x=>YdO s x ev rec/\Yik s x ev rec)r Route(Yxw _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq(B&C);exact(conj(Ysj s x y ev rec Eq B)(YnH s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live)as(Nh& (Xh&Ch&_) &Lh&IH).
assert(J:Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj Nh(conj(conj Xh(conj Ch(fun _ _=>eq_refl)))(conj Lh IH))).
pose proof(proj1(proj1 IH))as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Root Bs Ts BT ltac:(lia))as Order.
destruct op.
+destruct(YfeN input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Site J Sponge U P Body Flow Time)as(X&_&Obs).
split;[exact(conj(proj1 X)Obs)|].
exact(YgEU false input ctxt s0 k _ Yj4 Qjc.hash_tail h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tail_meter_checks)eq_refl eq_refl eq_refl eq_refl ltac:(discriminate)Site J Sponge U P Body Flow Time Al).
+destruct(YfeO input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Site J Sponge U P Body Flow Time)as(X&_&Obs).
split;[exact(conj(proj1 X)Obs)|].
exact(YgEU false input ctxt s0 k _ Yj4 YBy h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tail_meter_checks)eq_refl eq_refl eq_refl eq_refl ltac:(discriminate)Site J Sponge U P Body Flow Time Al).
+destruct(Yfet input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Site J Sponge U P Body Flow Time)as(X&_&Obs).
split;[exact(conj(proj1 X)Obs)|].
destruct size_checks as(_&Cc&Ka&Kc).
exact(YgEU true input ctxt s0 k _ YAs size_tail h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_meter_checks)Cc Ka Kc(proj2 size_meter_checks) (fun _=>Order)Site J Sponge U P Body Flow Time Al).
+assert(Rh:Yer h)by exact Ready.
destruct(YgDz input ctxt s0 k sys h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Rh(Yee s h ev eq_refl Buf)Sys(reached_trans _ _ _ _ _ _ RunAt Hit)U P GlobalTime Sponge Order J Body Flow)as((aa&ak&_& (X&_&Obs) &_) &_&G).
exact(conj(conj(proj1 X)Obs)(G Al)).
}
split;[exact(Y7R s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_&L) &B).
exact(conj L B).
Qed.
End QW5.
Module QpQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgx QgR QW5 QlR Qnd Qep QmK QcI Qas Qky Qan Qem QaF Qcp FrameIterationWork Qa4 QbT Qam QaG QqO Qcm Qbq QaR QQ QaH Qb6 Qbd Qai Qaz QJ Qab QY QN QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Import Qaj QT QdS.
Definition YgEX(s t:state 64 HostMemory.HostMemory)j bs tx:=YgEO s t j bs tx/\ (~YbH s t j ->forall pc,eval s(Ybb(strlit "ev")0)=Some pc ->forall op,eval(Ybj(YaX s)pc)Yaq<>Some(ValWord(YTE op))).
Definition YgEY:list N:=[71;84;85;93;160;161;162;163;164;240;241;242;244;245;250;255].
Lemma account_remaining s t j bs tx pc(b:word 8):YgEX s t j bs tx ->~YbH s t j ->eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) ->List.In(w2n b)YgEY/\ (w2n b=71 ->~selfbalance_ready s bs tx).
Proof.
intros((Cases&Self) &Exclude)NC Pc Fetch.
destruct Cases as[Done|(_&p&v&E&F&_&_&W)];[contradiction|].
rewrite Pc in E;injection E as<-.
rewrite Fetch in F;injection F as Eq.
assert(Id:w2n b=w2n v).
{ pose proof(w2n_lt b);pose proof(w2n_lt v).
change(dimword 8)with 256 in*;change(dimword 64)with 18446744073709551616 in Eq.
now rewrite !N.mod_small in Eq by lia. }
rewrite<-Id in W;unfold w2w in Fetch;split.
- destruct W as[H|[H|[H|[H|H]]]].
+exfalso;apply(Exclude NC pc Pc ReadBalance);now rewrite<-H in Fetch.
+exfalso;apply(Exclude NC pc Pc ReadSize);now rewrite<-H in Fetch.
+exfalso;apply(Exclude NC pc Pc ReadCopy);now rewrite<-H in Fetch.
+exfalso;apply(Exclude NC pc Pc ReadHash);now rewrite<-H in Fetch.
+exact H.
- intros Code;apply(Self NC pc Pc);now rewrite Code in Fetch.
Qed.
Definition YgEZ(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDy x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->YgEX(dec_clock x)y j bs tx ->YCn y base/\YFY x y credit.
Theorem YgEa input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->YgEZ start head cut bs tx ->YgEP start head cut bs tx.
Proof.
intros D start main M Sys Path GlobalTime Sponge U P Le Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(YbH(dec_clock x)y j))as[Done|NC].
- apply Other;split;[exact Pending|contradiction].
- pose proof(proj1 Pending)as[Done|(_&pc&b&Pc&Fetch&NE&NS&W)];[contradiction|].
destruct(classical_dec(exists op,eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(YTE op))))as[(op&Hit)|No].
2:{ apply Other;split;[exact Pending|].
intros _ p E h H;rewrite Pc in E;injection E as<-;exact(No(ex_intro _ h H)). }
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full&C) &_) &_&Ix&Warm&_).
refine(YgEN start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0 x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
destruct(Ypc bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
pose proof(proj1(proj1 Xa))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(YkH(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(proj1(YrF x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
exact(YgEW op input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D M Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)GlobalTime Ready(Yee x en ev(f_equal(@Yx _)Frame)Buf) (conj Nest(conj(conj Xa(conj Ca(fun _ _=>eq_refl)))(conj(conj Stack L)(proj2 IH))))Sponge U P(eq_trans Fe(eq_trans(eq_sym Fetch)Hit))Call ltac:(lia)ltac:(change(YdK(Yj en)ev);rewrite Frame;exact Aligned)).
Qed.
End QpQ.
Module QpR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgx QW5 QlR Qnd Qep QmK QcI Qas Qem QaF Qcp FrameIterationWork Qa4 QbT Qam Qcm Qbq QaR QQ QaH Qb6 Qbd Qaz QJ Qab QY QN QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Import Qac Qaj QT.
Import QbSo QpQ Qcl BBCopy QdU QdS Qar Qb5 Qgp.
Definition YgEb:list N:=[71;84;85;93;240;241;242;244;245;250;255].
Lemma YgEc n:List.In n YgEY ->~160<=n<=164 ->List.In n YgEb.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>((160<=?x)&&(x<=?164))||existsb(N.eqb x)YgEb)YgEY=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply andb_true_iff in H as(L&U);apply N.leb_le in L,U;contradiction Ex;auto.
- apply existsb_exists in H as(x&In&E);apply N.eqb_eq in E;now subst x.
Qed.
Definition log_pending(s t:state 64 HostMemory.HostMemory)j bs tx:=YbH s t j \/ (~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ ~YsF s b/\ ~Yss s b/\ List.In(w2n b)YgEb/\(w2n b=71 ->~selfbalance_ready s bs tx)).
Definition YgEd(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDy x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->log_pending(dec_clock x)y j bs tx ->YCn y base/\YFY x y credit.
Theorem YgEe start head cut bs pl rows n bo arr tx log buf address msg fence first lo:mapped start ->reached QG.entry_call start driver head ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->YgEd start head cut bs tx ->YgEZ start head cut bs tx.
Proof.
intros M Root Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Pending))as[Done|(NC&pc&b&Pc&Fetch&NE&NS&W)];[exact(Other(or_introl Done))|].
destruct(classical_dec(160<=w2n b<=164))as[Log|No].
2:{ destruct(account_remaining _ _ _ _ _ pc b Pending NC Pc Fetch)as(In&Self).
apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YgEc _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full&_) &_) &_).
refine(YgEN start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
pose proof(f_equal(@Yx _)Frame)as Eq.
pose proof(Ygk x en root stack ev rec tail l Nest Eq(f_equal(@memaddrs 64 _)Frame)Xs)as Xen.
pose proof(Yee x en ev Eq Buf)as Ben.
assert(Aen:YZ en)by(change(YZ(Yj en));rewrite Frame;exact Arena).
pose proof(proj1(YrF x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
destruct(Yvw en ev Ben Aen(Ready ev(proj1(proj1(proj1 Xen)))))as(H32&H64&Limit&_).
exact(YgCr start en u root stack ev rec tail l(w2n b)_ _ M Caller Log Fe(path_mapped _ _ _ _ M Caller)Nest Xen Ben Aen(Ybt _ _ _)H64 Limit ltac:(change(YdK(Yj en)ev);rewrite Frame;exact Aligned)Call).
Qed.
End QpR.
Module QbTB.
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
Import Qzq Qgx QLz QXW Qas QT QfD Ql9 Qem QaF QaU Qxe QQ QbM Qbz Qbd QJ QN Qf3 QuN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import QbIS QKo QDD QJl FirstDirectRows QzC Qao QaK Qby Qay QaE Qa9.
Example tstore_route:exists cost,Yge(n2w 93)dispatcher=Some(cost,Some(Ykk(strlit "op_tstore"))).
Proof. vm_compute;eexists;reflexivity. Qed.
Theorem YgEf {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\YdK t ev/\spendable t ev<=spendable s ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 93)))).
pose proof(Yha s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w 93))=(r,z) ->Yah r ->YdO s z ev rec/\Yik s z ev rec).
{ intros z r Step Good.
refine(YzX(YaY s(n2w 93))z _ _ _(fun x=>YdO s x ev rec/\Yik s x ev rec)r tstore_route(Yxw _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq(B&C);exact(conj(Ysj s x y ev rec Eq B)(YnH s x y ev rec Eq C)).
- intros y o Body Flow.
exact(Yfgn h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
split;[exact(Y7R s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_&L) &B).
exact(conj L B).
Qed.
End QbTB.
Module QbTC.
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
Import QzC QbTB QT Qag QYJ Ql9 QSn Qayw Qayv Qem QaF Qao Qayy Qzy QaE QaxN QQ Qbd Qac Qai Qaf Qc4 QJ QY QaxM QaK QN QG Qf3.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YgEg input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Yam s bs pl rows n bo arr tx log builder msg fence first ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\YdK t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start main M Base Sys Path Time U P Journal After Fr Gap Live R Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeWB input ctxt s0 k sys lower bs tx D Sys Time U P Bs0 Order)as(log0&bo0&Before&_&_&Globals).
destruct(Globals _ _(reached_root _ _))as(J0&_);rewrite Journal in J0;injection J0 as<-.
destruct(Globals _ _ Path)as(J&Cap&Sk&_).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&_&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YLM input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
exact(YgEf s t ev rec bs pl rows n bo arr tx log builder msg fence first kb(path_mapped _ _ _ _ M Site)Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi Before After J Cap Sk Order Fetch Run).
Qed.
End QbTC.
Module QpP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlR Qnd QpR Qgx Qep QzC QmK QbTC QcI Qas QT QaF Qcp FrameIterationWork Qa4 QbT Qam QqO Qcm QaE Qbq QaR QQ QaH Qbz Qb6 Qbd Qai Qaz Qb5 QJ Qab QY QN Qgp QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Definition YgEh:list N:=[71;84;85;240;241;242;244;245;250;255].
Lemma YgEi n:List.In n YgEb ->n<>93 ->List.In n YgEh.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>(93=?x)||existsb(N.eqb x)YgEh)YgEb=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply N.eqb_eq in H;congruence.
- apply existsb_exists in H as(x&In&E);apply N.eqb_eq in E;now subst x.
Qed.
Definition YgEj(s t:state 64 HostMemory.HostMemory)j bs tx:=YbH s t j \/ (~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ ~YsF s b/\ ~Yss s b/\ List.In(w2n b)YgEh/\(w2n b=71 ->~selfbalance_ready s bs tx)).
Definition YgEk(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDy x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->YgEj(dec_clock x)y j bs tx ->YCn y base/\YFY x y credit.
Theorem YgEl input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->YgEk start head cut bs tx ->YgEd start head cut bs tx.
Proof.
intros D start main M Base Sys Path TimeSys U P Journal After Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=93))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YgEi _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_&_&Ix&_).
refine(YgEN start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YkH(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
assert(Low:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:E;cbn[snd]in TimeSys;exact(N.le_trans _ _ _ TimeSys(evaluate_clock _ _ _ _ E)). }
assert(A:Yid en ev rec).
{ change(Yid(Yj en)ev rec);rewrite Frame;exact(conj Live Aligned). }
unfold w2w in Fe;rewrite Code in Fe.
exact(YgEg input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower D M Base Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)Low U P Journal After Fr Gap A(proj1(proj1(proj2 IH)))Fe Call).
Qed.
End QpP.
Module Qpq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgR QlR Qnd Qgx Qep QzC QmK QoP QpP QcI Qas QT QaF Qcp FrameIterationWork Qa4 QbT Qam QaG Qcm Qbq QaR QQ QaH Qb6 Qbd Qai Qaz Qb5 QJ Qab QY QN Qgp QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Definition YgEm:list N:=[71;85;240;241;242;244;245;250;255].
Lemma sload_partition n:List.In n YgEh ->n<>84 ->List.In n YgEm.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>(84=?x)||existsb(N.eqb x)YgEm)YgEh=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply N.eqb_eq in H;congruence.
- apply existsb_exists in H as(x&In&E);apply N.eqb_eq in E;now subst x.
Qed.
Definition YgEn(s t:state 64 HostMemory.HostMemory)j bs tx:=YbH s t j \/ (~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ ~YsF s b/\ ~Yss s b/\ List.In(w2n b)YgEm/\(w2n b=71 ->~selfbalance_ready s bs tx)).
Definition YgEo(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDy x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->YgEn(dec_clock x)y j bs tx ->YCn y base/\YFY x y credit.
  Definition YgEp(start head:state 64 HostMemory.HostMemory)cut bs pl rows n bo arr tx log buf msg fence first:=forall x y en u,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->reached YR(dec_clock x)Yz en ->eval en Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YO0 start(Yj x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Theorem YgEq input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->YgEp start head cut bs pl rows n bo arr tx log buf msg fence first ->YgEo start head cut bs tx ->YgEk start head cut bs tx.
Proof.
intros D start main M Base Sys Path TimeSys U P Earlier Cache Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=84))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(sload_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_&_&Ix&Warm&_).
refine(YgEN start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(Ypc bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
assert(A:Yid en ev rec).
{ change(Yid(Yj en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
unfold w2w in Fe;rewrite Code in Fe.
refine(YgEE input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak lower D M Base Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)Fr Gap A L TimeSys U P _ Fe Call).
rewrite Frame;exact(Cache x y en u Prefix On Run Next Time LocalSite Fe Call TimeU).
Qed.
End Qpq.
Module QoA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QVx QbOI QZ Qaa QaP QoN Qat Qau Qct.
Open Scope N_scope.
  Lemma YrK {F}(s t:state 64 F)ws bs lo hi tab:YfyQ s ws bs lo hi ->memory s(ws+n2w 32)%w=panSem.Word tab ->w2n ws+40<=w2n tab -> (forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a) ->YfyQ t ws bs lo hi.
Proof.
intros(q&bound&kinds&live&child&Slot&Gap&Before&Graph)H Span Keep.
rewrite Slot in H;injection H as<-.
pose proof Graph as(Root&Fit& (Blocks&Tags&Values) &Sep&In&End).
assert(W:forall a,YfyI ws lo hi kinds live a ->memory t a=memory s a).
{ intros a C;pose proof(YfyK s ws bs lo hi bound kinds live child a Graph C);apply Keep;lia. }
exists q,bound,kinds,live,child.
split;[rewrite Keep;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt bs);lia);lia|].
split;[exact Gap|split;[exact Before|]].
split;[rewrite W;[exact Root|now left]|split;[exact Fit|split;[|exact(conj Sep(conj In End))]]].
split;[exact Blocks|split].
- apply(holds_local _(memory s) (memory t));[intros a C;apply W;right;left;exact C|exact Tags].
- apply(holds_local _(memory s) (memory t));[intros a C;apply W;right;right;exact C|exact Values].
Qed.
Lemma YgEr {F}(s t:state 64 F)ws bs lo hi hp item:YfyQ s ws bs lo hi ->Yb0 s hp ws item -> (forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a<>memory s a ->exists b len,YV item b len/\YC b len a) ->YfyQ t ws bs lo hi.
Proof.
intros Forest(_& (_&Slot) &_&Span&Ready)Writes.
unfold Yl in Slot.
pose proof Forest as(tab&bound&kinds&live&child&T&Gap&_).
rewrite Slot in T;injection T as<-.
apply(YrK s t ws bs lo hi _ Forest Slot Span).
intros a L U;apply NNPP;intro Bad.
destruct(Writes a L ltac:(lia)Bad)as(b&len&Seg&C).
pose proof(Yt3 s hp item Ready b len Seg).
unfold YC in C;lia.
Qed.
End QoA.
Module QbTD.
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
Import QaD QbO4 QT QU QaM Qax Q6U QJ Qab QalN Qbk QN Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Local Abbreviation hit:= (If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip:prog 64).
Local Abbreviation lookup:= (Call(Some(Some(Local,strlit "v"),None))(strlit "stor_lookup") [panLang.Load One(Op Add[Var Global(strlit "bs");Const(n2w 32)]);Var Local(strlit "addr");Var Local(strlit "key")]:prog 64).
Local Abbreviation miss:= (Seq record_call Ycu).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Local Abbreviation created_hit:=(If(Cmp NotEqual(Var Local(strlit "created"))(Const(n2w 0))) (panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0);Const(n2w 0)]))Skip:prog 64).
Definition YgEs:=match original with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Lemma YgEt {F} root(start s t:state 64 F)tail val:reached root start(Seq created_hit tail)s ->evaluate(Seq created_hit tail,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s(Cmp NotEqual(Var Local(strlit "created"))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.
Theorem Y19 {F} root(start s t:state 64 F)addr val:reached root start original s ->code s=Yi ->Ya s(strlit "addr")addr ->evaluate(original,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/exists en fin before last rv,reached root start(Yh guestFn_record_pre_state_read)en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\Ya before(strlit "addr")addr/\ reached root start Ycu before/\evaluate(Ycu,before)=(Some(panSem.Return val),last) /\Yj t=Yj last.
Proof.
intros At C Key Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yzh _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
rewrite C in L.
pose proof(ProofBatch0063.QalN.Ydgt(strlit "htab_has")eq_refl vs p ls rt L(set_locals ls(dec_clock s))mid(Some(panSem.Return v))C Get)as First.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(YgEt root start after last YgEs val Post Tail)as[Same|(Visit0&More)].
{ left;exact(eq_trans Same First). }
assert(C0:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(Ybc _ _ _ _ _ _ _ _ More)as(va&pa&la&ra&value&ma&final&Aa&La&Read&Rest& ->).
destruct(Yzh _ _ _ _ _ _ _ _ _ _ Visit0 More)as(vb&pb&lb&rb&vb1&mb&final1&Ab&Lb&_&Read1&Visit1&Rest1).
rewrite Aa in Ab;injection Ab as<-;rewrite La in Lb;injection Lb as<- <- <-;rewrite Read in Read1;injection Read1 as<- <-.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C0 D La)as ->.
lazymatch type of Rest with evaluate(_,?st)=_=>set(step:=st)in*end.
assert(K2:Ya step(strlit "addr")addr)by(unfold step,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Frame2:Yj step=Yj s)by exact(eq_trans(YdzW(set_locals la(dec_clock after))ma value C0 Read)First).
destruct(Yfxy root start step final miss val Visit1 Rest)as[Same|(SeqVisit&Miss)].
{ left;exact(eq_trans Same Frame2). }
assert(Ca:code step=Yi)by(change(code ma=Yi);rewrite(evaluate_code_invariant _ _ _ _ Read);exact C0).
destruct(YaE record_call _ _ _ _ eq_refl Miss)as(before&Mark&End).
assert(Visit:reached root start Ycu before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Ydi step before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call step(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,final,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K2|auto]]]]].
Qed.
End QbTD.
Module QbTE.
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
Import Q2P QzT Qb9e Qas Qb9c Qb9F QSD Qan Qvx Qaa QaE QN Qat QfQ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgEu {F}(head s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp:let builder:=BuilderKeyBuffer buf in Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L ->Yn s hp ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->forall b len,Yf3Z s bs pl rows n bo arr tx log builder msg fence first L b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\(forall a,YC b len a ->w2n pl<=w2n a).
Proof.
intros builder Gs Rs H Sponge PL BL After O BA b len I.
pose proof Rs as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(h&old&fresh&warm&P&Al&Limit&BT&TF&FM&MF&FH&_).
unfold Yn in P;rewrite H in P;injection P as<-.
assert(Pl88:88<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;lia).
assert(J:24<=YP)by(vm_compute;discriminate).
assert(Bo:w2n bo+72<=w2n hp).
{ pose proof(Yezw s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1(proj1 Gs))H(bo+n2w 64)%w ltac:(unfold YgA;cbn[List.In];tauto))as B.
rewrite Yo in B by(pose proof(w2n_lt arr);lia);lia. }
destruct I as[[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&Live&Sg)]]]]|[(-> & ->)|[(-> & ->)|(-> & ->)]]];try solve[unfold YC;repeat split;intros;lia].
destruct Live as(q&os&fs&ws&Data).
destruct(Yf3X s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(left;exists q,os,fs,ws,L;exact Data)Sg)as(Lb&Sz&Hi).
split;[exact Lb|split;[exact Sz|split;[exact Hi|]]].
intros a C.
assert(Fp:Yea6 s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ do 4 right;exists r,b,len;split;[left;exists q,os,fs,ws,L;exact Data|auto]. }
pose proof(Yf2Y s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B;lia.
Qed.
End QbTE.
Module QbTF.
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
Import alignment.
Import Qjo QbNw Qb9e QDN Qv8 QeG Qat Qau Qay Qae Qad Qct.
Open Scope N_scope.
  Definition YgEv {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb b len:=Yf3Z s bs pl rows n bo arr tx log builder msg fence first L b len \/ (b=YD bs/\len=64) \/ (b=kb/\len=32).
Lemma YgEw {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb ws item:YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence L item ->Yav(YgEv s bs pl rows n bo arr tx log builder msg fence first L kb)item.
Proof.
intros C G b len c k[I|[(-> & ->)|(-> & ->)]]Seg.
- exact(Yfww s bs pl rows n bo arr tx log builder msg fence first L ws item kb C G b len c k I Seg).
- destruct(proj1(proj2 C)c k(or_intror Seg));[right|left];assumption.
- destruct(proj1(proj2(proj2 C))c k(or_intror Seg));[right|left];assumption.
Qed.
Theorem YgEx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb ws item hp:let X:=YgEv s bs pl rows n bo arr tx log builder msg fence first L kb in YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yu9 s bs pl rows n bo arr tx log builder msg fence first L ->Yn s hp ->(forall stop,Yn t stop ->aligned 3 stop) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (exists stop next,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\ Yb0 t stop ws next/\Yav X next/\ forall b len a,Yf3Z s bs pl rows n bo arr tx log builder msg fence first L b len ->YC b len a ->memory t a=memory s a) ->exists next,YbS t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhi bs pl bo tx log msg fence L next.
Proof.
intros X((h&_&_&_&Low&_) &Key&Kb&hq&old&fresh&warm&Lay&Sep)Ext H Al Bs Ts D B(stop&next&P&Span&Ready&Away&Keep).
pose proof(Ydf s hp hq H(proj1 Lay))as E;subst hq.
assert(Own:forall r,List.In r(L++(old++fresh)++warm) ->forall b len,YV r b len ->Yf3Z s bs pl rows n bo arr tx log builder msg fence first L b len).
{ intros r I b len Sg;left;do 4 right;exists r;split;[exists hp,old,fresh,warm;exact(conj Lay(conj Ext I))|exact Sg]. }
exists next;split.
- split;[exists stop;exact(conj P(conj(Al stop P)(conj(proj2 Span)(conj Low Ready))))|].
split.
+intros b len[Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Sg);[right|left];assumption.
+split.
*intros b len[Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))Sg);[right|left];assumption.
*exists stop,old,fresh,warm;split.
-- apply(YrW s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay P(Al stop P)Span Bs Ts D B).
intros a[C|[C|[C|(r&b&len&I&Sg&C)]]].
++apply(Keep bs 80 a);[left;left;auto|exact C].
++apply(Keep tx 72 a);[left;right;left;auto|exact C].
++apply(Keep msg 176 a);[left;right;right;left;auto|exact C].
++exact(Keep b len a(Own r(in_or_app _ _ _(or_intror I))b len Sg)C).
-- intros r I c k b len[Ws|Sg]Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
destruct(Away b len c k(or_introl(Own r(in_or_app _ _ _(or_intror I))b len Rw))Sg);[right|left];assumption.
- intros b len c k Part Sg;apply(Away b len c k);[|exact Sg].
destruct Part as[A|[A|[A|[A|[A|[A|[A|(r&I&Rw)]]]]]]];try solve[left;unfold Yf3Z;tauto].
left;exact(Own r(in_or_app _ _ _(or_introl I))b len Rw).
Qed.
End QbTF.
Module QbTG.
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
Import QT Qsz QJ Qab QanY QN SiteTracker Qar3 QaVL QbIB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation empty_hit:=(If(Cmp NotEqual(Var Local(strlit "eq"))(Const(n2w 0))) (panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0);Const(n2w 0)]))Skip:prog 64).
Lemma YgEy {F} root(start s t:state 64 F)tail val:reached root start(Seq empty_hit tail)s ->evaluate(Seq empty_hit tail,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s(Cmp NotEqual(Var Local(strlit "eq"))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.
Definition YWo:=match Yy0 with|DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ q)))=>q|_=>Skip end.
Local Abbreviation trie_call:=(DecCall(strlit "node")One(strlit "ws_storage_trie")[Var Local(strlit "root")]YWo).
Theorem YgEz {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yy0,s)=(Some(panSem.Return ret),t) ->exists x z v,reached Yy0 s Yciv x/\Yj x=Yj s/\ evaluate(Yciv,x)=(Some(panSem.Return v),z) /\ (Yj t=Yj z \/exists e y u last out,reached Yy0 s YwM e/\Yj e=Yj z/\ evaluate(YwM,e)=(Some(panSem.Return out),y) /\ reached Yy0 s YWo u/\Yj u=Yj y/\ evaluate(YWo,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last).
Proof.
intros C Run.
destruct(Ydr2 _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail& ->).
assert(Decl:exists ps sh,FLOOKUP Yi(strlit "ws_storage_root_of")=Some(ps,(Yciv,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct Decl as(ps&sh&D).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exists(set_locals ls(dec_clock s)),z,v;split;[eapply reached_child;[apply reached_root|eapply bound_run;exact En]|].
split;[reflexivity|split;[exact Get|]].
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in*end.
assert(Cm:code m=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(Ydr2 _ _ _ _ _ m last ret Tail)as(b2&ls2&rt2&ev&mid&fin&En2&Eq&Edge2&Tail2& ->).
assert(Dec:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct Dec as(ps2&sh2&D2).
pose proof En2 as(vs2&_&L2&_);unfold lookup_code in L2;rewrite Cm,D2 in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _|discriminate L2].
pose proof(YZw(set_locals ls2(dec_clock m))mid _ Cm Eq)as Frame.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Path:reached Yy0 s(Seq empty_hit trie_call)u).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(Ytz _ _ _ _ Edge)]|exact(Ytz _ _ _ _ Edge2)]. }
destruct(YgEy _ _ u fin trie_call ret Path Tail2)as[Same|(At&More)].
- left;exact(eq_trans Same Frame).
- right.
destruct(Ydr2 _ _ _ _ _ u fin ret More)as(b3&ls3&rt3&out&y&done_&En3&Read&Edge3&End& ->).
assert(Cu:code u=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Eq);exact Cm).
pose proof En3 as(vs3&_&L3&_);unfold lookup_code in L3;rewrite Cu,cache_decl in L3;destruct(_&&_)%bool in L3;[injection L3 as<- _ _|discriminate L3].
lazymatch type of End with evaluate(_,?st)=_=>exists(set_locals ls3(dec_clock u)),y,st,done_,out end.
split;[eapply reached_child;[exact At|eapply bound_run;exact En3]|].
split;[exact Frame|split;[exact Read|split;[exact(reached_child _ _ _ _ _ _ At(Ytz _ _ _ _ Edge3))|]]].
exact(conj eq_refl(conj End eq_refl)).
Qed.
End QbTG.
Module QbTH.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QDl QaB Qeb QasD QaA QfL QaY Qcr Qan Qad Qae QJ Qax QaZ QQ QN QT Qag QasB QaM Qlo Qak Qbe Qdm QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YgF0:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)](Seq YLz Skip).
Definition YgF1:=DecCall(strlit "mark")One(strlit "heap_mark")[]YgF0.
Local Definition YgF2:=Eval vm_compute in grow_preparation 12[strlit "keccak256"].
Local Definition YgF3 f:=existsb(fun k=>bool_decide(f=k))YgF2.
Local Example hash_keeps_heap_checked:forallb(Qag.entry_ok(strlit "heap_ptr")YgF3)(functions guestAst)=true/\ keeps_key(strlit "heap_ptr")YgF3 YLz=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example account_hash_decl:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma YgF4 {F}(s t:state 64 F):code s=Yi ->evaluate(YLz,s)=(None,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros C E.
exact(Yap _ _(proj1 hash_keeps_heap_checked) (YLz,s)C(proj2 hash_keeps_heap_checked)_ _ E).
Qed.
Theorem YgF5 {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s Yc1 Yc0 YG ->evaluate(YgF1,s)=(None,t) ->Yn t(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yy/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Heap Limit Scratch Run.
destruct(Yhp _ _ _ _ _ s t Run)as(args&body&ls&shape&val&mid&last&Args&Look&Mark&Tail& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)YOv Look)as ->.
assert(MarkValue:eval(set_locals ls(dec_clock s))(Var Global(strlit "heap_ptr"))=Some(ValWord hp))by exact Heap.
destruct(Yml _ _ _ _ _ MarkValue Mark)as(-> & ->).
lazymatch type of Tail with evaluate(_,?u)=_=>set(alloc_entry:=u)in*end.
unfold YgF0 in Tail.
destruct(Yhp _ _ _ _ _ _ _ Tail)as(vs&alloc&locals_alloc&rt&dst&allocated&after_hash&Actual&Lookup&Alloc&HashThenSkip& ->).
destruct(Ya2 _ _ _ _ HashThenSkip)as(hashed&Hash&SkipRun).
rewrite evaluate_eqn in SkipRun;injection SkipRun as<-.
change(Some[ValWord(n2w 32)]=Some vs)in Actual;injection Actual as<-.
unfold lookup_code in Lookup;change(code alloc_entry)with(code s)in Lookup.
rewrite(proj1 M),Yez in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Alloc with evaluate(_,?u)=_=>set(allocator:=u)in*end.
destruct(YdX allocator allocated(n2w 32)dst(proj1 M)eq_refl Alloc)as(base&Base&Room&Top& -> &Mem&G).
change(Yn s base)in Base;unfold Yn in Heap,Base;rewrite Heap in Base;injection Base as<-.
lazymatch type of Hash with evaluate(_,?u)=_=>set(hash_entry:=u)in*end.
assert(Ch:code hash_entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
assert(Out:Ya hash_entry(strlit "h")hp)by apply YaT.
assert(Sh:Yb6 hash_entry Yc1 Yc0 YG).
{ unfold Yb6 in*;change(globals hash_entry)with(globals allocated).
rewrite G,!FLOOKUP_UPDATE;exact Scratch. }
destruct(YbM _ _ _ _ _ Hash Logic.I)as(values&digest&formals&result_shape&ret&fin&HArgs&HLook&Call&_& ->).
pose proof HLook as EntryLook.
pose proof(Yak _ _ _ _ _ _ _ _ _ Ch account_hash_decl HLook)as ->.
assert(Entry:QJ.entry_call hash_entry(strlit "keccak256")(Ye4w(strlit "addr")20)hash_body formals result_shape).
{ exists values;split;[exact HArgs|split;[exact EntryLook|exact(Ykz _ _ _ _ Hash)]]. }
pose proof(YgF4 hash_entry _ Ch Hash)as KeepsHeap.
split.
- change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 32)))).
change(FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals allocated)(strlit "heap_ptr"))in KeepsHeap.
rewrite KeepsHeap,G,FLOOKUP_UPDATE;reflexivity.
- split;[exact(conj(Room Limit)Top)|].
intros a Above Below.
change(memory fin a=memory s a).
assert(Len:20<2^64)by(change(20<18446744073709551616);lia).
assert(Fits:w2n hp+32<=w2n Yy).
{ specialize(Room Limit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room;lia. }
pose proof(Ye50 hash_entry fin(strlit "addr")20 hp a formals result_shape ret Ch Len Out Below Fits Above Sh Entry Call)as Kept.
change(memory fin a=memory allocated a)in Kept.
exact(eq_trans Kept(f_equal(fun m=>m a)Mem)).
Qed.
Local Definition YgF6:=Eval vm_compute in grow_preparation 12[strlit "heap_mark";strlit "alloc";strlit "keccak256"].
Local Definition YgF7 f:=existsb(fun k=>bool_decide(f=k))YgF6.
Local Example prefix_key_checks k:k=strlit "ws" \/k=strlit "mpt_nib_scratch" ->forallb(Qag.entry_ok k YgF7)(functions guestAst)=true/\ keeps_key k YgF7 YgF1=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Theorem YgF8 {F}(s t:state 64 F)k:k=strlit "ws" \/k=strlit "mpt_nib_scratch" ->code s=Yi ->evaluate(YgF1,s)=(None,t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros K C Run;destruct(prefix_key_checks k K)as(Closed&Rule).
exact(Yap k _ Closed(YgF1,s)C Rule _ _ Run).
Qed.
End QbTH.
Module QbTI.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaVN Qzz QqW Qtw Qxs QqZ QU QaP.
Open Scope N_scope.
Local Lemma YgF9 {F}(s:state 64 F)node off w:Ya s(strlit "node")node ->eval s(Ycj9 off)=Some(ValWord w) ->memory s(node+n2w off)%w=panSem.Word w.
Proof.
intros N Read.
destruct(Yb5l _ _ _ Read)as(addr&Value&_&Word).
unfold Ycj8 in Value;cbn[eval extra.OPT_MMAP]in Value;rewrite N in Value.
change(Some(ValWord(node+(n2w off+n2w 0))%w)=Some(ValWord addr))in Value.
rewrite(proj1 WORD_ADD_0)in Value;injection Value as<-;exact Word.
Qed.
Lemma YgFA {F}(s:state 64 F)kinds live node tag:holds(Ylb kinds live)(memory s) ->live node ->Ya s(strlit "node")node ->eval s(Ycj9 0)=Some(ValWord tag) ->tag=YmN(kinds node).
Proof.
intros Graph Live N Read.
pose proof(YgF9 s node 0 tag N Read)as Value.
rewrite(proj1 WORD_ADD_0)in Value.
destruct(Graph node Live)as(Tag&_);rewrite Value in Tag;exact Tag.
Qed.
Lemma YgFB {F}(s:state 64 F)kinds live node child:holds(Ylb kinds live)(memory s) ->live node ->kinds node=extension_block ->Ya s(strlit "node")node ->eval s(Ycj9 48)=Some(ValWord child) ->YfI live child.
Proof.
intros Graph Live Kind N Read.
pose proof(YgF9 s node 48 child N Read)as Value.
destruct(Graph node Live)as(_&Edges);rewrite Kind in Edges.
cbn[YDK]in Edges;rewrite Value in Edges;exact Edges.
Qed.
Definition YgFC:exp 64:=Op asm.Add[Var Local(strlit "nibs");Var Local(strlit "pos")].
Definition YgFD:exp 64:=LoadByte YgFC.
Definition YgFE:exp 64:=Op asm.Add[Var Local(strlit "node");Const(n2w 32);Panop Mul[YgFD;Const(n2w 8)]].
Definition YgFF:exp 64:=panLang.Load One YgFE.
Lemma YgFG {F}(s:state 64 F)node digit:Ya s(strlit "node")node ->eval s YgFD=Some(ValWord digit) ->eval s YgFE=Some(ValWord(Qxs.slot_address node(w2n digit))).
Proof.
intros N Byte.
unfold YgFE;remember YgFD as YSA in*;cbn[eval extra.OPT_MMAP];rewrite N,Byte.
change(Some(ValWord(node+(n2w 32+(digit*n2w 8+n2w 0)))%w)=Some(ValWord(Qxs.slot_address node(w2n digit)))).
unfold Qxs.slot_address.
rewrite(proj1 WORD_ADD_0),<-(n2w_w2n digit)at 1.
rewrite word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma YgFH {F}(s:state 64 F)kinds live node digit child:holds(Ylb kinds live)(memory s) ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->eval s YgFD=Some(ValWord digit) ->w2n digit<16 ->eval s YgFF=Some(ValWord child) ->YfI live child.
Proof.
intros Graph Live Kind N Byte Bound Read.
destruct(Yb5l _ _ _ Read)as(addr&A&_&Cell).
rewrite(YgFG s node digit N Byte)in A;injection A as<-.
destruct(Graph node Live)as(_&Edges);rewrite Kind in Edges.
specialize(Edges(w2n digit)Bound);unfold YkX in Edges;rewrite Cell in Edges;exact Edges.
Qed.
Import QVn QAn.
Lemma YgFI {F}(s:state 64 F)nibs pos len:Ya s(strlit "nibs")nibs ->Ya s(strlit "pos")pos ->YyN s nibs len ->w2n pos<len ->exists digit,eval s YgFD=Some(ValWord digit) /\w2n digit<16.
Proof.
intros N P Prefix In.
destruct(Yboh s(nibs+pos)%w ltac:(rewrite<-(n2w_w2n pos);exact(Prefix(w2n pos)In)))as(i&Bound&Read).
assert(A:eval s YgFC=Some(ValWord(nibs+pos)%w)).
{ unfold YgFC;cbn[eval extra.OPT_MMAP];rewrite N,P.
change(Some(ValWord(nibs+(pos+n2w 0))%w)=Some(ValWord(nibs+pos)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
exists(n2w i);split.
- unfold YgFD;cbn[eval];rewrite A;exact Read.
- rewrite w2n_n2w,N.mod_small;[exact Bound|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QbTI.
Module QbTJ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVN QbTI Qzz QqW QaP QAn Qbe QU QT QN QaZ QaB QrZ Q1e QaB9 Qdb QbB Qab Qsz Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgFJ:prog 64:=match YcjD with Dec _ _ _(Seq lp _)=>lp|_=>panLang.Skip end.
Definition YgFK:prog 64:=match YgFJ with While _ p=>p|_=>panLang.Skip end.
Definition YgFL:exp 64:=Cmp NotEqual(Var Local(strlit "node")) (Const(n2w 0)).
Example trie_walk_loop_checked:YgFJ=While YgFL YgFK.
Proof. reflexivity. Qed.
Definition YgFM {F}(s:state 64 F)live nibs len:Prop:=exists node pos,Ya s(strlit "node")node/\YfI live node/\ Ya s(strlit "pos")pos/\w2n pos<=w2n len/\ Ya s(strlit "nibs")nibs/\Ya s(strlit "nlen")len.
Local Lemma YgFN {F}(s t:state 64 F)g pat:ends_path pat=true ->evaluate(If g pat panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)) /\t=s.
Proof.
intros End Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:Eval;try discriminate Run.
destruct(negb _)eqn:Take.
- exfalso;exact(Y5w pat End s t Run).
- apply Bool.negb_false_iff in Take;apply bool_decide_spec in Take;subst w.
rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Local Lemma YgFO {F}(s:state 64 F)nm v lit op:Ya s nm v ->eval s(Cmp op(Var Local nm)(Const lit))=Some(ValWord(if word_cmp op v lit then n2w 1 else n2w 0)).
Proof. intro Word;cbn[eval];rewrite Word;reflexivity. Qed.
Local Lemma YgFP {F}(s t:state 64 F)e:evaluate(Assign Local(strlit "node")e,s)=(None,t) ->exists v,eval s e=Some v/\t=set_var(strlit "node")v s.
Proof. intro E;destruct(YcZ _ _ _ _ E)as(v&A& ->);exists v;auto. Qed.
Local Lemma YgFQ {F} g yes no(s:state 64 F):eval s g=Some(ValWord(n2w 1)) ->evaluate(If g yes no,s)=evaluate(yes,s).
Proof. intro G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;try rewrite fix_clock_evaluate;reflexivity. Qed.
Local Example walk_memeq_declaration:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)], (Yh guestFn_memeq,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma YgFR {F}(s t:state 64 F)arguments tail:code s=Yi ->evaluate(DecCall(strlit "eq2")One(strlit "memeq")arguments tail,s)=(None,t) ->exists entry value last,code entry=Yi/\Yj entry=Yj s/\ locals entry=locals s|+ (strlit "eq2",value) /\ evaluate(tail,entry)=(None,last) /\t=YcU s last(strlit "eq2").
Proof.
intros Code Run.
destruct(Yhp _ _ _ _ _ _ _ Run)as(args&body&ls&shape&value&compared&last&_&Lookup&Compare&Tail& ->).
unfold lookup_code in Lookup;rewrite Code,walk_memeq_declaration in Lookup.
destruct(_&&_)%bool;[injection Lookup as<- <- <-|discriminate Lookup].
set(entry:=set_var(strlit "eq2")value(set_locals(locals s)compared))in*.
lazymatch type of Compare with evaluate(_,?input)=_=>pose proof(YZw input compared _ Code Compare)as Frame end.
exists entry,value,last;repeat split;try reflexivity.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Code).
- exact Frame.
- exact Tail.
Qed.
Definition YgFS:prog 64:=match YgFK with Dec _ _ _(Seq _(Seq _(If _ _ p)))=>p|_=>panLang.Skip end.
Theorem YgFT {F}(s t:state 64 F)kinds live node nibs pos len:holds(Ylb kinds live)(memory s) ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->Ya s(strlit "pos")pos ->w2n pos<=w2n len ->Ya s(strlit "nibs")nibs ->Ya s(strlit "nlen")len ->YyN s nibs(w2n len) ->evaluate(YgFS,s)=(None,t) ->YgFM t live nibs len.
Proof.
intros Graph Live Kind N P Range Nibs Len Key Run.
destruct(Ya2 _ _ _ _ Run)as(u&AtEnd&Body).
lazymatch type of AtEnd with evaluate(If ?g ?pat _,_)=_=>destruct(YgFN s u g pat eq_refl AtEnd)as(Guard& ->)end.
assert(Within:w2n pos<w2n len).
{ cbn[eval]in Guard;rewrite P,Len in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(pos=len))eqn:Equal;[discriminate Guard|].
destruct(N.eq_dec(w2n pos)(w2n len))as[Eq|Ne];[|lia].
assert(W:pos=len)by(rewrite<-(n2w_w2n pos),<-(n2w_w2n len),Eq;reflexivity).
pose proof(proj2(bool_decide_spec _)W)as Yes;congruence. }
destruct(Ya2 _ _ _ _ Body)as(u&AssignChild&Increment).
change(evaluate(Assign Local(strlit "node")YgFF,s)=(None,u))in AssignChild.
destruct(YgFP _ _ _ AssignChild)as(v&Read& ->).
destruct(Yg4 _ _ _ Read)as(child& ->).
destruct(YgFI s nibs pos(w2n len)Nibs P Key Within)as(digit&D&B).
pose proof(YgFH s kinds live node digit child Graph Live Kind N D B Read)as Child.
destruct(YcZ _ _ _ _ Increment)as(v&R& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in R;rewrite FLOOKUP_UPDATE,P in R.
change(Some(ValWord(pos+(n2w 1+n2w 0))%w)=Some v)in R.
rewrite(proj1 WORD_ADD_0)in R;injection R as<-.
exists child,(pos+n2w 1)%w;repeat split;try assumption;try(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity).
rewrite Yo;pose proof(w2n_lt len);lia.
Qed.
Definition YgFU:prog 64:=match YgFK with Dec _ _ _(Seq _(Seq _(If _ p _)))=>p|_=>panLang.Skip end.
Local Lemma YgFV {F}(s t:state 64 F)live nibs len key:key<>strlit "node" ->key<>strlit "pos" ->key<>strlit "nibs" ->key<>strlit "nlen" ->YgFM t live nibs len ->YgFM(YcU s t key)live nibs len.
Proof.
intros Dn Dp Db Dl(node&pos&Hn&L&Hp&R&Hb&Hl).
exists node,pos;repeat split;try assumption;apply Ycy;assumption.
Qed.
Theorem YgFW {F}(s t:state 64 F)kinds live node nibs pos len:code s=Yi ->holds(Ylb kinds live)(memory s) ->live node ->kinds node=extension_block ->Ya s(strlit "node")node ->Ya s(strlit "pos")pos ->w2n pos<=w2n len ->Ya s(strlit "nibs")nibs ->Ya s(strlit "nlen")len ->evaluate(YgFU,s)=(None,t) ->YgFM t live nibs len.
Proof.
intros Code Graph Live Kind N P Range Nibs Len Run.
destruct(YdW _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
destruct(Yg4 _ _ _ Read)as(sl& ->).
set(entry:=set_var(strlit "sl")(ValWord sl)s)in*.
destruct(Ya2 _ _ _ _ Tail)as(at_call&Guard&Compare).
lazymatch type of Guard with evaluate(If ?g ?pat _,_)=_=>destruct(YgFN entry at_call g pat eq_refl Guard)as(Test& ->)end.
assert(S:Ya entry(strlit "sl")sl)by apply YaT.
assert(P0:Ya entry(strlit "pos")pos)by(apply Yat;[discriminate|exact P]).
assert(L0:Ya entry(strlit "nlen")len)by(apply Yat;[discriminate|exact Len]).
assert(Within:w2n sl<=w2n len-w2n pos).
{ cbn[eval extra.OPT_MMAP]in Test;rewrite S,P0,L0 in Test.
assert(Diff:w2n(len-pos)%w=w2n len-w2n pos)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Range]).
change(Some(ValWord(if((len-pos)<+sl)%w then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0)))in Test.
rewrite word_lo_w2n in Test;destruct(w2n(len-pos)%w<?w2n sl)eqn:Bound in Test;[discriminate Test|].
apply N.ltb_ge in Bound;rewrite Diff in Bound;exact Bound. }
destruct(YgFR entry u _ _ Code Compare)as(checked&cmp&final&_&Frame&Loc&Rest& ->).
destruct(Ya2 _ _ _ _ Rest)as(next&Check&Updates).
lazymatch type of Check with evaluate(If ?g ?pat _,_)=_=>destruct(YgFN checked next g pat eq_refl Check)as(_& ->)end.
assert(Old:forall k w,k<>strlit "eq2" ->Ya entry k w ->Ya checked k w).
{ intros k w Diff W;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Sc:Ya checked(strlit "sl")sl)by(apply Old;[discriminate|exact S]).
assert(Pc:Ya checked(strlit "pos")pos)by(apply Old;[discriminate|exact P0]).
assert(Nc:Ya checked(strlit "node")node)by(apply Old;[discriminate|apply Yat;[discriminate|exact N]]).
assert(Bc:Ya checked(strlit "nibs")nibs)by(apply Old;[discriminate|apply Yat;[discriminate|exact Nibs]]).
assert(Lc:Ya checked(strlit "nlen")len)by(apply Old;[discriminate|exact L0]).
destruct(Ya2 _ _ _ _ Updates)as(moved&Advance&MoveNode).
destruct(YcZ _ _ _ _ Advance)as(v&New& ->).
cbn[eval extra.OPT_MMAP]in New;rewrite Pc,Sc in New.
change(Some(ValWord(pos+(sl+n2w 0))%w)=Some v)in New.
rewrite(proj1 WORD_ADD_0)in New;injection New as<-.
destruct(YgFP _ _ _ MoveNode)as(v&Next& ->).
destruct(Yg4 _ _ _ Next)as(child& ->).
set(middle:=set_var(strlit "pos")(ValWord(pos+sl)%w)checked)in*.
assert(NodeMiddle:Ya middle(strlit "node")node)by(apply Yat;[discriminate|exact Nc]).
assert(GraphMiddle:holds(Ylb kinds live)(memory middle)).
{ change(holds(Ylb kinds live)(memory(Yj checked))).
rewrite Frame;exact Graph. }
pose proof(YgFB middle kinds live node child GraphMiddle Live Kind NodeMiddle Next)as Child.
set(inner_done:=set_var(strlit "node")(ValWord child)middle).
refine(YgFV s(YcU entry inner_done(strlit "eq2"))live nibs len(strlit "sl")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_).
refine(YgFV entry inner_done live nibs len(strlit "eq2")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_).
unfold inner_done.
exists child,(pos+sl)%w.
split;[apply YaT|split;[exact Child|]].
split;[apply Yat;[discriminate|apply YaT]|].
split.
- unfold word_add;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt len);lia.
- split.
+apply Yat;[discriminate|apply Yat;[discriminate|exact Bc]].
+apply Yat;[discriminate|apply Yat;[discriminate|exact Lc]].
Qed.
Lemma YgFX {F}(s:state 64 F)node:Ya s(strlit "node")node ->eval s YgFL=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro N;unfold YgFL;rewrite(YgFO _ _ _ _ _ N).
cbn[word_cmp];destruct(bool_decide _);reflexivity.
Qed.
Theorem YgFY {F}(s t:state 64 F)kinds live nibs len w:code s=Yi ->holds(Ylb kinds live)(memory s) ->YyN s nibs(w2n len) ->YgFM s live nibs len ->eval s YgFL=Some(ValWord w) ->w<>n2w 0 ->evaluate(YgFK,s)=(None,t) ->YgFM t live nibs len.
Proof.
intros Code Graph Key(node&pos&N&Live&P&Range&Nibs&Len)Guard Active Run.
assert(Nonzero:node<>n2w 0).
{ intro Z;subst node;rewrite(YgFX _ _ N)in Guard.
injection Guard as<-;contradiction. }
destruct Live as[Bad|Live];[contradiction|].
destruct(YdW _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
destruct(Yg4 _ _ _ Read)as(tag& ->).
pose proof(YgFA s kinds live node tag Graph Live N Read)as Tag.
set(checked:=set_var(strlit "k")(ValWord tag)s)in*.
destruct(Ya2 _ _ _ _ Tail)as(YgFZ&GuardHash&Choose).
assert(CodeK:code checked=Yi)by exact Code.
pose proof(YID _ _ checked YgFZ CodeK GuardHash)as ->.
assert(K:Ya checked(strlit "k")tag)by apply YaT.
assert(NotHash:tag<>n2w 0).
{ intro Zero;rewrite Zero in K.
lazymatch type of GuardHash with evaluate(If ?g ?ok ?bad,checked)=_=>assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(rewrite(YgFO _ _ _ _ _ K);reflexivity);rewrite(YgFQ g ok bad checked Yes)in GuardHash end.
exact(Y8o _ _ _ _ CodeK GuardHash I). }
destruct(Ya2 _ _ _ _ Choose)as(at_child&GuardLeaf&Move).
lazymatch type of GuardLeaf with evaluate(If ?g ?pat _,_)=_=>destruct(YgFN checked at_child g pat eq_refl GuardLeaf)as(Miss& ->)end.
assert(NotLeaf:tag<>n2w 1).
{ intro OneTag;rewrite OneTag in K.
change(eval checked(Cmp Equal(Var Local(strlit "k"))(Const(n2w 1)))=Some(ValWord(n2w 0)))in Miss.
rewrite(YgFO _ _ _ _ _ K)in Miss;discriminate Miss. }
assert(Nc:Ya checked(strlit "node")node)by(apply Yat;[discriminate|exact N]).
assert(Pc:Ya checked(strlit "pos")pos)by(apply Yat;[discriminate|exact P]).
assert(Bc:Ya checked(strlit "nibs")nibs)by(apply Yat;[discriminate|exact Nibs]).
assert(Lc:Ya checked(strlit "nlen")len)by(apply Yat;[discriminate|exact Len]).
refine(YgFV s u live nibs len(strlit "k")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_).
destruct(kinds node)eqn:Kind.
- exfalso;apply NotHash;exact Tag.
- exfalso;apply NotLeaf;exact Tag.
- change(tag=n2w 2)in Tag;subst tag.
lazymatch type of Move with evaluate(If ?g ?yes ?no,checked)=_=>assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(rewrite(YgFO _ _ _ _ _ K);reflexivity);rewrite(YgFQ g yes no checked Yes)in Move end.
exact(YgFW checked u kinds live node nibs pos len CodeK Graph Live Kind Nc Pc Range Bc Lc Move).
- change(tag=n2w 3)in Tag;subst tag.
lazymatch type of Move with evaluate(If ?g ?yes ?no,checked)=_=>assert(No:eval checked g=Some(ValWord(n2w 0)))by(rewrite(YgFO _ _ _ _ _ K);reflexivity);rewrite(YW5 g yes no checked No)in Move end.
exact(YgFT checked u kinds live node nibs pos len Graph Live Kind Nc Pc Range Bc Lc Key Move).
Qed.
End QbTJ.
Module QbTK.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVN Qzz QaP QbA Qav QJ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgFa(p:prog 64):bool:=match p with Store _ _|Store32 _ _|StoreByte _ _=>true|_=>false end.
Definition YgFb f:=existsb(fun k=>bool_decide(f=k))(map strlit["memeq";"mpt_fail";"trap_with"]).
Local Example walk_has_no_writes:forallb(YaF YgFa YgFb)(functions guestAst)=true/\ excludes_site YgFa YgFb YcjD=true/\ Yqn YcjD=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgFc {F}(s t:state 64 F)p:code s=Yi ->reached YcjD s p t ->forall a,memory t a=memory s a.
Proof.
intros C E a;destruct walk_has_no_writes as(Closed&Stores&Checked).
apply(YaxO YcjD s a p t C Checked);[|exact E].
split.
- intros e value u dst v At.
pose proof(YaU YgFa YgFb Closed _ _ _ _ C Stores At)as No.
discriminate No.
- intros e value u dst At.
pose proof(YaU YgFa YgFb Closed _ _ _ _ C Stores At)as No.
destruct e;discriminate No.
Qed.
End QbTK.
Module QbTL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVN QbTJ QbTI Qzz QqW QaP QT QN QU Qa1 Qax Qab Qbe QaVM Qsz QaB9 QaVO QrZ QvG Qdb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YgFd {F}(s t:state 64 F)e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->eval s e=Some ret.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|];[|discriminate];destruct(_<=?_);intros;congruence.
Qed.
Local Lemma YgFe {F}(s t:state 64 F)p q ret:evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(p,s)=(Some(panSem.Return ret),t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[[out|]u]eqn:E.
- intros[= <- <-];left;reflexivity.
- intro R;right;exists u;auto.
Qed.
Local Lemma YgFf {F}(s t:state 64 F)present ptr len:present<>n2w 0 ->evaluate(panLang.Return YcjC,s)=(Some(panSem.Return(Y0X present ptr len)),t) ->False.
Proof.
intros Hit Run;pose proof(YgFd _ _ _ _ Run)as Eq.
apply Hit;injection Eq;intros;congruence.
Qed.
Definition YgFg:prog 64:=match YgFK with Dec _ _ _(Seq _(Seq(If _ p _)_))=>p|_=>panLang.Skip end.
Theorem YgFh {F}(s t:state 64 F)kinds live node lo hi present ptr len:code s=Yi ->holds(YLx lo hi kinds live)(memory s) ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->evaluate(YgFg,s)=(Some(panSem.Return(Y0X present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros C Values Live Kind N Run Hit.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(rl&last&_&Tail& ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YgFe _ _ _ _ _ Tail)as[Compare|(empty_site&_&Miss)].
2:{ exfalso;exact(YgFf _ _ _ _ _ Hit Miss). }
apply YcIa in Compare.
destruct(Ybc _ _ _ _ _ _ _ _ Compare)as(args&body&ls&shape&eq&checked&final&_&L&M&End& ->).
apply YcIa in End.
assert(Decl:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)], (Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite C,Decl in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
lazymatch type of M with evaluate(_,?input)=_=>pose proof(YZw input checked _ C M)as Frame end.
lazymatch type of End with evaluate(_,?st)=_=>set(result_at:=st)in*end.
assert(Nd:Ya result_at(strlit "node")node)by(unfold result_at,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
assert(Kept:holds(YLx lo hi kinds live)(memory result_at)).
{ change(holds(YLx lo hi kinds live)(memory(Yj checked))).
rewrite Frame;exact Values. }
exact(YcjH result_at lo hi kinds live node present ptr len Kept Live Kind Nd(YgFd _ _ _ _ End)).
Qed.
Theorem YgFi {F}(s t:state 64 F)kinds live node lo hi present ptr len:holds(YLx lo hi kinds live)(memory s) ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->evaluate(YgFS,s)=(Some(panSem.Return(Y0X present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros Values Live Kind N Run Hit.
apply Y6z in Run;[|reflexivity];destruct Run as[Value|Update].
2:{ exfalso.
lazymatch type of Update with evaluate(?p,_)=_=>destruct(YcjJ p s t _ eq_refl Update)as(e&at_return&Impossible&_&_)end.
exact Impossible. }
destruct(returned_decl _ _ _ _ _ _ _ Value)as(v&final&Read&Tail& ->).
destruct(Yg4 _ _ _ Read)as(vl& ->).
set(entry:=set_var(strlit "vl")(ValWord vl)s)in*.
assert(V:Ya entry(strlit "vl")vl)by apply YaT.
assert(NotZero:vl<>n2w 0).
{ intro Z;subst vl.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite V in Tail.
change(evaluate(panLang.Return YcjC,entry)= (Some(panSem.Return(Y0X present ptr len)),final))in Tail.
exact(YgFf _ _ _ _ _ Hit Tail). }
apply Y6z in Tail;[|reflexivity];destruct Tail as[Empty|Return].
{ exfalso;exact(YgFf _ _ _ _ _ Hit Empty). }
assert(Nd:Ya entry(strlit "node")node)by(apply Yat;[discriminate|exact N]).
assert(Length:eval entry(Ycj9 168)=eval entry(Var Local(strlit "vl"))).
{ change(eval entry(Ycj9 168)=Some(ValWord vl)).
rewrite<-Read;unfold Ycj9,Ycj8;cbn[eval Galette.HOL.src.list.src.list.extra.OPT_MMAP];rewrite Nd,N;reflexivity. }
pose proof(YgFd _ _ _ _ Return)as Result.
destruct(YcjG entry(Ycj9 160)(Var Local(strlit "vl"))present ptr len Result)as(_&_&ActualLength).
cbn[eval]in ActualLength;rewrite V in ActualLength;injection ActualLength as Eq.
apply(YcjI entry lo hi kinds live node present ptr len Values Live Kind Nd Length); [congruence|exact Result].
Qed.
Local Lemma YgFj {F}(s t:state 64 F)g pat tail value:eval s g=Some(ValWord(n2w 0)) ->evaluate(Seq(If g pat panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intros G Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(YW5 g pat panLang.Skip s G),(evaluate_eqn panLang.Skip)in Run;exact Run.
Qed.
Local Lemma YgFk {F}(s t:state 64 F)g pat tail value:eval s g=Some(ValWord(n2w 1)) ->ends_path pat=true ->evaluate(Seq(If g pat panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->evaluate(pat,s)=(Some(panSem.Return value),t).
Proof.
intros G End Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite G in Run.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(evaluate(pat,s))as[[ret|]u]eqn:E.
- injection Run as<- <-;reflexivity.
- exfalso;exact(Y5w pat End s u E).
Qed.
Local Lemma YgFl {F}(s t:state 64 F)present ptr len:present<>n2w 0 ->evaluate(YgFU,s)=(Some(panSem.Return(Y0X present ptr len)),t) ->False.
Proof.
intros Hit Run;destruct(YcjJ YgFU s t _ eq_refl Run)as(e&entry&At&_&Read).
change(List.In e[YcjC;YcjC])in At.
destruct At as[<-|[<-|[]]];apply Hit;injection Read;intros;congruence.
Qed.
Local Lemma YgFm {F}(s:state 64 F)live nibs len w:YgFM s live nibs len ->eval s YgFL=Some(ValWord w) ->w<>n2w 0 ->exists node,Ya s(strlit "node")node/\live node.
Proof.
intros(node&pos&Nd&Live&_)G On.
exists node;split;[exact Nd|].
destruct Live as[->|Ok];[|exact Ok].
rewrite(YgFX _ _ Nd)in G;injection G as<-;contradiction.
Qed.
Theorem YgFn {F}(s t:state 64 F)kinds live nibs nlen lo hi present ptr len w:code s=Yi ->holds(Ylb kinds live)(memory s) ->holds(YLx lo hi kinds live)(memory s) ->YgFM s live nibs nlen ->eval s YgFL=Some(ValWord w) ->w<>n2w 0 ->evaluate(YgFK,s)=(Some(panSem.Return(Y0X present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Cur On Nonzero Run Hit.
destruct(YgFm s live nibs nlen w Cur On Nonzero)as(node&N&Live).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&final&Read&Rest& ->).
destruct(Yg4 _ _ _ Read)as(tag& ->).
pose proof(YgFA s kinds live node tag Graph Live N Read)as Tag.
set(checked:=set_var(strlit "k")(ValWord tag)s)in*.
assert(K:Ya checked(strlit "k")tag)by apply YaT.
assert(Nd:Ya checked(strlit "node")node)by(apply Yat;[discriminate|exact N]).
assert(Ck:code checked=Yi)by exact C.
destruct(kinds node)eqn:Kind.
- change(tag=n2w 0)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_=>assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity);rewrite(evaluate_eqn(Seq _ _))in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest;rewrite(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest;rewrite Yes in Rest;destruct(evaluate(pat,checked))as[[r|]u]eqn:Fail end.
+injection Rest as FailedCode _;subst r;exfalso;exact(Y8o _ _ _ _ Ck Fail I).
+exfalso;exact(Y8o _ _ _ _ Ck Fail I).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 1)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_=>assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity);pose proof(YgFk checked final g pat q _ Yes eq_refl Rest)as Leaf end.
exact(YgFh checked final kinds live node lo hi present ptr len Ck Values Live Kind Nd Leaf Hit).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 2)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_=>assert(No:eval checked g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity);pose proof(YgFj checked final g pat q _ No Rest)as Choose end.
rewrite(evaluate_eqn(If _ _ _))in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
exfalso;exact(YgFl _ _ _ _ _ Hit Choose).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 3)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_=>assert(No:eval checked g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity);pose proof(YgFj checked final g pat q _ No Rest)as Choose end.
rewrite(evaluate_eqn(If _ _ _))in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
exact(YgFi checked final kinds live node lo hi present ptr len Values Live Kind Nd Choose Hit).
Qed.
Import FunctionalExtensionality.
Import QbTK QAn QVn Qli QJ Qaf QkH QmX.
Local Lemma YgFo {F} p(s:state 64 F)q t:reached p s q t ->memaddrs t=memaddrs s/\be t=be s.
Proof.
intro At;induction At as[|a u b v _[D B]Step];[split;reflexivity|].
rewrite<-D,<-B;destruct Step;try solve[split;reflexivity];match goal with Run:evaluate(_,?before)=(_,?after)|-_=>destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_);exact(conj Dom End)end.
Qed.
Local Lemma YgFp {F}(s t:state 64 F)p:code s=Yi ->reached YcjD s p t ->memory t=memory s/\memaddrs t=memaddrs s/\be t=be s.
Proof.
intros C At;split;[|exact(YgFo _ _ _ _ At)].
apply functional_extensionality;intro a;exact(YgFc s t p C At a).
Qed.
Local Lemma YgFq {F} p:records_lexical_returns p=true ->forall(at_entry t:state 64 F),evaluate(p,at_entry)<>(Some Continue,t).
Proof.
induction p;cbn[records_lexical_returns];intros Checked at_entry t Run;try discriminate Checked.
all:try solve[exact(YasW _ _ _ _ Run)].
all:try solve[destruct o as[[[dst|][hook|]]|];try discriminate Checked;exact(YaI5 None _ _ _ _ Run)].
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval at_entry e);[|discriminate Run];destruct(bool_decide _);[|discriminate Run].
destruct(evaluate(p,_))as[ret u]eqn:E;injection Run as Code _;rewrite Code in E.
exact(IHp Checked _ _ E).
- destruct(eval at_entry e);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval at_entry e)as[[[w]| |]|],(eval at_entry e0)as[value|];try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- apply Bool.andb_true_iff in Checked as[A B];destruct(evaluate(p1,at_entry))as[[ret|]u]eqn:E.
+injection Run as Code _;rewrite Code in E;exact(IHp1 A _ _ E).
+exact(IHp2 B _ _ Run).
- apply Bool.andb_true_iff in Checked as[A B];destruct(eval at_entry e)as[[[w]| |]|];try discriminate Run.
destruct(negb _);[exact(IHp1 A _ _ Run)|exact(IHp2 B _ _ Run)].
- destruct(Galette.HOL.src.list.src.list.extra.OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]in Run;[|discriminate Run].
destruct(clock at_entry=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[ret|]u];[destruct ret|];try discriminate Run.
destruct(_&&_)%bool;[|discriminate Run].
destruct(evaluate(p,_))as[result final]eqn:E;injection Run as Code _;rewrite Code in E.
exact(IHp Checked _ _ E).
- destruct(eval at_entry e);[destruct(_<=?_)|];discriminate Run.
Qed.
Theorem YgFr {F}(start s t:state 64 F)kinds live nibs nlen lo hi present ptr len:code start=Yi ->holds(Ylb kinds live)(memory start) ->holds(YLx lo hi kinds live)(memory start) ->YyN start nibs(w2n nlen) ->reached YcjD start YgFJ s ->YgFM s live nibs nlen ->evaluate(YgFJ,s)=(Some(panSem.Return(Y0X present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Key;revert s.
intro s;remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel At Cur Run Hit.
rewrite trie_walk_loop_checked in Run.
rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s YgFL)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Active;[|discriminate Run].
assert(Nonzero:w<>n2w 0).
{ intro Z;apply Bool.negb_true_iff in Active;rewrite Z in Active;discriminate Active. }
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(NodeTest:eval(dec_clock s)YgFL=Some(ValWord w))by exact G.
assert(CurStep:YgFM(dec_clock s)live nibs nlen)by exact Cur.
assert(Cstep:code(dec_clock s)=Yi)by exact(YJ _ _ C _ _ At).
destruct(YgFp start s YgFJ C At)as(Mem&Domain&Endian).
assert(GraphStep:holds(Ylb kinds live)(memory(dec_clock s))).
{ change(holds(Ylb kinds live)(memory s));rewrite Mem;exact Graph. }
destruct(evaluate(YgFK,dec_clock s))as[[ret|]u]eqn:Step.
- destruct ret;try discriminate Run.
+exfalso;exact(YgFq YgFK eq_refl(dec_clock s)u Step).
+injection Run as GotValue _;rewrite GotValue in Step.
assert(ValStep:holds(YLx lo hi kinds live)(memory(dec_clock s))).
{ change(holds(YLx lo hi kinds live)(memory s));rewrite Mem;exact Values. }
exact(YgFn(dec_clock s)u kinds live nibs nlen lo hi present ptr len w Cstep GraphStep ValStep CurStep NodeTest Nonzero Step Hit).
- assert(KeyStep:YyN(dec_clock s)nibs(w2n nlen)).
{ change(YyN s nibs(w2n nlen));unfold YyN,Ybof,Yh4 in*.
rewrite Mem,Domain,Endian;exact Key. }
pose proof(YgFY(dec_clock s)u kinds live nibs nlen w Cstep GraphStep KeyStep CurStep NodeTest Nonzero Step)as Next.
assert(NextAt:reached YcjD start YgFJ u).
{ rewrite trie_walk_loop_checked in*.
exact(reached_child _ _ _ _ _ _ At(while_next_run _ _ s w None u G Nonzero Tick Step(or_introl eq_refl))). }
assert(Smaller:clock u<fuel).
{ pose proof(panSem.evaluate_clock _ _ _ _ Step)as Up.
change(clock u<=clock s-1)in Up;lia. }
apply(IH(clock u)Smaller u eq_refl NextAt Next);[rewrite trie_walk_loop_checked;exact Run|exact Hit].
Qed.
Theorem YgFs {F}(s t:state 64 F)kinds live root nibs nlen lo hi present ptr len:code s=Yi ->holds(Ylb kinds live)(memory s) ->holds(YLx lo hi kinds live)(memory s) ->YfI live root ->Ya s(strlit "node")root ->Ya s(strlit "nibs")nibs ->Ya s(strlit "nlen")nlen ->YyN s nibs(w2n nlen) ->evaluate(YcjD,s)=(Some(panSem.Return(Y0X present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Root Node Nibs Len Key Run Hit.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&final& [= <-] &Tail& ->).
set(entry:=set_var(strlit "pos")(ValWord(n2w 0))s)in*.
destruct(YgFe _ _ _ _ _ Tail)as[Loop|(empty_site&_&Miss)].
2:{ exfalso;exact(YgFf _ _ _ _ _ Hit Miss). }
assert(At:reached YcjD s YgFJ entry).
{ assert(Start:reached YcjD s(Seq YgFJ(panLang.Return YcjC))entry).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _)_).
apply dec_run;reflexivity. }
exact(reached_child _ _ _ _ _ _ Start(seq_left_run _ _ _)). }
assert(Cur:YgFM entry live nibs nlen).
{ exists root,(n2w 0);split;[apply Yat;[discriminate|exact Node]|split;[exact Root|]].
split;[apply YaT|split;[change(0<=w2n nlen);lia|]].
split;[apply Yat;[discriminate|exact Nibs]|apply Yat;[discriminate|exact Len]]. }
exact(YgFr s entry final kinds live nibs nlen lo hi present ptr len C Graph Values Key At Cur Loop Hit).
Qed.
End QbTL.
Module QbTM.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVN QbTL Qzz QqW QaP QT QN QU QaD QaA Qa2Z QaKM Qbb QAn QaVM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgFt kinds live a:Prop:=cells(Ylb kinds live)a \/cells(YLx 0 0 kinds live)a.
Local Example lookup_key_encoder:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)], (Yh guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example lookup_trie_walk:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)], (YcjD,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem YgFu {F}(s t:state 64 F)kinds live root key scratch lo hi present ptr len:code s=Yi ->holds(Ylb kinds live)(memory s) ->holds(YLx lo hi kinds live)(memory s) ->YfI live root ->Ya s(strlit "root")root ->Ya s(strlit "key_hash32")key ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord scratch) ->w2n scratch+64<=dimword 64 -> (forall a,YgFt kinds live a ->w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a) ->evaluate(Yh guestFn_trie_lookup,s)=(Some(panSem.Return(Y0X present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Live Root Key Buf Fits SeparatedRanges Run Hit.
lazymatch type of Run with evaluate(?p,_)=_=>let ast:=eval cbv[Yh guestFn_trie_lookup panLang.body]in p in lazymatch ast with Seq ?head ?tail=>destruct(YaE head tail s t _ eq_refl Run)as(encoded&Encode&Walk)end end.
destruct(YbM _ _ _ _ _ Encode I)as(args&body&ls&shape&val&u&Args&Lookup&Read&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key,Buf in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,lookup_key_encoder in Lookup.
destruct(_&&_)%bool;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(encoder:=st)in*end.
assert(Room:w2n(n2w 32:word 64)+4<dimword 64)by(vm_compute;reflexivity).
change(w2n scratch+2*w2n(n2w 32:word 64)<=dimword 64)in Fits.
pose proof(YcDy encoder u scratch(n2w 32)val eq_refl eq_refl Room Fits Read)as Nibbles.
destruct(YaGO encoder u scratch(n2w 32)val eq_refl eq_refl Room Fits Read)as(Globals&Keep).
change(YdV encoder u(w2n scratch)64)in Keep.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C).
destruct(YaUE _ _ _ _ _ Walk)as(vs&body&refs&form&final&RArgs&RLook&RRun).
cbn[eval extra.OPT_MMAP set_locals locals globals]in RArgs;rewrite Globals in RArgs.
change(FLOOKUP(globals encoder)(strlit "mpt_nib_scratch")=Some(ValWord scratch))in Buf.
rewrite Root,Buf in RArgs;injection RArgs as<-.
unfold lookup_code in RLook;cbn[set_locals code]in RLook.
rewrite Cu,lookup_trie_walk in RLook;destruct(_&&_)%bool;[injection RLook as<- <- <-|discriminate RLook].
assert(Gu:holds(Ylb kinds live)(memory u)).
{ eapply holds_local;[|exact Graph];intros a A;apply Keep,SeparatedRanges;left;exact A. }
assert(Vu:holds(YLx lo hi kinds live)(memory u)).
{ eapply holds_local;[|exact Values];intros a A;apply Keep,SeparatedRanges;right;exact A. }
lazymatch type of RRun with evaluate(_,?st)=_=>set(entry:=st)in*end.
exact(YgFs entry final kinds live root scratch(n2w 64)lo hi present ptr len Cu Gu Vu Live eq_refl eq_refl eq_refl Nibbles RRun Hit).
Qed.
End QbTM.
Module QbTN.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QCp QyI Qag QJ QT QN.
Local Opaque evaluate.
Local Transparent Yi.
Local Example decoder_digest_closure:forallb(fun k=>forallb(Qag.entry_ok k Y7E) (functions guestAst))YAY=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_digest_full:Y7E(strlit "rlp_decode_fully")=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_digest_slices:Y7E(strlit "rlp_list_to_slices")=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_digest_item:Y7E(strlit "rlp_item")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition YgFv {F}(s t:state 64 F):Prop:=forall key,List.In key YAY ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Lemma YgFw {F}(s t:state 64 F)f(args:list(v 64))p ls sh r:Y7E f=true ->lookup_code Yi f args=Some(p,(ls,sh)) ->code s=Yi ->evaluate(p,s)=(r,t) ->YgFv s t.
Proof.
intros Allowed Look C Run key In.
pose proof((proj1(forallb_forall _ _))decoder_digest_closure key In)as Closed.
assert(Callee:forall table,table=Yi ->lookup_code table f args=Some(p,(ls,sh)) ->keeps_key key Y7E p=true).
{ intros table Table Entry;unfold lookup_code in Entry.
destruct(FLOOKUP table f)as[[xs[b rt]]|]eqn:Found;[|discriminate].
destruct(_&&_)%bool in Entry;[injection Entry as<- _ _|discriminate].
rewrite Table in Found.
exact(YazV key Y7E f xs b rt Closed Found Allowed). }
exact(Yap key Y7E Closed(p,s)C(Callee Yi eq_refl Look)r t Run).
Qed.
End QbTN.
Module QbTO.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa0b Qa0a QaWL Qx5 Q6g QtJ QBr QrZ QCp Qa1C Qar Qad QQ QN QT Qa1 Qax QU QaO QbTN.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Lemma after_mpt_guard {F} g args tail(s t:state 64 F)out:code s=Yi ->evaluate(Seq(If g(Call(Some(None,None))(strlit "mpt_fail")args)Skip)tail,s)= (Some(panSem.Return out),t) ->eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|tag fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn Skip)in E;exact(conj eq_refl E).
- destruct(evaluate(Call _ _ _,s))as[[r|]last]eqn:Bad.
+injection E as ->_;exfalso;exact(Y8o _ _ _ _ C Bad Logic.I).
+exfalso;exact(Y8o _ _ _ _ C Bad Logic.I).
Qed.
Definition YgFx:prog 64:=match account_tail with|Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ fields)))=>fields|_=>Skip end.
Local Example slices_entry:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YgFy {F}(s t:state 64 F)hp fp sp ptr rem dst lo hi out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->Ya s(strlit "acct_out")dst ->lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->exists(en last:state 64 F)next,mapped en/\YaI en next fp sp/\YbA next fp sp/\ w2n hp+64<=w2n next/\ Ya en(strlit "arr")hp/\Ya en(strlit "acct_out")dst/\ YsE en hp 4 lo hi/\YgFv s en/\ evaluate(YgFx,en)=(Some(panSem.Return out),last) /\memory t=memory last.
Proof.
intros Map Arena Ord P N D Low Fit Bound Run.
unfold decoder_body,Yh in Run;cbn[guestFn_decode_account_from_leaf body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it&v&_&It& ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err&z&_&Err& ->).
lazymatch type of Err with evaluate(_,?x)=_=>set(start:=x)in*end.
destruct(YagP 20(strlit "it")(strlit "rlp_decode_fully") [Var Local(strlit "p");Var Local(strlit "n")]account_tail start z out(proj1 Map)Err)as(args&pc&ls&sh&value&parsed&Args&Look&Parse&Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as<-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
pose proof(YgFw parsed_entry parsed(strlit "rlp_decode_fully")_ _ _ _ _ decoder_digest_full Look(proj1 Map)Parse)as FixedAtParse.
assert(Was:QtJ.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YaHV _ _ _ _ Look s parsed_entry parsed hp fp sp value Was Parse)as(Mp&_&Hp&_).
destruct(YaAt ptr rem value(YaAs ptr rem pc ls sh(dec_clock start)parsed value Map Look Parse)ltac:(pose proof(w2n_lt hp);lia))as(tag&data&size& -> &Lower&End).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord size;ValWord rem]) (set_locals(locals start)parsed))in Tail.
destruct(after_mpt_guard _ _ _ before z out(proj1 Mp)Tail)as(_&ToSlices).
destruct(Ybc _ _ _ _ _ _ _ _ ToSlices)as(vs&b&l&rt&rv&sliced&q&A&Lookup&Slice&Next& ->).
cbn[extra.OPT_MMAP eval before set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A.
change(Some[ValWord data;ValWord size]=Some vs)in A;injection A as<-.
change(code before)with(code parsed)in Lookup;rewrite(proj1 Mp)in Lookup.
assert(LookupSlice:lookup_code Yi(strlit "rlp_list_to_slices")[ValWord data;ValWord size]=Some(Yh guestFn_rlp_list_to_slices, (FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size),Comb[One;One]))).
{ unfold lookup_code;rewrite slices_entry.
match goal with|- (if ?test then _ else _)=_=>assert(Check:test=true)by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);rewrite Check;reflexivity end. }
rewrite LookupSlice in Lookup;injection Lookup as<- <- <-.
lazymatch type of Slice with evaluate(_,?x)=_=>set(entry:=x)in*end.
pose proof(YgFw entry sliced(strlit "rlp_list_to_slices")_ _ _ _ _ decoder_digest_slices LookupSlice(proj1 Mp)Slice)as FixedAtSlice.
assert(Ptr:Ya entry(strlit "p")data).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "p")=Some(ValWord data)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya entry(strlit "len")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "len")=Some(ValWord size)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YcmF entry sliced hp fp sp data size rv Mp Hp Ord Ptr Len ltac:(lia)Slice)as(count& -> &Descs).
destruct(YbBj entry sliced hp fp sp _ Mp Hp Ord Slice)as(other&Eq&_&Frame).
injection Eq as<-.
set(after:=set_var(strlit "sl")(panSem.RStruct[ValWord hp;ValWord count])(set_locals(locals before)sliced))in Next.
pose proof(YI _ _ _ _ Slice Mp)as(Mc&Md).
destruct(after_mpt_guard _ _ _ after q out Mc Next)as(Four&Local).
cbn[eval after set_var set_locals locals]in Four;rewrite FLOOKUP_UPDATE in Four.
change(Some(ValWord(if negb(bool_decide(count=n2w 4))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Four.
destruct(bool_decide(count=n2w 4))eqn:Count;[apply bool_decide_spec in Count;subst count|discriminate Four].
destruct Frame as(Span&Ptr' &Ord' &_&_).
destruct(returned_decl _ _ _ _ _ _ _ Local)as(arr&finish&V&Fields& ->).
cbn[eval after set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord hp)=Some arr)in V;injection V as<-.
lazymatch type of Fields with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(A:Ya en(strlit "arr")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Dst:Ya en(strlit "acct_out")dst)by(unfold en,after,before,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
exists en,finish,(Yab hp(n2w(4*16)));split;[exact(conj Mc Md)|split; [exact Ptr'|split;[exact Ord'|split;[exact Span|split;[exact A|split;[exact Dst|split;[|split;[|exact(conj Fields eq_refl)]]]]]]]].
- intros j In;destruct(Descs j In)as(p&n&Cell&At&Nz&Fits).
exists p,n;split;[exact Cell|split;[lia|split;[exact Nz|lia]]].
- intros key In.
exact(eq_trans(FixedAtSlice key In)(FixedAtParse key In)).
Qed.
End QbTO.
Module QbTP.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbTO QaWH Qx5 QtJ QUz QU QQ QaO Qaa Qax QN QT Qar QCp QbTN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation arr_key:=(strlit "arr").
Local Abbreviation out_key:=(strlit "acct_out").
Definition YgFz(name:mlstring)i tail:prog 64:=DecCall name(Comb[One;One;One;One])(strlit "rlp_item")(Ycm3 arr_key i)tail.
Definition YgG0:prog 64:=match YgFx with DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ p))=>p|_=>Skip end.
Definition YgG1:prog 64:=match YgG0 with DecCall _ _ _ _ p=>p|_=>Skip end.
Local Example account_code_hash_field:YgG0=YgFz(strlit "f3")3 YgG1.
Proof. reflexivity. Qed.
Local Example account_first_fields:YgFx=YgFz(strlit "f0")0(YgFz(strlit "f1")1(YgFz(strlit "f2")2 YgG0)).
Proof. reflexivity. Qed.
Local Lemma YgG2 {F}(s t:state 64 F)arr count lo hi fence:YRe s t fence ->w2n arr+16*count<=fence ->fence<dimword 64 ->YsE s arr count lo hi ->YsE t arr count lo hi.
Proof.
intros(_&_&Keep)Bound Room Rows j J;destruct(Rows j J)as(p&n&Cells&Fit).
exists p,n;split;[|exact Fit];unfold descriptor in*.
rewrite !Keep;[exact Cells| |].
- rewrite(proj2(Yzv arr j 8)),Yo by lia;lia.
- rewrite(proj1(Yzv arr j 8)),Yo by lia;lia.
Qed.
Local Lemma YgG3 {F}(s t:state 64 F)name index tail hp fp sp arr dst lo hi out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s arr_key arr ->Ya s out_key dst ->name<>arr_key ->name<>out_key ->index<4 ->w2n arr+64<=w2n hp ->hi<dimword 64 ->YsE s arr 4 lo hi ->evaluate(YgFz name index tail,s)=(Some(panSem.Return out),t) ->exists(entry last:state 64 F)tag ptr size total,Ya entry arr_key arr/\Ya entry out_key dst/\mapped entry/\ YaI entry hp fp sp/\YsE entry arr 4 lo hi/\ FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]) /\ lo<=w2n ptr/\w2n ptr+w2n size<=hi/\YgFv s entry/\ (forall key,key<>name ->FLOOKUP(locals entry)key=FLOOKUP(locals s)key) /\ evaluate(tail,entry)=(Some(panSem.Return out),last) /\memory t=memory last.
Proof.
intros Map Arena Ord A D AN DN Index Span Ceiling Rows Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&mid&last&Args&Look&Exec&Next& ->).
destruct(Ycm5 s mid arr_key arr index 4 lo hi vs b ls sh v Map A Rows Index Ceiling Args Look Exec)as(tag&ptr&size&total&Result&Min&Max).
rewrite(proj1 Map)in Look.
set(en:=set_locals ls(dec_clock s))in Exec.
pose proof(YgFw en mid(strlit "rlp_item")_ _ _ _ _ decoder_digest_item Look(proj1 Map)Exec)as Fixed.
assert(Pre:QtJ.framed s en hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YYv _ _ _ _ Look s en mid hp fp sp v Pre Exec)as(M&_&P&Below&_).
set(entry:=set_var name v(set_locals(locals s)mid))in*.
assert(Ar:Ya entry arr_key arr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=arr_key));congruence).
assert(Dst:Ya entry out_key dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=out_key));congruence).
assert(Value:FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Result;destruct(decide(name=name));[reflexivity|contradiction]).
assert(Keep:YsE entry arr 4 lo hi).
{ apply(YgG2 s entry arr 4 lo hi(w2n fp));[exact Below| |apply w2n_lt|exact Rows].
destruct Ord as(_&Up&Low&_);lia. }
exists entry,last,tag,ptr,size,total;split;[exact Ar|split;[exact Dst|split;[exact M|split;[exact P|split;[exact Keep|split;[exact Value|split;[exact Min|split;[exact Max|split;[exact Fixed|split;[|exact(conj Next eq_refl)]]]]]]]]]].
intros key Other;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=key));congruence.
Qed.
Theorem YgG4 {F}(s t:state 64 F)hp fp sp ptr rem dst lo hi out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->Ya s out_key dst ->lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->exists(entry fin:state 64 F)tag root size total ct code_ptr code_size code_total,mapped entry/\Ya entry out_key dst/\ FLOOKUP(locals entry)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]) /\ FLOOKUP(locals entry)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord code_ptr;ValWord code_size;ValWord code_total]) /\ lo<=w2n root/\w2n root+w2n size<=hi/\YgFv s entry/\ evaluate(YgG1,entry)=(Some(panSem.Return out),fin) /\memory t=memory fin.
Proof.
intros M Arena Order P N D Low Fit Bound Run.
destruct(YgFy s t hp fp sp ptr rem dst lo hi out M Arena Order P N D Low Fit Bound Run)as(en&last&next&Me&Pe&Oe&Span&Arr&Dst&Rows&Fixed&Body&End).
assert(Ceiling:hi<dimword 64)by(pose proof(w2n_lt hp);lia).
rewrite account_first_fields in Body.
destruct(YgG3 en last(strlit "f0")0 _ next fp sp hp dst lo hi out Me Pe Oe Arr Dst ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Rows Body)as(u&z&_&_&_&_&Au&Du&Mu&Pu&Ru&_&_&_&Fixed0&_&V&E).
destruct(YgG3 u z(strlit "f1")1 _ next fp sp hp dst lo hi out Mu Pu Oe Au Du ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Ru V)as(x&y&_&_&_&_&Ax&Dx&Mx&Px&Rx&_&_&_&Fixed1&_&W&J).
destruct(YgG3 x y(strlit "f2")2 _ next fp sp hp dst lo hi out Mx Px Oe Ax Dx ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Rx W)as(k&p&tag&root&size&total&Ak&Dk&Mk&Pk&Rk&Field&Min&Max&Fixed2&_&Continue&Km).
rewrite account_code_hash_field in Continue.
destruct(YgG3 k p(strlit "f3")3 _ next fp sp hp dst lo hi out Mk Pk Oe Ak Dk ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Rk Continue)as(entry&fin&ct&payload&len&bytes&_&A&Map&_&_&Code&_&_&Fixed3&Other&Return&Done).
exists entry,fin,tag,root,size,total,ct,payload,len,bytes;split;[exact Map|split;[exact A|split;[rewrite Other by discriminate;exact Field|split;[exact Code|split;[exact Min|split;[exact Max|split;[|split;[exact Return|congruence]]]]]]]].
intros key In.
exact(eq_trans(Fixed3 key In)(eq_trans(Fixed2 key In) (eq_trans(Fixed1 key In)(eq_trans(Fixed0 key In)(Fixed key In))))).
Qed.
End QbTP.
Module QbTQ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QCp QaMl Q1e QrZ QaI QaN QZ QaZ QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgG5 off field absent fail:prog 64:=let bytes:=RField 2(Var Local field)in If(Cmp Equal bytes(Const(n2w 0))) (Store(YcOP off)(Var Global absent)) (Seq(If(Cmp NotEqual bytes(Const(n2w 32))) (Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)])Skip) (Store(YcOP off)(RField 1(Var Local field)))).
Lemma YgG6 {F}(s t:state 64 F)off field absent fail dst tag ptr size total default:code s=Yi ->Ya s YKA dst ->FLOOKUP(locals s)field=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]) ->FLOOKUP(globals s)absent=Some(ValWord default) ->evaluate(YgG5 off field absent fail,s)=(None,t) ->exists key, (key=default/\size=n2w 0 \/key=ptr/\size=n2w 32) /\Yl t dst off=panSem.Word key/\ globals t=globals s/\locals t=locals s/\ forall a,a<>(dst+n2w off)%w ->memory t a=memory s a.
Proof.
intros C D Field Absent Run.
assert(E:forall e key,eval s e=Some(ValWord key) ->evaluate(Store(YcOP off)e,s)=(None,t) ->Yl t dst off=panSem.Word key/\globals t=globals s/\locals t=locals s/\ forall a,a<>(dst+n2w off)%w ->memory t a=memory s a).
{ intros e key V StoreRun.
destruct(YbQ _ _ _ _ _ _(YcOg s dst off D)V StoreRun)as(_&Cell&Other).
destruct(Ybm _ _ _ _ StoreRun)as(L&G).
exact(conj Cell(conj G(conj L Other))). }
unfold YgG5 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Field in Run.
change((if negb(bool_decide((if bool_decide(size=n2w 0)then n2w 1 else n2w 0)=n2w 0:>word 64))then evaluate(Store(YcOP off)(Var Global absent),s)else evaluate(Seq(If(Cmp NotEqual(RField 2(Var Local field))(Const(n2w 32))) (Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)])Skip) (Store(YcOP off)(RField 1(Var Local field))),s))=(None,t))in Run.
destruct(bool_decide(size=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in Run;cbn[negb]in Run.
exists default;split;[left;auto|exact(E(Var Global absent)default Absent Run)].
- rewrite(proj2(bool_decide_spec _)eq_refl)in Run;cbn[negb]in Run.
destruct(Ya2 _ _ _ _ Run)as(u&Guard&StoreRun).
pose proof(YID _ _ _ _ C Guard)as Same;subst u.
assert(Size:size=n2w 32).
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Field in Guard.
destruct(bool_decide(size=n2w 32))eqn:X;[apply bool_decide_spec in X;exact X|exfalso].
change((if negb(bool_decide((if negb(bool_decide(size=n2w 32))then n2w 1 else n2w 0)=n2w 0:>word 64))then evaluate(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)],s)else evaluate(Skip,s))=(None,s))in Guard.
rewrite X in Guard;cbn[negb]in Guard.
exact(Y8o _ _ _ _ C Guard Logic.I). }
exists ptr;split;[right;auto|].
apply(E(RField 1(Var Local field)));[cbn[eval];rewrite Field;reflexivity|exact StoreRun].
Qed.
End QbTQ.
Module QbTR.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbTP QbTQ QyI QCp Qag QjP QaM Qab QaD QZ QQ QJ Qaf QU QF4 QT QN Qa6 Qar.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Definition YgG7:prog 64:=Seq(YgG5 40(strlit "f2")(strlit "empty_trie_root")23) (Seq(YgG5 48(strlit "f3")(strlit "empty_code_hash")24) (panLang.Return(Const(n2w 0)))).
Definition YgG8(p:prog 64):bool:=match p with|Seq(If(Cmp Equal(RField 2(Var Local key))(Const w))_ _)_=>bool_decide(key=strlit "f2")&&bool_decide(w=n2w 0) |_=>false end.
Definition YgG9:=map strlit["acct_out";"f2";"f3"].
Local Example root_digest_path:prefix_target YgG8 YgG9 YgG1=Some YgG7.
Proof. vm_compute;reflexivity. Qed.
Definition YgGA f:=bool_decide(f=strlit "mpt_fail" \/f=strlit "memzero").
Local Example digest_tail_constants:forallb(fun k=>forallb(Qag.entry_ok k YgGA)(functions guestAst) &&keeps_key k YgGA YgG1)YAY=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YgGB {F}(s t:state 64 F)dst tag root size total ct ptr len bytes empty code_empty out:code s=Yi ->Ya s YKA dst ->FLOOKUP(locals s)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]) ->FLOOKUP(locals s)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord ptr;ValWord len;ValWord bytes]) ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_empty) ->evaluate(YgG1,s)=(Some(panSem.Return out),t) ->exists key,Yl t dst 40=panSem.Word key/\(key=empty \/key=root/\size=n2w 32).
Proof.
intros C D F2 F3 Root Code Run.
destruct(Yhc _ _ _ _ root_digest_path _ _ _ _ _(reached_root YgG1 s)Run)as(u&last&Path&At&Slots&Tail).
destruct(Ykp _ _ _ _ _ Path _ _ Tail)as(exit&Whole&Same).
rewrite Run in Whole;injection Whole as<-.
pose proof(f_equal(@memory _ _)Same:memory t=memory last)as Mem.
assert(Keep:forall k,List.In k YAY ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In.
pose proof((proj1(forallb_forall _ _))digest_tail_constants k In)as Q.
apply Bool.andb_true_iff in Q as(Closed&Rule).
exact(proj2(Yai _ _ Closed _ _ _ _ C Rule At)). }
assert(Ru:FLOOKUP(globals u)(strlit "empty_trie_root")=Some(ValWord empty))by(rewrite Keep;[exact Root|cbn;auto]).
assert(Cu:FLOOKUP(globals u)(strlit "empty_code_hash")=Some(ValWord code_empty))by(rewrite Keep;[exact Code|cbn;auto]).
assert(Du:Ya u YKA dst)by(unfold Ya;rewrite Slots;[exact D|cbn;auto]).
assert(A:FLOOKUP(locals u)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]))by(rewrite Slots;[exact F2|cbn;auto]).
assert(B:FLOOKUP(locals u)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord ptr;ValWord len;ValWord bytes]))by(rewrite Slots;[exact F3|cbn;auto]).
unfold YgG7 in Tail.
destruct(YaE(YgG5 40(strlit "f2")(strlit "empty_trie_root")23)_ _ _ _ eq_refl Tail)as(x&SetRoot&Rest).
destruct(YaE(YgG5 48(strlit "f3")(strlit "empty_code_hash")24)_ _ _ _ eq_refl Rest)as(y&SetCode&Return).
pose proof(YJ _ _ C _ _ At)as CodeU.
destruct(YgG6 u x 40(strlit "f2")(strlit "empty_trie_root")23 dst tag root size total empty CodeU Du A Ru SetRoot)as(key&Choice&Value&G&L&_).
assert(CodeX:code x=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ SetRoot)CodeU).
assert(Dx:Ya x YKA dst)by(unfold Ya;now rewrite L).
destruct(YgG6 x y 48(strlit "f3")(strlit "empty_code_hash")24 dst ct ptr len bytes code_empty CodeX Dx ltac:(now rewrite L)ltac:(now rewrite G)SetCode)as(_&_&_&_&_&Frame).
pose proof(f_equal(@memory _ _) (YbVy _ _ _ _ Return):memory last=memory y)as Kept.
exists key;split.
- unfold Yl in*;rewrite Mem,Kept,Frame;[exact Value|].
intro Eq;apply(proj1(YdC dst 40 48 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate.
- destruct Choice as[(-> &_)|(Eq&Sz)];[left;reflexivity|right;exact(conj Eq Sz)].
Qed.
Theorem YgGC {F}(s t:state 64 F)hp fp sp ptr rem dst lo hi empty code_empty out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->Ya s YKA dst ->lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_empty) ->evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->exists key,Yl t dst 40=panSem.Word key/\(key=empty \/lo<=w2n key/\w2n key+32<=hi).
Proof.
intros M Arena Ordered P N D Low Fit Bound Empty CodeEmpty Run.
destruct(YgG4 s t hp fp sp ptr rem dst lo hi out M Arena Ordered P N D Low Fit Bound Run)as(entry&last&tag&root&size&total&ct&payload&len&bytes&Map&Dst&F2&F3&Min&Max&Fixed&Tail&Mem).
assert(A:FLOOKUP(globals entry)(strlit "empty_trie_root")=Some(ValWord empty))by(rewrite Fixed;[exact Empty|cbn;auto]).
assert(B:FLOOKUP(globals entry)(strlit "empty_code_hash")=Some(ValWord code_empty))by(rewrite Fixed;[exact CodeEmpty|cbn;auto]).
destruct(YgGB entry last dst tag root size total ct payload len bytes empty code_empty out(proj1 Map)Dst F2 F3 A B Tail)as(key&Cell&Choice).
exists key;split.
- unfold Yl;rewrite Mem;exact Cell.
- destruct Choice as[IsEmpty|(-> &Sz)];[left;exact IsEmpty|right].
rewrite Sz in Max;change(w2n(n2w 32:word 64))with 32 in Max.
exact(conj Min Max).
Qed.
End QbTR.
Module QbTS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaVL QaVM QbTR QyI QF4 Qag Qlo Qab QQ Qar Qad QZ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgGD:=YAY++map strlit["frame_mem_ptr";"scratch_ptr"].
Definition YgGE:=Eval vm_compute in grow_preparation 18[strlit "ws_get_account_optional"].
Definition YgGF f:=existsb(fun k=>bool_decide(f=k))YgGE.
Definition YgGG:=Eval vm_compute in grow_preparation 16[strlit "ws_account_leaf"].
Definition YgGH f:=existsb(fun k=>bool_decide(f=k))YgGG.
Local Example leaf_keeps_keys:forallb(fun k=>forallb(Qag.entry_ok k YgGH)(functions guestAst) &&keeps_key k YgGH YbVu)YgGD=true.
Proof. vm_compute;reflexivity. Qed.
Local Example optional_keeps_roots:forallb(fun k=>forallb(Qag.entry_ok k YgGF)(functions guestAst) &&keeps_key k YgGF YC2)YAY=true.
Proof. vm_compute;reflexivity. Qed.
Definition YgGI {F}(s:state 64 F)lo hi:Prop:=forall en out present ptr len,Yj en=Yj s ->evaluate(YbVu,en)=(Some(panSem.Return(Y0X present ptr len)),out) ->present<>n2w 0 ->lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Theorem YgGJ {F}(s t:state 64 F)hp fp sp lo hi empty code_hash out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->hi<=w2n hp ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->YgGI s lo hi ->evaluate(Yciv,s)=(Some(panSem.Return out),t) ->exists root,out=ValWord root/\(root=empty \/lo<=w2n root/\w2n root+32<=hi).
Proof.
intros M Arena Ordered Limit Empty CodeHash Span Run;pose proof(proj1 M)as C.
destruct(Ycj0 s t out C Run)as(opt&optdone&account&OptFrame&OptRun&_&Choice).
pose proof(f_equal(@code _ _)OptFrame:code opt=code s)as Oc.
pose proof(f_equal(@globals _ _)OptFrame:globals opt=globals s)as Og.
assert(Co:code opt=Yi)by congruence.
destruct Choice as[(_&NoAccount)| (HasAccount&root& -> &Cell)].
- pose proof((proj1(forallb_forall _ _))optional_keeps_roots(strlit "empty_trie_root") (or_introl eq_refl))as Q.
apply Bool.andb_true_iff in Q as(Closed&Rule).
pose proof(Yap _ _ Closed(YC2,opt)Co Rule _ _ OptRun)as G.
change(FLOOKUP(globals optdone)(strlit "empty_trie_root")=FLOOKUP(globals opt)(strlit "empty_trie_root"))in G.
rewrite Og,Empty in G;rewrite G in NoAccount;injection NoAccount as<-.
exists empty;exact(conj eq_refl(or_introl eq_refl)).
- destruct(Ycj5 opt optdone(ValWord account)Co OptRun)as(leaf&leafdone&present&ptr&len&Start&LeafRun& [(_&E&_)|(Present&cut&last&Leaf&Cut&Call&CutMem)]).
{ injection E as E;contradiction. }
assert(Frame:Yj leaf=Yj s)by exact(eq_trans Start OptFrame).
pose proof(f_equal(@code _ _)Frame:code leaf=code s)as Lc.
pose proof(f_equal(@globals _ _)Frame:globals leaf=globals s)as Lg.
pose proof(f_equal(@memaddrs _ _)Frame:memaddrs leaf=memaddrs s)as Ld.
pose proof(f_equal(@globals _ _)Cut:globals cut=globals leafdone)as CutG.
pose proof(f_equal(@memaddrs _ _)Cut:memaddrs cut=memaddrs leafdone)as CutD.
pose proof(f_equal(@code _ _)Cut:code cut=code leafdone)as CutC.
assert(Cl:code leaf=Yi)by congruence.
assert(Cu:code cut=Yi)by exact(eq_trans CutC(eq_trans(evaluate_code_invariant _ _ _ _ LeafRun)Cl)).
destruct(Ycj6 cut last present ptr len(ValWord account)Cu Leaf Call)as(dec&fin&dst&value&Addr&Heap&G&_&DecC&Domain&Room&Cap&P&N&Dst&Decode&End).
injection Addr as<-.
destruct(Span leaf leafdone present ptr len Frame LeafRun Present)as(Low&Fit).
assert(Keys:forall k,List.In k YgGD ->FLOOKUP(globals cut)k=FLOOKUP(globals s)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))leaf_keeps_keys k In)as Q.
apply Bool.andb_true_iff in Q as(Closed&Rule).
rewrite CutG,<-Lg.
exact(Yap _ _ Closed(YbVu,leaf)Cl Rule _ _ LeafRun). }
assert(Hp:FLOOKUP(globals cut)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite CutG.
exact(YbW0 leaf leafdone hp _ Cl ltac:(rewrite Lg;exact(proj1 Arena))LeafRun). }
rewrite Hp in Heap;injection Heap as<-.
assert(Fp:FLOOKUP(globals cut)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto));exact(proj1(proj2 Arena))).
assert(Sp:FLOOKUP(globals cut)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite(Keys(strlit "scratch_ptr")ltac:(cbn;auto));exact(proj2(proj2 Arena))).
set(next:=Yab hp(n2w 56))in*.
assert(Dir:YaI dec next fp sp)by(unfold YaI;rewrite G,!FLOOKUP_UPDATE;exact(conj eq_refl(conj Fp Sp))).
assert(Next:YbA next fp sp).
{ destruct Ordered as(At&Top&Bottom&Ord&EndSp&Ah&Af&As).
specialize(Room Top);change(w2n Yy)with scratchStart in Cap.
unfold YbA;repeat split;try assumption;try lia;unfold next,Yab;apply aligned_align. }
assert(Within:hi<=w2n next).
{ specialize(Room(proj1(proj2 Ordered)));lia. }
assert(MapDec:mapped dec).
{ split;[exact DecC|];rewrite Domain,CutD,(proj1(evaluate_invariants _ _ _ _ LeafRun)),Ld;exact(proj2 M). }
assert(E:FLOOKUP(globals dec)(strlit "empty_trie_root")=Some(ValWord empty))by(rewrite G,FLOOKUP_UPDATE,Keys by(cbn;auto);exact Empty).
assert(H:FLOOKUP(globals dec)(strlit "empty_code_hash")=Some(ValWord code_hash))by(rewrite G,FLOOKUP_UPDATE,Keys by(cbn;auto);exact CodeHash).
destruct(YgGC dec fin next fp sp ptr len hp lo hi empty code_hash value MapDec Dir Next P N Dst Low Fit Within E H Decode)as(key&Word&Range).
unfold Yl in Cell,Word;rewrite CutMem,End,Word in Cell;injection Cell as<-.
exists key;exact(conj eq_refl Range).
Qed.
End QbTS.
Module QbTT.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaP Qzz QJ Qaf QaM Qab QF4 QN QT QU QaD QaA Qtw Qdb QbL Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgGK:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ws");Const(n2w 24)]).
Definition YgGL:=[YgGK;Var Local(strlit "h")].
Definition YgGM:prog 64:=DecCall(strlit "r")(Comb[One;One;One]) (strlit "trie_lookup")YgGL YbVs.
Definition YgGN(p:prog 64):bool:=match p with DecCall _ _ name _ _=>bool_decide(name=strlit "trie_lookup")|_=>false end.
Local Example account_lookup_path:prefix_target YgGN[]YbVu=Some YgGM.
Proof. vm_compute;reflexivity. Qed.
Local Example account_lookup_decl:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)], (Yh guestFn_trie_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem YgGO {F}(s t:state 64 F)out:code s=Yi ->evaluate(YbVu,s)=(Some(panSem.Return out),t) ->exists caller entry final ws root key,reached YbVu s YgGM caller/\ FLOOKUP(globals caller)(strlit "ws")=Some(ValWord ws) /\ memory caller(ws+n2w 24)%w=panSem.Word root/\ code entry=Yi/\ reached YbVu s(Yh guestFn_trie_lookup)entry/\ Ya entry(strlit "root")root/\Ya entry(strlit "key_hash32")key/\ evaluate(Yh guestFn_trie_lookup,entry)=(Some(panSem.Return out),final) /\ caller_path YgGN YgGM caller YbVu s/\ Yj entry=Yj caller.
Proof.
intros C Run.
destruct(Yhc _ _ _ _ account_lookup_path _ _ _ _ _(reached_root _ s)Run)as(caller&last&Path&Site&_&Eval).
destruct(Yzh _ _ _ _ _ _ _ _ _ _ Site Eval)as(vs&body&ls&shape&val&z&ret&Args&Lookup&At&Read&_&Tail).
change(extra.OPT_MMAP(eval caller)YgGL=Some vs)in Args.
cbn[YgGL extra.OPT_MMAP]in Args.
destruct(eval caller YgGK)as[root_value|]eqn:R;[|discriminate Args].
destruct(eval caller(Var Local(strlit "h")))as[key_value|]in Args;[|discriminate Args].
destruct(Yg4 _ _ _ R)as(root& ->);injection Args as<-.
rewrite(YJ _ _ C _ _ Site)in Lookup.
unfold lookup_code in Lookup;rewrite account_lookup_decl in Lookup.
destruct(_&&_)%bool eqn:Shapes in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
apply Bool.andb_true_iff in Shapes as[_ Shapes];apply bool_decide_spec in Shapes.
assert(KeyShape:shape_of key_value=One).
{ inversion Shapes as[|a b xs ys _ Good];subst.
inversion Good as[|c d cs ds K _];symmetry;exact K. }
destruct(YfD key_value KeyShape)as(key& ->).
destruct(Yb5l _ _ _ R)as(address&A&_&Root).
cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(globals caller)(strlit "ws"))as[[[ws]| |]|]eqn:Ws in A;try discriminate A.
change(Some(ValWord(ws+(n2w 24+n2w 0))%w)=Some(ValWord address))in A.
rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(exit_entry:=st)in*end.
unfold YbVs in Tail.
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q exit_entry ret out eq_refl Tail)as(released&Release&End)end.
destruct(YbM _ _ _ _ _ Release I)as(_&_&_&_&_&last_release&_&_&_&_& ->).
unfold loc in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End.
assert(Binding:FLOOKUP(locals exit_entry)(strlit "r")=Some val)by(unfold exit_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[set_locals locals]in End;rewrite Binding in End.
destruct(_<=?_)in End;[injection End as Value _;subst val|discriminate End].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in*end.
exists caller,entry,z,ws,root,key;repeat split;try assumption;try reflexivity.
exact(YJ _ _ C _ _ At).
Qed.
End QbTT.
Module QbTU.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbTH QbTT QF4 QaWy QbTM Qzz QaP QaWQ QaWR Qgh Qxs Qbo Qcx Qab QbTS Qcr Qan QaS QQ QT Qae Qaa Qad.
Open Scope N_scope.
Local Example account_leaf_uses_hash_prefix:before_mark YgGN YbVu=YgF1.
Proof. reflexivity. Qed.
Local Lemma YgGP(bound:word 64)floor kinds live:Yjr(w2n bound)live kinds ->YDM 0 floor kinds live ->forall a,YgFt kinds live a ->floor<=w2n a.
Proof.
intros Layout Sep.
assert(Above:forall node,live node ->floor<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|Good];[|exact Good].
destruct(kinds node);cbn[YcY]in Bad;lia. }
assert(Offset:forall node off,live node ->off+8<=YcY(kinds node) ->floor<=w2n(node+n2w off)%w).
{ intros node off In Fit;pose proof(Above node In);pose proof(proj1 Layout node In).
rewrite Yo by(pose proof(w2n_lt bound);lia);lia. }
intros a[Shape|Value].
- change(Y2V kinds live a)in Shape.
destruct Shape as(node&In& [->|Other]);[exact(Above node In)|].
destruct(kinds node)eqn:Kind in Other;try contradiction.
+subst a;apply Offset;[exact In|now rewrite Kind].
+destruct Other as(i&Small& ->);unfold slot_address.
apply Offset;[exact In|rewrite Kind;cbn[YcY];lia].
- change(Ycds kinds live a)in Value.
destruct Value as(node&off&In&At& [->| ->]);apply Offset;[exact In| |exact In|];destruct(kinds node);cbn[YTy YcY]in*;try discriminate At;injection At as<-;lia.
Qed.
Theorem YgGQ {F}(s:state 64 F)hp ws nib lo hi:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s Yc1 Yc0 YG ->Y6p s ws lo hi ->w2n YG<=w2n ws ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->YgGI s lo hi.
Proof.
intros M Heap Limit Scratch Forest WsLow Nib NibLow en out present ptr len Frame Run Hit.
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as MemEn.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as GlobEn.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
destruct(YgGO en out _(proj1 Me)Run)as(caller&entry&final&found_ws&root&key&At&Found&AtRoot&Code&Visit&R&K&Lookup&Prefix&EntryFrame).
destruct(YfM _ _ _ _ _ Prefix)as(mid&Before&Data).
rewrite account_leaf_uses_hash_prefix in Before.
assert(HeapEn:Yn en hp)by(unfold Yn;now rewrite GlobEn).
assert(ScratchEn:Yb6 en Yc1 Yc0 YG)by(unfold Yb6;now rewrite GlobEn).
assert(ForestEn:Y6p en ws lo hi).
{ unfold Y6p,Yj7;rewrite MemEn,GlobEn;exact Forest. }
destruct(YgF5 en mid hp Me HeapEn Limit ScratchEn Before)as(HeapMid& (Lower&LimitMid) &Keep).
pose proof(f_equal fst Data:memory mid=memory caller)as Mem.
pose proof(f_equal snd Data:globals mid=globals caller)as Globals.
assert(Funded:YaK(w2n hp)(globals caller)).
{ rewrite<-Globals;exists(Yab hp(n2w 32));split;[exact HeapMid|lia]. }
pose proof(YgF8 en mid(strlit "ws")(or_introl eq_refl)(proj1 Me)Before)as Key.
pose proof(Yco8 en caller ws hp lo hi ForestEn HeapEn Funded ltac:(now rewrite<-Globals) (fun a A B=>eq_trans(eq_sym(f_equal(fun m=>m a)Mem))(Keep a ltac:(lia)B)))as Published.
destruct Published as(bound&kinds&live&child&World&Root&_& (Blocks&Graph&Values) &Sep&Live).
assert(found_ws=ws)by(rewrite World in Found;now injection Found);subst found_ws.
assert(root=child)by(rewrite Root in AtRoot;now injection AtRoot);subst root.
pose proof(f_equal(@memory _ _)EntryFrame:memory entry=memory caller)as EntryMem.
pose proof(f_equal(@globals _ _)EntryFrame:globals entry=globals caller)as EntryGlob.
pose proof(YgF8 en mid(strlit "mpt_nib_scratch")(or_intror eq_refl)(proj1 Me)Before)as Shift.
assert(NibEntry:FLOOKUP(globals entry)(strlit "mpt_nib_scratch")=Some(ValWord nib))by(rewrite EntryGlob,<-Globals,Shift,GlobEn;exact Nib).
assert(Fits:w2n nib+64<=dimword 64)by(pose proof(w2n_lt ws);lia).
assert(Apart:forall a,YgFt kinds live a ->w2n a+8<=w2n nib \/w2n nib+64<=w2n a).
{ intros a A;right;pose proof(YgGP bound(w2n ws+40)kinds live Blocks Sep a A);lia. }
apply(proj2(YgFu entry final kinds live child key nib lo hi present ptr len Code ltac:(now rewrite EntryMem)ltac:(now rewrite EntryMem)Live R K NibEntry Fits Apart Lookup Hit)).
Qed.
End QbTU.
Module QbTV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import alignment.
Import Qbc QaD QqD QZ QT QU Qi7 FirstDirectRows QQ Qd6 QJe QaNL QbFC QJ Qaj QanY QN Qat Qau SiteTracker Qae Qa8 Qar QayF QayJ Qad Qct.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma cache_transfer {F}(x y:state 64 F)hp ws item:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Yb0 x hp ws item ->Yb0 y hp ws item.
Proof.
intros E D B(Binding& (Domain&WordAt) &Size&Older&Ready).
pose proof(f_equal fst E)as Mm;pose proof(f_equal snd E)as Gg;cbn in Mm,Gg.
split;[rewrite Gg;exact Binding|split].
- split;[rewrite D;exact Domain|unfold Yl in*;rewrite Mm;exact WordAt].
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yf8 x y hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)Width eq_refl D B _).
intros b len a _ _;rewrite Mm;reflexivity.
Qed.
Lemma ws_slot_eval {F}(e:state 64 F)hp ws item:Yb0 e hp ws item ->eval e(panLang.Load One(Op asm.Add[Var Global(strlit "ws");panLang.Const(n2w 32)]))=Some(ValWord(Yq item)).
Proof.
intros(Binding& (Domain&WordAt) &_).
cbn. rewrite Binding. cbn.
assert(Z:(n2w 32+n2w 0)%w=(n2w 32:word 64))by(vm_compute;reflexivity). rewrite Z.
unfold Yl in WordAt. destruct(classical_dec _)as[_|No];[rewrite WordAt;reflexivity|exfalso;exact(No Domain)].
Qed.
Example trie_tables:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)) /\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)) /\ arithmetic_reader 8(strlit "htab_get")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.
  Local Lemma seq_child_cases {F} a b(u:state 64 F)q x:lchild(Seq a b)u q x ->(q=a/\x=u) \/(q=b/\evaluate(a,u)=(None,x)).
Proof. intros St;inversion St;subst;[left|right];split;auto. Qed.
Lemma dec_child {F} k sh ex q(s:state 64 F)r t:lchild(Dec k sh ex q)s r t ->r=q/\exists val,eval s ex=Some val/\t=set_var k val s.
Proof. intros St;inversion St;subst;split;[reflexivity|];eexists;split;[eassumption|reflexivity]. Qed.
Ltac bad_name H:=exfalso;first[discriminate H|(vm_compute in H;discriminate H)].
  Definition YgGR {F}(e t:state 64 F)(hp ws:word 64)(owns:word 64->N->Prop):=exists stop item',Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\Yb0 t stop ws item' /\ Yav owns item' /\forall b len a,owns b len ->YC b len a ->memory t a=memory e a.
Lemma YgGS {F}(e x y:state 64 F)hp ws owns:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YgGR e x hp ws owns ->YgGR e y hp ws owns.
Proof.
intros E D B(stop&it&P&S&C&A&K).
pose proof(f_equal fst E)as Mm;pose proof(f_equal snd E)as Gg;cbn in Mm,Gg.
exists stop,it;split;[unfold Yn in*;rewrite Gg;exact P|split;[exact S|split;[exact(cache_transfer x y stop ws it E D B C)|split;[exact A|]]]].
intros b len a O W;rewrite Mm;exact(K b len a O W).
Qed.
Theorem YgGT {F}(e t:state 64 F)root hp fp sp ws item owns v:mapped e ->Ya e(strlit "root")root ->Yb0 e hp ws item ->YaI e hp fp sp ->YbA hp fp sp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yca 32(YeMN ws owns)root ->evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->YgGR e t hp ws owns.
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec&Tset&Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(YdM0 _ _ _ _ e t _ Run ltac:(discriminate))as(val&u&Ev&_&Run1&Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as<-.
set(e1:=set_var(strlit "t")(ValWord(Yq item))e)in*.
destruct(Ydr2 _ _ _ _ _ e1 u v Run1)as(b1&ls1&rt1&mv&mid&last&En1&G1&Edge1&Tail1&Eu).
destruct(FirstDirectRows.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1&Gm1&Dm1&Bm1&Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Mn1:Yx n1=Yx e)by(unfold n1,Yx;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
assert(Base:YgGR e e hp ws owns).
{ exists hp,item;split;[exact(proj1 P)|split;[lia|split;[exact Cache|split;[exact Ap|intros;reflexivity]]]]. }
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(Ygp(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1&_&Bu1&_).
subst t u;apply(YgGS e e);[unfold Yx in*;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Base].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _|-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as<-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(Ydr2 _ _ _ _ _ n1 last v Tail1)as(b2&ls2&rt2&nv&mid2&last2&En2&G2&Edge2&Tail2&Elast).
destruct(Ydv n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)as(o2&Eb2&_&_);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in*.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaI e2 hp fp sp)by(unfold YaI in*;rewrite Ge2;exact P).
assert(Cache2:Yb0 e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YeM9 e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop&Pstop&Span&CacheM).
destruct(YfYV e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' &Pstop' &Al&_).
assert(Es:stop'=stop)by(unfold Yn in*;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
assert(Keep2:forall b len a,owns b len ->YC b len a ->memory mid2 a=memory e a).
{ intros b len a Ob Ca;destruct(Bound b len Ob)as(B88&_&Bh);unfold YC in Ca.
rewrite(YcR6 e2 mid2 hp fp sp nv a Me2 P2 O G2 ltac:(lia)).
- change(memory mid a=memory e a);rewrite Mm1;reflexivity.
- intro Bad;subst a.
assert(W24:w2n(n2w 0+n2w 24:word 64)=24)by(vm_compute;reflexivity).
rewrite W24 in Ca;lia. }
pose proof(YI _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in*end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaE _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3&Dc&Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3&ls3&rt3&v3&z3&En3&Run3&Eu3).
destruct(Ydv n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)as(ot&Eb3&Eot&Hot);subst b3.
destruct(Ydv n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)as(ok&_&Eok&Hok).
destruct(Ydv n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)as(ov&_&_&Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yq item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as<-;injection Eok as<-.
set(e3:=set_locals ls3(dec_clock n2))in*.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:Yb0 e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:Yn e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop)by(intros b len Ob;destruct(Bound b len Ob)as(X1&X2&X3);repeat split;lia).
destruct(YeMO e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)as(stop3&arrays&P3' &Al3&Span3&CacheZ&ApZ&KeepZ).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(Ygp(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YI _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1&_&Br1&_).
subst t u last u3.
apply(YgGS e z3);[unfold Yx in*;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|].
exists stop3,(YdP item arrays);split;[exact P3'|split;[lia|split;[exact CacheZ|split;[exact ApZ|]]]].
intros b len a Ob Ca;rewrite(KeepZ b len a Ob Ca);change(memory mid2 a=memory e a);exact(Keep2 b len a Ob Ca).
Qed.
  End QbTV.
Module QbTW.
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
Import QbO QU Qan Qcr QQ Qac QbTU QaWy QJ QN Qau Qar3 QbTS QbIB Qae Qar Qad Qct QbTV Qcw Qd6 QayJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem YgGU {F}(e t:state 64 F)root hp fp sp ws item(owns:word 64->N->Prop)v:mapped e ->Ya e(strlit "root")root ->Yb0 e hp ws item ->YaI e hp fp sp ->YbA hp fp sp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->88<=w2n root ->w2n root+32<=w2n ws ->evaluate(YwM,e)=(Some(panSem.Return v),t) ->YgGR e t hp ws owns.
Proof.
intros M R C A O Lim Low Sep Bounds L U Run.
set(X:=fun(b:word 64)len=>owns b len \/ (b=n2w 88/\len=w2n ws+40-88)).
pose proof C as(_&_&_&Before&Ready).
assert(Apart:Yav X item).
{ intros b len c k[I|(-> & ->)]Sg;[exact(Sep b len c k I Sg)|].
left;pose proof(proj1(Ydo e hp item c k Ready Sg));change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[I|(-> & ->)];[exact(Bounds b len I)|].
pose proof(proj2(Ydo e hp item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
  assert(Query:Yca 32(YeMN ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a(j&J& ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;right;split;reflexivity|].
unfold YC;rewrite(YoB root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod(w2n root+j)8 ltac:(discriminate));lia. }
destruct(YgGT e t root hp fp sp ws item X v M R C A O Lim Low Apart Valid Query Run)as(top&next&Ptr&Grow&Cache&Clear&Keep).
exists top,next;split;[exact Ptr|split;[exact Grow|split;[exact Cache|split]]].
- intros b len c k I;exact(Clear b len c k(or_introl I)).
- intros b len a I;exact(Keep b len a(or_introl I)).
Qed.
Theorem YgGV {F}(s cache:state 64 F)hp fp sp lo hi(ws:word 64)empty code_hash:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->hi<=w2n hp ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->YgGI s lo hi ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->reached Yy0 s YwM cache ->exists key,Ya cache(strlit "root")key/\88<=w2n key/\w2n key+32<=w2n ws.
Proof.
intros M Arena Order Bound Default Hash Witness Low High EmptyLow EmptyHigh Into.
destruct(Yffd s cache(proj1 M)Into)as(en&last&key&Frame&Run&Root).
pose proof(f_equal(@code _ _)Frame:code en=code s)as Code.
pose proof(f_equal(@memaddrs _ _)Frame:memaddrs en=memaddrs s)as Dom.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Globals.
assert(Map:mapped en)by(split;[rewrite Code;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
assert(Ar:YaI en hp fp sp)by(unfold YaI;now rewrite Globals).
assert(W:YgGI en lo hi).
{ intros u v present ptr len Fm Eval Hit.
exact(Witness u v present ptr len(eq_trans Fm Frame)Eval Hit). }
destruct(YgGJ en last hp fp sp lo hi empty code_hash(ValWord key)Map Ar Order Bound ltac:(now rewrite Globals)ltac:(now rewrite Globals)W Run)as(actual&Eq&Span).
injection Eq as<-.
exists key;split;[exact Root|destruct Span as[->|[A B]];lia].
Qed.
Theorem YgGW {F}(s e t:state 64 F)hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)v:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Yb6 s Yc1 Yc0 YG ->Y6p s ws lo hi ->w2n YG<=w2n ws ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->w2n ws<=w2n hp ->88<=w2n empty ->w2n empty+32<=w2n ws ->reached Yy0 s YwM e ->YZ e ->(exists h,Yn e h/\w2n hp<=w2n h/\Yb0 e h ws item) ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(YwM,e)=(Some(panSem.Return v),t) ->YgGR e t hp ws owns.
Proof.
intros M A O Layout Forest Floor Nib Room Default Hash Lo Hi Ws EL EH Into(h&f&p&Ar&Ord) (h' &P&Span&C)Sep Bounds Run.
unfold Yn in P;rewrite(proj1 Ar)in P;injection P as<-.
pose proof(YgGQ s hp ws nib lo hi M(proj1 A) (proj1(proj2 O))Layout Forest Floor Nib Room)as Leaf.
destruct(YgGV s e hp fp sp lo hi ws empty code_hash M A O ltac:(lia)Default Hash Leaf Lo Hi EL EH Into)as(root&R&L&U).
assert(Low:sourceBase<=w2n ws)by(change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
assert(Valid:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h)by(intros b len I;destruct(Bounds b len I)as(Lb&Sz&HiB);lia).
destruct(YgGU e t root h f p ws item owns v(path_mapped _ _ _ _ M Into)R C Ar Ord(proj1(proj2 Ord))Low Sep Valid L U Run)as(top&next&Ptr&Grow&Ready).
exists top,next;split;[exact Ptr|split;[lia|exact Ready]].
Qed.
End QbTW.
Module QbTX.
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
Import QbO QbN8 QbTG QbTW QT Qaw Qan Qah Qcr QQ Qac Qai Qci QaWy Qgv QJ QbX Qab QY QN Qau QG Qar3 QayL Qb3n QbIB Qae Qar Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgGX {F} root(start:state 64 F)q u v t w z:reached root start q u ->evaluate(root,start)=(Some(panSem.Return v),t) ->evaluate(q,u)=(Some(panSem.Return w),z) ->clock t<=clock z.
Proof.
intros Path Run Child.
assert(B:clock(snd(evaluate(root,start)))<=clock(snd(evaluate(q,u)))).
{ clear -Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|exact(YFl _ _ _ _ H)]]. }
rewrite Run,Child in B;exact B.
Qed.
Theorem YgGY input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yy0 s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->Yb0 s hp ws item ->YaI s hp fp sp ->YbA hp fp sp ->Yb6 s Yc1 Yc0 YG ->Y6p s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall u last top next,reached Yy0 s YWo u ->Yn u top ->w2n top<=w2n Yy ->Yb0 u top ws next ->evaluate(YWo,u)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists h,Yn last h/\Yb0 last h ws next) ->evaluate(Yy0,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\Yb0 t top ws next/\Yav owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Tail Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgEz s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yn x hp)by(change(Yn(Yj x)hp);rewrite Frame;exact(proj1 A)).
destruct(YeoU input ctxt s0 k sys x z lower hp hp ws item v D Sys(reached_trans _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(YxI s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(YgGX _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yn(Yj t)h);rewrite Done;exact Hz|exact(conj(YxI z t h ws item Done Cz)Sep)].
- assert(Ae:YZ e).
{ refine(Yli YffR start e YwM lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M(Yac _ _ _ D)U P _(reached_trans _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(YgGX _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Ydo s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yn e h)by(change(Yn(Yj e)h);rewrite Entry;exact Hz).
destruct(YgGW s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest(proj1 Work)Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(YxI z e h ws item Entry Cz))))Sep Bounds Call)as(top&next&Hy&Grow&Cy&Away&_).
assert(Hu:Yn u top)by(change(Yn(Yj u)top);rewrite Next;exact Hy).
destruct(Tail u last top next Site Hu(proj2 Grow)(YxI y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(YgGX _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yn(Yj t)fin);rewrite Exit;exact Hf|exact(conj(YxI last t fin ws next Exit Cf)Away)].
Qed.
End QbTX.
Module QbTY.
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
Import QT QN QJ Qaf Qaq Qav QcC QDl Qad QF8 QaY Qan Qae QG QhQ QY QQ QU QaP QbP QasD QbTG Qe8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QGn Qagh Qea Qdr Qc7.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qas4 QE2 QasC QasA QasB QDl Qav Qe9 QaPJ Qax QbF Qdo.
Lemma YgGZ {F} (start:state 64 F)root(wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=Ycv6 name n seq in YqB mark seq ->YqB seqmark bind ->excludes_site(Yip mark(Yjw mark))(fun _=>true)root=true ->excludes_site(Yip seqmark(Yjw seqmark))(fun _=>true)root=true ->mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaF allocmark Qc7.writer_family)(functions guestAst)=true) ->code start=Yi ->reached QG.entry_call start root wrapper ->YD7 root=true ->tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yi ->Ykf(Ylf floor)wrapper ->reached root wrapper call caller ->exists dst,Ya caller name dst/\floor<=w2n dst/\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(QaPJ.scoped_sole_parent root mark seq start wrapper caller call Parent S1 S2 Ex Off At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(QaPJ.scoped_sole_parent root seqmark bind start wrapper mid seq Grand S1 S2 Gex Goff Visit Ghit)as(en&Alloc&Step).
destruct(YpP allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YJ _ _ C _ _ Alloc)as Ce.
unfold bind,Ycv6 in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yez in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdX st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yn en dst)in Old;unfold Yn in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Example trie_floor:YD7 YWo=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgGa {F}(start suffix u t:state 64 F)cap a rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YWo suffix ->Yn suffix cap ->w2n cap<=w2n Yy ->w2n a+8<=w2n cap ->w2n YG<=w2n a ->reached YWo suffix hash_body u ->evaluate(hash_body,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Proof.
intros M B Root H Hi Old Low At Run;pose proof(YJ _ _(proj1 M)_ _ Root)as C.
assert(Floor:Ykf(Ylf(w2n cap))suffix)by(exists cap;split;[exact H|lia]).
destruct sponge_entry_checks as(Decl&Parents&Mark).
destruct(Ygi YdIo(fun _=>false)YdIp Decl Parents YWo suffix u hash_body C eq_refl eq_refl At Mark)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
pose proof(YJ _ _ C _ _ Visit)as Cc.
destruct(Ye4v YWo suffix caller site args C eq_refl Visit Here)as[Hsh|Hsh].
- apply YdUK in Hsh;subst site;cbn[YN]in Here;destruct Here as[_<-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst/\w2n cap<=w2n dst/\w2n dst+32<=w2n Yy).
{ apply(YgGZ start YWo suffix caller(w2n cap)YLz hash_tail(strlit "h")32 hash_site Ybpl Ybpm);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|exact(proj1 M)|exact Root|exact trie_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst&D&New&Top).
exact(Ye50 caller t(strlit "addr")20 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(Ybpr start caller YLz M B eq_refl All)Enter Run).
- apply Ye4x in Hsh;subst site;cbn[YN]in Here;destruct Here as[_<-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst/\w2n cap<=w2n dst/\w2n dst+32<=w2n Yy).
{ apply(YgGZ start YWo suffix caller(w2n cap)Ye4g Ye4h(strlit "h")32 Ye4i Ye4k Ye4l);first[exact(proj1 storage_hash_sources)|exact(proj1(proj2 storage_hash_sources))|exact(proj2(proj2 storage_hash_sources))|exact(proj1 M)|exact Root|exact trie_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst&D&New&Top).
exact(Ye50 caller t(strlit "key")32 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(Ye4z start caller Ye4g M B eq_refl All)Enter Run).
Qed.
End QbTY.
Module QbTZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaeX QbTY QbTG QT Qag Qan QaP QQ QcY Qai Qaf Qgv QJ QY Qks QN QG Qas8 Qae Qad Qjb Qeg.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=YWo.
Definition YgGb(f:funname):=existsb(fun k=>bool_decide(f=k)) (map strlit["trie_lookup";"keccak256";"rlp_validate_items"]).
Local Example suffix_keeps_nibble:keeps_key YaG Ytq body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgGc {F}(start s t:state 64 F)rv nib cap a lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yn s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n YG<=w2n a ->w2n nib+64<=w2n a ->w2n a+8<=w2n cap ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros M Base Root U P H Hi Nib Floor Low End Run Cut.
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
refine(YdJ4 body s(Yja a(memory s a))YgGb 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite<-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(Yxf _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold YgGb in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(Ye4r en z nib a val(YJ _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(YgGa start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye4q start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End QbTZ.
Module QbTa.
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
Import QbO QbTX QbTG QbTZ QT Qag Qaw Qan Qah Qno Qcr QQ Qac Qai QaWy QJ QbX Qcv QY QN Qat Qau QG Qar3 QayL QbIB Qae Qar Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition reader_member f:=existsb(fun k=>bool_decide(f=k))YdzY.
Local Example ws_frame:forallb(Qag.entry_ok(strlit "ws")reader_member)(functions guestAst)=true/\ keeps_key(strlit "ws")reader_member YWo=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YgGd input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YWo s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->Yn s hp ->w2n hp<=w2n Yy ->Yb0 s hp ws item ->evaluate(YWo,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists h,Yn t h/\Yb0 t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(Yh2 YWo s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[exact Ptr|].
refine(YeMR s t hp top ws item C Grow Dom Byte(Yap _ _(proj1 ws_frame)(YWo,s)Code(proj2 ws_frame)_ _ Run)_).
intros b n a Region Cell.
destruct Work as(Floor&_&_&nib&K&Low).
pose proof(Yka input ctxt s0 k sys YWo s D Sys At)as Eq.
destruct C as(_&_&_&End&Ready).
assert(Range:w2n ws<=w2n a/\w2n a+8<=w2n hp).
{ unfold YC in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(Ydo s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia.
- destruct(Ydo s hp item b n Ready Seg);lia. }
exact(YgGc start s t ret nib hp a lower M(Yac _ _ _ D)Root U P H Limit(eq_trans Eq K)ltac:(lia)ltac:(lia) (proj2 Range)Run Time).
Qed.
Theorem YgGe input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yy0 s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->Yb0 s hp ws item ->YaI s hp fp sp ->YbA hp fp sp ->Yb6 s Yc1 Yc0 YG ->Y6p s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Yy0,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\Yb0 t top ws next/\Yav owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
refine(YgGY input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item owns ret D Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds _ Run Time).
intros u last top next Site Hu Lim Cu Body Cut.
exact(YgGd input ctxt s0 k sys u last lower top ws next ret D Sys(reached_trans _ _ _ _ _ _ At Site)U P Work Hu Lim Cu Body Cut).
Qed.
End QbTa.
Module QbTb.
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
Import QbTX QbTa QT Qan Qah Qno Qcr QQ Qac Qai QaWy Q6U QJ QbX Qab QanY QY QN Qau QG QayL QbIB Qae Qar Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YgGf {F}(s:state 64 F)ws:=YZ s/\ Yb6 s Yc1 Yc0 YG/\ exists lo hi empty code_hash,Y6p s ws lo hi/\ FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) /\ FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) /\ 88<=lo/\hi<=w2n ws/\88<=w2n empty/\w2n empty+32<=w2n ws.
Theorem YgGg input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->Yn s hp ->Yb0 s hp ws item ->YgGf s ws ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\Yb0 t top ws next/\Yav owns next.
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Sep Bounds Run Time.
unfold Yn in H.
assert(Same:h=hp)by(unfold YaI in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(Yka input ctxt s0 k sys Ycu s D Sys At)as Eq.
destruct(Ydr2 _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yy0,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycu s Yy0 e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(YgGX _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y6p e ws lo hi).
{ apply(Yco8 s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(YgGe input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys(reached_trans _ _ _ _ _ _ At Path)U P Work(YxI s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yj t=Yj z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yn(Yj t)top);rewrite Frame;exact Ptr|exact(conj(YxI z t top ws next Frame Ready)Away)].
Qed.
End QbTb.
Module QbTc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbO QoA Qhc QbOH QbTb QZ QT Qno Qai QoN Q6U QJ QbX QN Qat Qau QG QbO9 Qb9d Qae Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SourceSemantics.
Theorem YgGh input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret pl bs msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->Yn s hp ->Yb0 s hp ws item ->w2n hp<=w2n Yy ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->Ych s ws bs ->Ylc pl bs msg item ->YgGf s ws ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ych t ws bs/\ exists top next,Yn t top/\Yb0 t top ws next/\ Yav owns next/\Ylc pl bs msg next.
Proof.
intros D start main Sys At U P Work H Cache Limit PL BM MH(lo&hi&Min&Placed)Locations Reader Away Bounds Run Time.
pose proof Work as(Sponge&_&_&nib&K&Floor).
assert(Low:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
pose proof Cache as(_& (_&Slot) &_&Span&Ready).
pose proof(proj2(Ydo s hp item(Yq item)88 Ready(or_introl(conj eq_refl eq_refl))))as Space.
set(hold:=fun b len=>owns b len \/ (b=ws/\len=w2n(Yq item)-w2n ws) \/ (b=bs/\len=w2n msg+176-w2n bs)).
assert(Sep:Yav hold item).
{ intros b len c width[Own|[(-> & ->)|(-> & ->)]]Seg.
- exact(Away b len c width Own Seg).
- left;pose proof(Yt3 s hp item Ready c width Seg);lia.
- destruct(Locations c width Seg);unfold YU;lia. }
assert(Range:forall b len,hold b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Own|[(-> & ->)|(-> & ->)]];[exact(Bounds b len Own)|lia|].
pose proof(Locations(Yq item)88(or_introl(conj eq_refl eq_refl))).
destruct Placed as(tab&_&_&_&_&Ptr&Gap&_).
unfold Yl in Slot;rewrite Slot in Ptr;injection Ptr as<-;lia. }
split.
- exists lo,hi;split;[exact Min|].
apply(YrK s t ws bs lo hi _ Placed Slot Span).
pose proof(Yka input ctxt s0 k sys Ycu s D Sys At)as Eq.
pose proof(YDQ input ctxt s0 k sys s hp ws item lower hold D Sys At U P H Limit Work Cache Sep ltac:(rewrite Run;exact Time))as Sites.
intros a L B.
refine(Yf3Y input ctxt s0 k sys s t ret nib hp a lower hold D Sys At U P H Limit(eq_trans Eq K)ltac:(lia)ltac:(lia)_ Sites Run Time).
exists ws,(w2n(Yq item)-w2n ws).
split;[right;left;auto|split;[unfold YC;lia|apply Range;right;left;auto]].
- destruct(YgGg input ctxt s0 k sys s t lower hp ws item hold ret D Sys At U P Work H Cache Reader Sep Range Run Time)as(stop&next&Ptr&New&Apart).
exists stop,next;split;[exact Ptr|split;[exact New|split]].
+intros b len c width Own;exact(Apart b len c width(or_introl Own)).
+intros c width S.
specialize(Apart bs(w2n msg+176-w2n bs)c width(or_intror(or_intror(conj eq_refl eq_refl)))S).
pose proof New as(_&_&_&Gap&Next).
pose proof(Yt3 t stop _ Next c width S);unfold YU in Apart;lia.
Qed.
End QbTc.
Module QbTd.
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
Import QbTE QbTF Qjo QzT QbNw Qb9e Qas QT Qv8 Qan Qvx Qah QaE QQ QcY Qac Qai Q6U QJ Qcv QY QN Qau QG Qb9d QasH Qae Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgGi input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf3Z s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n pl ->YFT s X ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first -> (exists top next,Yn t top/\Yb0 t top ws next/\ Yav(YgEv s bs pl rows n bo arr tx log builder msg fence first L kb)next) ->exists next,YbS t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhi bs pl bo tx log msg fence L next.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time C(top&next&Ptr&Ready&Apart).
destruct(Yf3a input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time)as(_&Rt).
pose proof Rs as(_& (_&_&_&_&_& (hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&Bs&Ts&_) &_&Ext&_) &_).
pose proof Rt as(_& (_&_&_&_&_& (hq&o&f&w&Hq&Aq&_&_&_&_&_&_&Bt&Tt&_) &_) &_).
pose proof(Ydf t top hq Ptr Hq)as E;subst hq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(Yh2 Ycu s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&P&Span).
pose proof(Ydf t top q Ptr P)as Eq;subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YgEx s t bs pl rows n bo arr tx log builder msg fence first L kb ws item hp C Ext H ltac:(intros z Z;rewrite(Ydf t top z Ptr Z);exact Aq) (eq_trans Bt(eq_sym Bs)) (eq_trans Tt(eq_sym Ts))D Byte).
exists top,next;split;[exact Ptr|split;[exact Span|split;[exact Ready|split;[exact Apart|]]]].
intros b len a Part W.
destruct(YgEu head s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp Gs Rs H Sponge PL BL After O BA b len Part)as(Lb&Sz&Hi&Above).
pose proof(Above a W).
apply(Yf3Y input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time].
Qed.
End QbTd.
Module QbTe.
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
Import QT QN Qae Qad Qcr QaD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa2.
Import QaKS ProtectedGlobal Qc7.
Import QcY.
Theorem YgGj {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists hash nib,FLOOKUP(globals t)(strlit "empty_trie_root")=Some(ValWord hp) /\ FLOOKUP(globals t)(strlit "empty_code_hash")=Some(ValWord hash) /\FLOOKUP(globals t)YaG=Some(ValWord nib) /\ w2n hp+32<=w2n hash/\w2n hash+32<=w2n nib.
Proof.
intros C H Hi E;change(evaluate(allocation_prefix YcTP(Seq(Ymg YaG 64)YcTQ),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE(Ymg(strlit "empty_trie_root")32)_ s t ret eq_refl E)as(a&R&Tail).
destruct(Ytr s a _ 32 hp C H Hi eq_refl R)as(Aft&AHi&_&Ga).
set(hash:=Yab hp(n2w 32))in*.
assert(Ha:Yn a hash)by(unfold Yn;rewrite Ga,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ R)C)as Ca.
destruct(YaE(Ymg(strlit "empty_code_hash")32)_ a t ret eq_refl Tail)as(b&S&Rest).
destruct(Ytr a b _ 32 hash Ca Ha AHi eq_refl S)as(Bft&BHi&_&Gb).
set(nib:=Yab hash(n2w 32))in*.
assert(Hb:Yn b nib)by(unfold Yn;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ S)Ca)as Cb.
destruct(YaE(Ymg YaG 64)YcTQ b t ret eq_refl Rest)as(c&Nib&After).
destruct(Ytr b c _ 64 nib Cb Hb BHi eq_refl Nib)as(_&CHi&_&Gc).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Nib)Cb)as Cc.
set(cnext:=Yab nib(n2w 64))in*.
assert(Hc:Yn c cnext)by(unfold Yn;rewrite Gc,!FLOOKUP_UPDATE;reflexivity).
destruct(YaE YcFF _ c t ret eq_refl After)as(d&Alloc&Tail2).
destruct(Ytr c d _ 40 cnext Cc Hc CHi eq_refl Alloc)as(_&DHi&_&Gd).
set(dnext:=Yab cnext(n2w 40))in*.
assert(Hd:Yn d dnext)by(unfold Yn;rewrite Gd,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cc)as CodeAfterAllocation.
destruct(YaE YcFG YcFE d t ret eq_refl Tail2)as(z&Key&Finish).
destruct(Ytr d z _ 16 dnext CodeAfterAllocation Hd DHi eq_refl Key)as(_&_&_&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)CodeAfterAllocation)as Cz.
assert(Keep:forall k,call_global_check k(preserves_key k 6)YcFE=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k K;exact(YbN k _(YbK k 6)YcFE K z t _ Cz Finish). }
exists hash,nib;repeat split;try assumption;rewrite Keep by(vm_compute;reflexivity);rewrite Gz,Gd,Gc,Gb,Ga,!FLOOKUP_UPDATE;reflexivity.
Qed.
End QbTe.
Module QbTf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import Qbr QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qar QvB Qav Qbp QlY QlJ QG QkC Qbv.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qx6.
Import Parameters.
Import Qav QY.
Import alignment.
Import QlY Qak Qcb Qc7 Qar QQ Qag Qav Qbp.
Local Opaque guestAst Yi Ybe.
  Import SourceSemantics.
Import Qvj Qd1 Qa8 Qau QbTe Qks QcY Qar Qag.
Local Example root_prefix_exclusions:forallb(YaF Yim YHP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YgGk {F} a b(s dest:state 64 F)p:code s=Yi ->Yim(Seq a b)=false ->excludes_site Yim YHP a=true ->Yim p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ root_prefix_exclusions _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Local Example roots_after_mpt:forallb(fun k=>forallb(Qag.entry_ok k Ytq)(functions guestAst) &&keeps_key k Ytq YF2) [strlit "empty_trie_root";strlit "empty_code_hash";YaG]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgGl {F}(s u:state 64 F)p q t:mapped s ->base_addr s=n2w sourceBase ->Yim p=true ->reached QG.entry_call s p u ->reached p u q t ->exists root hash nib,FLOOKUP(globals t)(strlit "empty_trie_root")=Some(ValWord root) /\ FLOOKUP(globals t)(strlit "empty_code_hash")=Some(ValWord hash) /\FLOOKUP(globals t)YaG=Some(ValWord nib) /\ sourceBase<=w2n root/\w2n root+32<=w2n nib.
Proof.
intros M Base Mark Path Desc;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q0&t0&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YdIs YgB _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdIs Ynl _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdIs YnR _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
destruct(YgGk mpt_ssz_start _ c u p(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(YI _ _ _ _ Mem M)as Ma.
pose proof(YI _ _ _ _ Sha Ma)as Mb.
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
pose proof(YI _ _ _ _ Ssz Mc)as Md.
destruct(YgGk YD5 _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall p(x y:state 64 F),arena_check YAd p=true ->mapped x ->YZ x ->evaluate(p,x)=(None,y) ->YZ y).
{ intros a0 x y Safe Map A Run;exact(Yv0 _ YJO a0 Safe x y None Map A Run Logic.I). }
pose proof(Yy4 entry a M Base Mem)as Aa.
pose proof(Arenas Ynl a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnR b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac Ssz)as(hp&fp&sp& (Ptr&_) &Low&Hi&_).
pose proof(reached_trans _ _ _ _ _ _ T5 Desc)as Runtime.
assert(Keep:forall k,List.In k[strlit "empty_trie_root";strlit "empty_code_hash";YaG] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
{ intros k InK;pose proof roots_after_mpt as R;rewrite List.forallb_forall in R.
apply R,Bool.andb_true_iff in InK as(Closed&Safe).
exact(proj2(Yai _ _ Closed _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))Safe Runtime)). }
destruct(YbM _ _ _ _ _ Mpt Logic.I)as(vs1&pc1&locals1&sh1&val1&z1&Args1&Look1&Run1&Other1&Eq1).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look1)as BodyEq.
rewrite BodyEq in Run1.
destruct(YgGj(set_locals locals1(dec_clock d))z1 hp val1(proj1 Md)Ptr Hi Run1)as(hash&nib&R&H&N&E1&E2).
assert(GlobalEq:globals e=globals z1).
{ rewrite Eq1;reflexivity. }
exists hp,hash,nib;split.
- rewrite(Keep(strlit "empty_trie_root") (or_introl eq_refl)),GlobalEq;exact R.
- split.
+rewrite(Keep(strlit "empty_code_hash") (or_intror(or_introl eq_refl))),GlobalEq;exact H.
+split.
*rewrite(Keep YaG(or_intror(or_intror(or_introl eq_refl)))),GlobalEq;exact N.
*split;[exact Low|lia].
Qed.
End QbTf.
Module Q6j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ QT QN QG Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgy ProtectedGlobal QsJ QaRa.
Local Abbreviation sys:=(Yh guestFn_process_checked_system_transaction).
Import QgF Qcb Qbg QaW.
Definition YgGm f:=negb(existsb(fun k=>bool_decide(k=f)) [strlit "process_checked_system_transaction";strlit "process_unchecked_system_transaction";strlit "process_general_purpose_requests"]).
Example output_before_system_check:forallb(cut_entry Yim YIR YgGm)(functions guestAst)=true/\ Yfu Yim YIR YgGm QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YUX {F}(start s:state 64 F)p:code start=Yi ->YIR p=true ->Yim p=false ->reached QG.entry_call start p s ->exists out,reached QG.entry_call start Yas out/\reached Yas out p s.
Proof.
intros C Target NotCut At;destruct output_before_system_check as(Closed&Allowed).
assert(Fails:Yfu Yim YIR YgGm p=false).
{ destruct p;cbn[Yfu]in*;try rewrite NotCut;try rewrite Target;reflexivity. }
destruct(Yfz _ _ _ Closed _ _ _ _ C Allowed Fails At)as(q&out&Mark&Root&Tail).
pose proof(Yc3 Yim _ _ _ _ C Root Mark)as Member.
destruct block_output_dominates_messages as(_&_&_&Unique&_).
rewrite Unique in Member;destruct Member as[<-|[]];exists out;auto.
Qed.
End Q6j.
Module QbTg.
Import Qaw.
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
Import QT Qah Qno QQ Qai Q6U QJ QbX Qab QY QN Qau QG QbTb QbTf QahT Q6j Qcb Qci Qav QiP QfT QaX0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YgGn(p:prog 64):=match p with|DecCall _ _ name _ _=>bool_decide(name=strlit "ws_get_storage") |_=>false end.
Local Example YgB9:forallb(YaF YgGn YmW)(functions guestAst)=true/\ forallb(YaF YgGn YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YgGo input ctxt s0 k sys s lower ws bs lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->lower<=clock s ->88<=lo ->Ysk s ws bs lo hi ->YgGf s ws.
Proof.
intros D start main Sys At U P Work Time Lo Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(YUX start sys main(proj1 M)eq_refl eq_refl Sys)as(out&Init&Before).
pose proof(reached_trans _ _ _ _ _ _ Before At)as Path.
split.
- refine(Yli YgGn start s Ycu lower(proj1 YgB9)(proj2 YgB9)eq_refl eq_refl _ _ _ M Base U P _(reached_trans _ _ _ _ _ _ Sys At)Time).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
+vm_compute;reflexivity.
- split;[exact(YdXU start out s Yas Ycu M Base eq_refl Init Path)|].
destruct(YgGl start out Yas Ycu s M Base eq_refl Init Path)as(root&hash&nib&T&H&K&Low&End).
destruct Work as(_&_&_&n&Kn&Fit).
pose proof(eq_trans(eq_sym K)(eq_trans(Yka input ctxt s0 k sys Ycu s D Sys At)Kn))as E;injection E as<-.
exists lo,hi,root,hash;split;[exact(YcoB s ws bs lo hi Forest)|].
split;[exact T|split;[exact H|]].
destruct Forest as(_&_&_&High);unfold sourceBase in Low;lia.
Qed.
End QbTg.
Module QbTh.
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
Import QbTE QbTF QbTc QbTd Qjo QbOI Qhc QzT QbOH QbNw Qb9e QbTg Qf7 QaX0 Qas QT Qb0o Qan Qvx QaE QcY Qai Q6U QJ QbX QN QG Qay QbO9 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QbTb.
  Definition cache_carry(hp:word 64)item next:Prop:=forall X:word 64->N->Prop,Yav X item -> (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yav X next.
Theorem YgGp input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf3Z s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n(YD bs)+64<=w2n log ->88<=w2n kb ->w2n kb+32<=w2n pl ->Ya6 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Ylc pl bs msg item ->YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence L item ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ych t ws bs/\ exists next,YbS t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhi bs pl bo tx log msg fence L next/\Ylc pl bs msg next/\ forall h,Yn s h ->cache_carry h item next.
Proof.
intros D start builder G R X Sys At U P Gs Rs PL BL After O BA Low Sponge Nib Bound KeyGap K88 Kpl Work PW Placed Loc C Sep Run Time.
pose proof(proj1 C)as(hp&H&_&Limit&_&Ready).
pose proof Rs as(_& (_&_&_&_&_& (q&_&_&_&Hq&_&_&BT&TF&FM&MF&FH&Bs&_) &_) &_).
unfold Yn in Hq;rewrite H in Hq;injection Hq as<-.
pose proof Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
assert(Block:QaX0.Ysk s ws bs beg last).
{ refine(YfyJ s s ws bs beg last bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
pose proof(YgGo input ctxt s0 k sys s lower ws bs beg last D Sys At U P Work(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run))Min Block)as Reader.
set(owns:=YgEv s bs pl rows n bo arr tx log builder msg fence first L kb).
assert(Fit:forall base len,owns base len ->88<=w2n base/\24<=len/\w2n base+len<=w2n hp).
{ intros base len[I|[(-> & ->)|(-> & ->)]].
- destruct(YgEu head s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp Gs Rs H Sponge PL BL After O BA base len I)as(Lb&Sz&Hi&_);auto.
- pose proof(Qf7.YlH bs ltac:(pose proof(w2n_lt hp);lia));lia.
- lia. }
destruct(YgGh input ctxt s0 k sys s t lower hp ws item owns ret pl bs msg D Sys At U P Work H Ready Limit PW ltac:(lia)ltac:(lia)Placed Loc Reader(YgEw s bs pl rows n bo arr tx log builder msg fence first L kb ws item C Sep)Fit Run Time)as(Pt&top&next&Ptr&New&Apart&Locations).
pose proof(YDQ input ctxt s0 k sys s hp ws item lower X D Sys At U P H Limit Work Ready(Yfww s bs pl rows n bo arr tx log builder msg fence first L ws item kb C Sep)ltac:(rewrite Run;exact Time))as Sites.
destruct(YgGi input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret ws item kb D Sys At U P Gs Rs PL BL After O BA Low Sponge Nib Bound Sites Run Time C(ex_intro _ top(ex_intro _ next(conj Ptr(conj New Apart)))))as(row&Ct&Gap).
pose proof(proj1 Ct)as(h&_&_&_&_&_& (_&A) &_&_&R1).
pose proof New as(_& (_&B) &_&_&R2).
rewrite A in B;injection B as Same.
assert(row=next)by(rewrite<-(Yebw t h row R1),<-(Yebw t top next R2),Same;reflexivity).
subst row;split;[exact Pt|exists next;split;[exact Ct|split;[exact Gap|split;[exact Locations|]]]].
intros h0 P0 X0 Away Bounds.
unfold Yn in P0;rewrite H in P0;injection P0 as<-.
destruct(YgGg input ctxt s0 k sys s t lower hp ws item X0 ret D Sys At U P Work H Ready Reader Away Bounds Run Time)as(stop0&row0&_& (_& (_&Name) &_&_&R0) &Keep).
pose proof New as(_& (_&SlotNext) &_). rewrite SlotNext in Name;injection Name as Same0.
assert(row0=next)by(rewrite<-(Yebw t stop0 row0 R0),<-(Yebw t top next R2),<-Same0;reflexivity).
now subst row0.
Qed.
End QbTh.
Module Qyu.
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
Import QEg Qjo QoA Qhc QbTD QzT QbTh Qui QbOH QFj QbNx QbNw QbNz Qas QZ QT QU Qan Qvx QaE Qno QQ Qa9 QtS Qb9j Qac Qai Q6U Qgv QJ QbX Qab QY QN QG Qay Qd3 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Lemma Yhn {F}(s t:state 64 F)ws bs item kb pl rows n bo arr tx log builder msg fence first:YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych s ws bs -> (forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->Ych t ws bs.
Proof.
intros C(l&h&Min&P)Keep.
pose proof(proj1 C)as(hp&_&_&_&_&_& (_&Slot) &_&Span&_).
pose proof P as(tab&b&k&v&c&S&Fit&_).
unfold QZ.Yl in Slot.
rewrite S in Slot;injection Slot as Eq.
exists l,h;split;[exact Min|].
apply(YrK s t ws bs l h tab P S);[now rewrite Eq|].
intros a L U;apply Keep;lia.
Qed.
Lemma YoP {F}(s t:state 64 F)ws bs:Yj t=Yj s ->Ych s ws bs ->Ych t ws bs.
Proof.
intros E H;change(Ych(Yj t)ws bs);rewrite E;exact H.
Qed.
Theorem YgGq input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yfn c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->Ych c ws bs ->Ylc pl bs msg item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ych t ws bs/\exists next,YbS t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhi bs pl bo tx log msg fence items next/\Ylc pl bs msg next/\ forall base:word 64,(forall x,reached original c Ycu x ->exists h,Yn x h/\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- split;[exact(YoP c t ws bs Frame Placed)|].
exists item;exact(conj(YcT c t ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cache)(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Yfwy head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YiX c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(Yfx4 mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (YiX c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory c ptr).
{ intros ptr L H;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked), (Slab ptr L H).
rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c);reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
pose proof(Yhn c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Keep a ltac:(lia)H))as Pb.
destruct(YgGp input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (NibOrder nib Nib)Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd&next&Cn&Sn&Locations&Carry).
split;[exact(YoP done_ t ws bs Exit Pd)|].
exists next;split;[exact(YcT done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Cn)|split;[exact Sn|split;[exact Locations|]]].
intros base Reach X Clear Fit.
destruct(Reach before AtWitness)as(top&Pt&Growth).
apply(Carry top Pt X Clear);intros b z U0;specialize(Fit b z U0);lia.
Qed.
End Qyu.
Module QeQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qa4 QaR QaH Qbq.
Open Scope N_scope.
Import Qa3 FrameIterationWork Qem BBCopy Qab.
Local Opaque evaluate guestAst.
Import Qep.
Definition Yrc {F}(head:state 64 F)cut:Prop:=forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Yln x.
  End QeQ.
Module QbTi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QeO Qas QT QaF FrameIterationWork Qcm Qos QQ QaH Qb6 Qbd QJ QaV Qab QY QN QG QbHi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbq QaR Qa4.
Lemma YgGr {F}(start sys head x:state 64 F)lower:let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz x ->lower<=clock(snd(evaluate(main,sys))) ->exists pre,Qbq.driver_prefix head pre/\Yan Yar pre=true/\ lower<clock pre/\Yj x=Yj pre.
Proof.
intros main M Root Path At Time.
destruct(Yfdu start sys head x(proj1 M)Root Path At)as(pre&Prefix&On&Eq).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head pre Prefix))as Visit.
destruct(Yfe pre On)as(w&G&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))as Iter.
assert(Cut:lower<clock pre).
{ pose proof(YaP _ _ _ _ Iter)as End.
destruct(evaluate(YR,dec_clock pre))as[r last]eqn:Run.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock pre-1)in Le.
change(lower<=clock(snd(evaluate(main,sys))))in Time.
change(clock(snd(evaluate(main,sys)))<=clock last)in End;lia. }
exists pre;exact(conj Prefix(conj On(conj Cut Eq))).
Qed.
Import Qgx.
Import ListNotations.
Definition YgGs:list N:= [49;59;60;63;71;84;85;160;161;162;163;164;240;241;242;244;245;250;255].
Lemma YgGt {F}(x:state 64 F)v:v<>93 ->YgE4 x v ->(forall op,~YgB5 x op) ->List.In v YgGs.
Proof.
intros No[W|(_&Bad)]Safe;[|exfalso;exact(Safe _ Bad)].
assert(Check:forallb(fun n=>existsb(N.eqb n)(93::YgGs))YfS=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Check v W)as I.
apply existsb_exists in I as(n&In&E);apply N.eqb_eq in E;subst n.
destruct In as[Eq|In];[congruence|exact In].
Qed.
End QbTi.
Module QbTj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qnd QeQ Qep QT Qky QdU QaF Qa4 QbN QbE Qcm QQ QaH Qbz Qbd Qai Qci QJ Qab QeC QY QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qbq QaR.
  Definition Yvk(start head a:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=exists cut pre,lower<=cut/\Qbq.driver_prefix head pre/\Yan Yar pre=true/\ cut<clock pre/\Yj a=Yj(dec_clock pre) /\ YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut/\ Yrc head cut.
Theorem YYz start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz a ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head a lower bs pl rows n bo arr tx log buf address msg fence first lo ->YZ a/\Yer a/\ exists root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) /\xinv ev rec tail l a/\ Ycx a bs tx msg fence first((ev,rec)::tail) /\Yae a ev.
Proof.
intros main M Base U P Sys Path At Time(cut&pre&Le&Prefix&On&Strict&Frame&Before&Past).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct(Before pre Prefix On ltac:(lia))as(((Full&C) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buffer&_) &_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0 pre a pre root stack ev rec tail l bs tx msg fence first N Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head pre Prefix))as Visit.
pose proof(Ymi start pre Yb8 lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:Yae a ev)by(change(Yae(Yj a)ev);rewrite Frame;exact Buffer).
assert(Aa:YZ a)by(change(YZ(Yj a));rewrite Frame;exact Arena).
pose proof(proj1(YrF pre a(Past pre Prefix On ltac:(lia))Frame))as Span.
split;[exact Aa|split;[exact Span|]].
exists root,stack,ev,rec,tail,l;exact(conj N(conj Xa(conj Ca Buf))).
Qed.
End QbTj.
Module QbTk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QhU QcD QEg QbSr Qpo QbSs QoP QZ Qag QYJ QdU Qcl QaF QbB4 QfB QaG QbE QeG QQ Qbz Qbd Qac QJ Qab QaxM QN Qat QG Qae Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Import ListNotations.
  Definition YgGu {F}(s:state 64 F)bs tx msg fence first:Prop:=log_ready s bs tx msg fence first/\ forall ev,YF s ev ->forall l data cap,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->forall ws item,Yaz s ws item ->forall base len,Yoo ws item base len ->YU base len data(8*cap).
Lemma YgGv {F}(s:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item:YcF s ev rec ->Yl s ev 88=panSem.Word l ->YF s ev ->YgGu s bs tx msg fence first ->Yaz s ws item ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YHm s ev l hp(fun a=>YiJ bs tx msg((old++fresh)++warm)a \/exists base len,Yoo ws item base len/\YC base len a).
Proof.
intros Act Slot E(Res&Extra)Cache Layout.
destruct(YgD5 s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act Slot(Res ev E)Layout)as(data&count&cap&H&Hi&Vec&Pos&Fit&Low&Top&Gap&Apart).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a[Cell|(base&len&R&W)];[exact(Apart a Cell)|].
pose proof Cache as(h&Hh&_&_&Ws&Live).
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
destruct(YlI s hp ws item Ws Live base len R)as(_&_&Bound).
unfold YC in W;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
specialize(Extra ev E l data cap Slot(proj1 Vec)(proj2(proj2 Vec))Small D ws item Cache base len R).
unfold YU in Extra;lia.
Qed.
Theorem YgGw {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached QG.entry_call start Yz s ->160<=op<=164 ->eval s Yaq=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yae s ev ->YZ s ->Yer s ->YgGu s bs tx msg fence first ->evaluate(Yz,s)=(None,t) ->YO0 start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->YO0 start(Yj t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Site Range Fetch N X Buf Arena Ready LogReady Call Cache kb Key.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E&_) &_) & (Act&_) &_&L88).
destruct(Yvw s ev Buf Arena(Ready ev E))as(H32&H64&Gas&Align&_).
assert(K:FLOOKUP(globals s)Yeu=Some(ValWord kb)).
{ pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record&Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcT t(Yj t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
destruct(YcT(Yj s)s ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Input)as(Live&Apart&KeyBuf&hp&old&fresh&warm&Layout&Sep).
pose proof(YgGv s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item Act L88 E LogReady Live Layout)as Storage.
destruct(Y8f start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as(_&Bs&Ts&Keep&_&stop&Ptr&Al&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
split.
- destruct Live as(h&H&_&_&Low&C).
pose proof(proj1 Layout)as H0;unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(YiZ s t hp stop ws item C(proj1 Bounds)_ D B _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
+intros base len a R W;apply Keep;right;exists base,len;auto.
- split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
exact(YrW s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout Ptr Al Bounds Bs Ts D B(fun a A=>Keep a(or_introl A))).
Qed.
End QbTk.
Module QbTl.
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
Import QbTk QcD Qjo QpA QbSw QbSt QbNw Qas QdU Qvx QbB4 QaE QeG QN Qat Qau Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbOY QST.
Lemma YgGx {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top os fs wm:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yg0 s bs pl rows n bo arr tx log builder msg fence first top os fs wm ->hp=top/\old=os/\fresh=fs/\warm=wm.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&O&T&W& (E&_) &_) (P&_&_&_&_&_&_&_&_&_&O' &T' &W' & (E' &_) &_).
split;[unfold Yn in H,P;rewrite H in P;now injection P|].
split.
- refine(Ywq s hp top bs _ old os O O' _ _).
+intros q I;exact(proj1(E q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
+intros q I;exact(proj1(E' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- split.
+refine(Ywq s hp top tx _ fresh fs T T' _ _).
*intros q I;exact(proj1(E q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
*intros q I;exact(proj1(E' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
+refine(Ywq s hp top msg _ warm wm W W' _ _).
*intros q I;exact(proj1(E q(in_or_app _ _ _(or_intror I)))).
*intros q I;exact(proj1(E' q(in_or_app _ _ _(or_intror I)))).
Qed.
Definition YgGy {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=YgGu s bs tx msg fence first/\ YgDI s bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YgGz {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:YgCz s ->YgGy s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros S;split.
- split;intros ev A l data cap Slot Data Cap Small D;pose proof(S ev A l data Slot Data);lia.
- now left.
Qed.
Lemma YgH0 {F}(s:state 64 F)ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm:let builder:=BuilderKeyBuffer buf in xinv ev rec tail l s ->w2n log+YP<=w2n tx ->YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yhi bs pl bo tx log msg fence L0 item ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 ->YgGy s bs pl rows n bo arr tx log buf address msg fence first lo ->exists L,Yhi bs pl bo tx log msg fence L item/\ YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ YHm s ev l hp(fun a=>YgD9 bs tx msg log(L++(old++fresh)++warm)a \/w2n a+8<=w2n bs \/exists base len,Yoo ws item base len/\YC base len a).
Proof.
intros builder X After Prefix Lay Gap0 Live((_&Extra) &Ready).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof X as(_&_&_&L88).
pose proof Live as(prior& (rn&State) &Floor).
destruct(YgDL s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo X After(ex_intro _ prior(conj(ex_intro _ rn(ex_intro _ L0 State))Floor))Ready)as(R&top&os&fs&wm&Rows&Lookup&Storage).
destruct(YgGx s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top os fs wm Lay Lookup)as(<- & <- & <- & <-).
destruct(YfzT s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 R Live Rows)as(items&Common&Sub).
exists items;split.
{ intros b k c len J Seg;apply(Gap0 b k c len);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(r&Hit&S)]]]]]]];try tauto.
do 7 right;exists r;exact(conj(proj1(Sub r Hit))S). }
split;[exact Common|].
pose proof Lay as(_&_&_&BT&TF&_).
destruct Storage as(data&count&cap&Pt&Hi&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
intros a[Cell|[U|(base&len&Reg&W)]].
+apply Clear;left.
destruct Cell as[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J];try solve[unfold YgD9,YiJ;tauto].
left;right;right;right;exists r,b,len;split;[|auto].
apply in_or_app;apply in_app_or in I as[I|I];[left;exact(proj2(Sub r I))|now right].
+apply Clear;right;lia.
+pose proof(proj1 Prefix)as(h&Hh&_&_&Ws&Cache).
unfold Yn in Pt,Hh;rewrite Pt in Hh;injection Hh as<-.
destruct(YlI s hp ws item Ws Cache base len Reg)as(_&_&Bound).
unfold YC in W;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
specialize(Extra ev E l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D ws item(proj1 Prefix)base len Reg).
unfold YU in Extra;lia.
Qed.
End QbTl.
Module QbTm.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QhU QcD Qb4l Qnd QbTj QbSr QbTl QbSq QbSt Qyu QDp Qas QT Qag Qcl QaF QaE QeG QQ QaH Qbd Qac Qai QJ QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YgH1 start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo kb:let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->YgGy s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros main builder M Base U P Root Path At Time Funding Range Fetch Call After Ready(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live).
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time Funding)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgH0 s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm X After Prefix Lay Gap0 Live Ready)as(L&Gap&Rows&Storage).
destruct(Yvw s ev Buf Arena(Copy ev E))as(H32&H64&Gas&Align&_).
pose proof(Y8f start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St&Bs&Ts&Keep&High&top&Pt&Al&Span).
pose proof(YT2 s t _ Ms Fetch(YgCu op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(row0&b&len&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists row0,b,len;split;[apply in_or_app;now right|auto]. }
exists ws,item,L;split;[exact Work|split;[exact PW|split]].
- apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a _ End;apply Keep;right;now left.
- split;[exact Loc|split].
2:{ split;[exact Gap|].
exact(YgDB s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L Rows Lay After Dom Byte J(conj St(conj Bs(conj Ts(conj(fun a K=>Keep a(or_introl K))(proj2(proj2(proj2(proj2 Foot))))))))). }
split.
+destruct Cache as(h&H0&_&_&Low&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(YiZ s t hp top ws item C0(proj1 Span)_ Dom Byte _).
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
*intros base len a R W;apply Keep;right;right;exists base,len;auto.
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(YrW s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte LK).
Qed.
End QbTm.
Module QbTn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qnd QbTi QeQ Qep QT Qky QdU QaF Qa4 QbN QbE Qcm QQ QaH Qbz Qbd Qai Qci QJ Qab QeC QY QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem funded_frame start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz a ->lower<=clock(snd(evaluate(main,sys))) ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->Yrc head lower ->YZ a/\Yer a/\ exists root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) /\xinv ev rec tail l a/\ Ycx a bs tx msg fence first((ev,rec)::tail) /\Yae a ev.
Proof.
intros main M Base U P Sys Path At Time Before Past.
destruct(YgGr start sys head a lower M Sys Path At Time)as(pre&Prefix&On&Strict&Frame).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct(Before pre Prefix On ltac:(lia))as(((Full&C) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buffer&_) &_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0 pre a pre root stack ev rec tail l bs tx msg fence first N Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head pre Prefix))as Visit.
pose proof(Ymi start pre Yb8 lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:Yae a ev)by(change(Yae(Yj a)ev);rewrite Frame;exact Buffer).
assert(Aa:YZ a)by(change(YZ(Yj a));rewrite Frame;exact Arena).
pose proof(proj1(YrF pre a(Past pre Prefix On ltac:(lia))Frame))as Span.
split;[exact Aa|split;[exact Span|]].
exists root,stack,ev,rec,tail,l;exact(conj N(conj Xa(conj Ca Buf))).
Qed.
End QbTn.
Module QbTo.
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
Import QeF QaC QhV QbNs QEg Qjo QbNO Qhc Qb9A QbNG QbNH QbNN Qyu QzT QbNI Qui QFj QbNr QbNz QbNg QbNy QbFM QbFK Qas QZ QT QEr QU Qbe Qec FirstDirectRows Qu3 Qw5 Qvx QgY QaE QQ Qa9 QtS Qb9j QbG Qab QN Qat Qau SiteTracker Qay Qby QH0 QKR QaT QbC Qa0 QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgH2 {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yal bs tx ->G s ->R s ->Ya s(strlit "k")(YD bs) ->evaluate(Yec 24 "k",s)=(None,t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf2C s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YHp(YS bs pl rows n bo arr tx log builder fence first)L).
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
assert(Mark:Yfve en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:YfvZ en O tab key).
{ exact(Yfwz head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(Yfvg en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YvF s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final&Protected&_).
pose proof(YvF fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YC b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
intros ptr Lp Up;apply(Keep(n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold YbC;do 5 right;auto.
- unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem YgH3 {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n pl+64<=w2n ws ->88<=w2n pl ->Ych c ws bs ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfn c bs addr ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfV c YCE mid/\ evaluate(YCE,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ych mid ws bs/\ Ya mid(strlit "addr")addr/\Yfn mid bs addr/\YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R PW Base Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv YfV c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YCg)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
pose proof(YD0 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc))as Rz.
pose proof(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rz)as Rx.
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- apply(Yhn c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a La U;rewrite(YgH2 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx Rx(YaT _ _ _)Mark a ltac:(lia)U).
change(memory z1 a=memory c1 a);apply U1;left;lia.
- split.
+destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yfwm c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YiX c c1 bs addr eq_refl Key))as Kz.
exact(Yfwn x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs) (Yha z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (YiX z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaT _ _ _)Mark). }
split.
*pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfx3 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark).
*refine(Yfx1 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx Rx(YaT _ _ _)Mark).
Qed.
End QbTo.
Module QbTp.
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
Import QEg Qjo Qhc Qyu QzT QbTh QbTo Qui QbOH QFj QbNx QbNw QbNz QbFM QbO4 Qas QT QU Qan Qvx QaE Qno QQ Qa9 QtS Qb9j Qac Qai Q6U Qgv QJ QbX Qab QY QN SiteTracker QG Qay Qby Qd3.
Import Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgH4 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yfn c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->Ych c ws bs ->Ylc pl bs msg item ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ych t ws bs/\exists next,YbS t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhi bs pl bo tx log msg fence items next/\Ylc pl bs msg next/\ forall base:word 64,(forall x,reached YfV c Ycu x ->exists h,Yn x h/\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YgH3 head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb PW ltac:(lia)Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&Lmid&EndRun&Close&Pm&A&Km&Cm&Gm&Rm).
pose proof(Yaa _ _ _ _ Lmid)as Mid.
destruct(Yfxz YfV c mid last addr v Mid(proj1(path_mapped _ _ _ _ M Mid))A EndRun)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- pose proof(eq_trans Close Frame)as E.
split;[exact(YoP mid t ws bs E Pm)|].
exists item;exact(conj(YcT mid t ws item kb bs pl rows n bo arr tx log builder msg fence first E Cm)(conj Sep(conj Loc(fun _ _ _ A _=>A)))).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Yfwy head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YiX mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(Yfx4 mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcT mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (YiX mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(YfV,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory mid ptr).
{ intros ptr L H;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked), (Slab ptr L H).
rewrite(f_equal(@memory 64 _)Entry:memory mark=memory mid);reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
pose proof(Yhn mid before ws bs item kb pl rows n bo arr tx log builder msg fence first Cm Pm(fun a L H=>Keep a ltac:(lia)H))as Pb.
destruct(YgGp input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (NibOrder nib Nib)Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd&next&Cn&Sn&Locations&Carry).
pose proof(eq_trans Close Exit)as E.
split;[exact(YoP done_ t ws bs E Pd)|].
exists next;refine(conj(YcT done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first E Cn)(conj Sn(conj Locations _))).
intros base BoundAt X Apart Bounds.
destruct(BoundAt before AtWitness)as(h&Ptr&LowH).
apply(Carry h Ptr X Apart).
intros b len I;specialize(Bounds b len I);lia.
Qed.
End QbTp.
Module QbTq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qpa QT Qav Qc7 Qfe Qfj Q6U Qaq QJ QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YgH5(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_storage") |_=>false end.
Lemma YgH6:forallb(YaF YgH5 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgH7 {F}(s en:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->reached(Yh guestFn_op_sload)s Ycu en ->exists top,Yn en top/\w2n hp<=w2n top<=w2n Yy.
Proof.
intros C H Lim At.
assert(Check:excludes_site YmH YmR(Yh guestFn_op_sload)=true)by(vm_compute;reflexivity).
refine(YnQ(Yh guestFn_op_sload)s(w2n hp)C _ YgH5 YgH6 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))_ _ At eq_refl).
intros p u args R Here.
pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _ C Check R)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
End QbTq.
Module QbTr.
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
Import QEg Qjo QzT Qui QbNu QbNv QFj QbNw Qh1 Qas QZ QT Qan Qvx Qao QaE QdH QQ Qa9 QtS Qb9j Qac Qai Qaq QJ QbX QY QN SiteTracker QG Qay Qby Qd3 Qad.
Import Qyu QbTp Qhc QbOH QbTh Qae QbTq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgH8 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->G h ->R h ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ych t ws bs/\exists next,YbS t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhi bs pl bo tx log msg fence items next/\Ylc pl bs msg next/\ (forall base,Yn h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep PW Placed Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfwt head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(Yfwu h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(Yfwv x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhn h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pc.
destruct(YgH4 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YiX x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep K88 ltac:(lia)PW Pc Loc(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time)as(PlacedOut&nextOut&CacheOut&GapOut&LocOut&Carry).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase;apply(Carry base).
intros u Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yn in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgH7 h u base(proj1 M)Hbase Bound(reached_trans _ _ _ _ _ _ Body Path))as(top&Pt&Growth&_).
exists top;auto.
Qed.
End QbTr.
Module QbTs.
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
Import panLang.
Import Qk1 QeU Qbc Qjo QbNO QtO QzC QNq QbNi QzT QbNj QbNm QbOB QbIT QbNu QFj QbNw QbIP QbOC Qh1 Qas QZ QT Qa2 Qan Qvx Qao QaE QaU QdH QQ QbM Qa9 QzB QfO QtS Qac Qai QdK QJ QbX Qaj Qb5R QY QN SiteTracker QG QLm Qay Qby Qd3 Qad.
Import Qyu Qhc QbOH QY2 QbTr QbTh Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5u=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgH9 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->G h ->R h ->w2n rec+104<=w2n ev ->Yid h ev rec ->YQ0 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->Ych t ws bs/\exists next,YbS t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhi bs pl bo tx log msg fence items next/\Ylc pl bs msg next/\ (forall base,Yn h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib PW Ph Loc Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfgq h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun(y:state 64 HostMemory)row=>YbS y ws row kb bs pl rows n bo arr tx log builder msg fence first).
set(LiveCache:=fun y=>Ych y ws bs/\exists row,C y row/\ Yhi bs pl bo tx log msg fence items row/\Ylc pl bs msg row/\ (forall base,Yn h base ->cache_carry base cache row)).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte((Px&row&Cx&Sx) &Gx&Rx).
split.
{ split.
- apply(Yhn x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;now rewrite(f_equal fst Eq:memory y=memory x).
- exists row;split;[|exact Sx].
apply(YyZ ws row kb bs pl rows n bo arr tx log builder msg fence first x y);try assumption.
+intros;now rewrite(f_equal snd Eq:globals y=globals x).
+now rewrite(f_equal snd Eq:globals y=globals x).
+intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:YlS x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YPt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx) (YzC x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(proj1 Post). }
refine(Y3g(Yh guestFn_op_sload)h Q Move YOZ _ M sload_checked r t(conj(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ A _=>A)))))) (conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Yaa _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YOZ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAl f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YEH _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ destruct LiveX as(Px&row&Cx&Sx).
split.
- apply(Yhn x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply LowW;lia.
- exists row;split;[|exact Sx].
refine(YyZ ws row kb bs pl rows n bo arr tx log builder msg fence first x z _ _ Dom Byte LowW Cx).
+intros k' I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbK _ 7 f((proj1(forallb_forall _ _))stack_ws f(YCs f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbK _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCs f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YxE x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbK key 7 f((proj1(forallb_forall _ _))Check f(YCs f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxk guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(Yfwc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px&row&Cx&Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(Yhn x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:YeY f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split.
exact(YgH8 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yaa _ _ _ _ L))Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh Visit Here En Body ltac:(lia)).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
exact(Yfy4 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yaa _ _ _ _ L))Top Away Ptr Cell Key Cache Sep HeadNib KeyHead(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Here En Body ltac:(lia)).
+assert(Allowed:YHc f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Yfws head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px&row&Cx&Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(Yhn x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply W;lia||assumption.
Qed.
End QbTs.
Module QbTt.
Import Qno Qb9f.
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
Import QbNB QEg Qjo QzC QzT QBe Qui QbNE QbN8 QbOD QbNu QFj QbNw QbN7 QbIa QbIb QbIZ Qas QZ QT Qag QYJ Qe0 QSn Qayw Qayv Qan Qvx QaF Qao Qzy QaE QaxN QdH QQ QtS Qb9j Qac Qai Qcn Qaf Qc4 QJ QaV QbX Qaj QY QaxM QN SiteTracker QG Qay Qby Qd3.
Import QbTs Qyu Qhc QbOH QY2 QhU Qds QbTh Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgHA input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->(exists p,reached main sys p head) ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->YNI start pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Yfn s bs target ->Ya6 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Ylc pl bs msg cache ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\ Ych t ws bs/\exists next,YbS t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhi bs pl bo tx log msg fence items next/\Ylc pl bs msg next/\ (forall base,Yn s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path(phead&AtHead)Time U P Sponge Nib Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Room Away Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
assert(KeyHead:FLOOKUP(globals head)Yeu=Some(ValWord kb)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(Yka input ctxt s0 k sys phead head D Sys AtHead)as HeadNib.
pose proof(Early kb Init)as Kpl.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
  set(Post:=Ych t ws bs/\exists next,YbS t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhi bs pl bo tx log msg fence items next/\Ylc pl bs msg next/\ (forall base,Yn s base ->cache_carry base cache next)).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name YmU ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YVn x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya7 t ev rec).
2:{ destruct Result as(Rt&Qt&St);exact(conj Rt(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(YfvP Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run).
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
assert(Entry:YfvB start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(Yfwt head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Yaa _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(YfZ0 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(YfvD input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfus start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfh5 start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfh8 input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(Yfup input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfh3 input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(Yfy9 input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Room Away Ptr Cell(YiX s h bs target Eq Account)Ch Sep HeadNib InputGap Gh Rh Gap Stack Frames Eval Good End)as(Gy&Ry&Bank&_).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
destruct(YgH9 input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Room Away Ptr Cell(YiX s h bs target Eq Account)Ch Sep HeadNib PW(YoP s h ws bs Eq Placed)Loc Gh Rh Gap Stack Frames Eval Good End)as(Py&next&Cy&Sn&Locations&Carry).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yap _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(Yhn y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold Yn;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Hbase. }
exact(YyZ ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QbTt.
Module QbTu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qbl QZ QaL QtS Qn9 QbG Qeh Qcy QwJ Qaj4 QaK Qat Qau QaT Qae QdJ QbC QcN.
Open Scope N_scope.
Local Lemma block_read_table_after_record {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp row:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yao s bs 72(Yq row) ->YaR s hp row ->w2n bs+80<=w2n(Yq row).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&_&_&Group&_&Bounds)Heap Slot Linked.
unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block Member)as(pre&chosen&post&Old& ((_&Cell) &_)).
assert(InRow:List.In chosen((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready&Apart).
assert(Same:chosen=row).
{ apply(Ya9 s hp hp chosen row Ready(proj1 Linked));change(Yl s bs 72=Word(Yq chosen))in Cell;pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbC;right;right;right;right;right;auto. }
assert(Head:YV row(Yq row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold YU in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.
Theorem YgHB {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb7 s tx ->Yb2 s bs tx ->w2n addr+20<=w2n bs ->account_key_phase true s tx addr/\Yfn s bs addr.
Proof.
intros R Floor((hp&r&H&Slot&Row&Size) & (top&q&P&Cell&Tr&Width))Early.
pose proof R as(_&_&_&_&_&_&_&Order&_).
split;right.
- exists hp,r;refine(conj H(conj Slot(conj Row(conj Size _)))).
pose proof(Floor(Build_record_table 8 20 24 32)(Yq r)(or_introl eq_refl)(proj2 Slot))as Sep.
unfold YdaS,Y93,YdBO;left;rewrite Size;lia.
- exists top,q;refine(conj P(conj Cell(conj Tr(conj Width _)))).
pose proof(block_read_table_after_record s bs pl rows n bo arr tx log builder msg fence first top q R P Cell Tr).
unfold Y93,YdBO;left;rewrite Width;lia.
Qed.
End QbTu.
Module QbTv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qbr QbIC QbO0 Qb9g QT Qag Qa2 Qb9a Qao QEJ Qda QQ QhN Qcn Q6U QEv QaK QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Abbreviation mark:=(Yh guestFn_record_pre_state_read).
Local Example mark_keys:List.forallb(fun k=>call_global_check k(enabled(YGB k))mark)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgHC {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec v:mapped x ->YH ev ->Ya7 x ev rec ->Yam x bs pl rows n bo arr tx log builder msg fence first ->evaluate(mark,x)=(Some(panSem.Return v),z) ->Ya7 z ev rec.
Proof.
intros M Fr Live R Body.
refine(Yfx5 x z ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros k In;exact(YbN k _(@YnJ F k)_(proj1(forallb_forall _ _)mark_keys k In)x z _(proj1 M)Body).
- exact(Yf3c x z bs pl rows n bo arr tx log builder msg fence first v R M Body).
Qed.
Local Example suffix_keys:List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") || (List.forallb(Qag.entry_ok k Yf3W)(functions guestAst) &&Qag.keeps_key k Yf3W Ycu))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example suffix_scratch:arena_check Yffh Ycu=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgHD {F}(x z:state 64 F)sp v:mapped x ->YmF sp(globals x) ->evaluate(Ycu,x)=(Some(panSem.Return v),z) ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M Sp Run k In.
pose proof(proj1(List.forallb_forall _ _)suffix_keys k In)as G.
apply orb_true_iff in G as[G|G].
- apply bool_decide_spec in G;subst k.
pose proof(Ypm YqW(@YsZ(YmF sp)F) (@YDq(YmF sp)(YWb sp)F)Yffg storage_seed(Yfff sp))as Env.
change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Sp.
exact(Ypr _(YWb sp)_ Env _ suffix_scratch x z _ M Sp Run Logic.I).
- apply andb_true_iff in G as[A B].
exact(Qag.Yap k Yf3W A(Ycu,x)(proj1 M)B _ z Run).
Qed.
End QbTv.
Module QbTw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbN8 QbIH QbN7 QbIa QbIE QbIb QbIZ QT QgY QQ Qac Qai Qci Qko Q6U Qaq QJ QaV QbX QEv QY QN SiteTracker QG QbN9 Qar3 QbIB Qae QGO Qar Qad Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Theorem YgHE input ctxt s0 k sys s h lower ws item x z v sp floor bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->Yn s h ->w2n h<=w2n Yy ->Yb0 s h ws item ->lower<=clock(snd(evaluate(Ycu,s))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->reached Ycu s YKv x ->YmF sp(globals x) ->scratchStart<=floor ->w2n sp<=floor ->evaluate(YKv,x)=(Some(panSem.Return v),z) ->YvJ x z floor.
Proof.
intros D start main M Base Sys Pre U P Work Heap0 Lim WC Time Bs Limit At Ptr High Low Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Pre)as H.
pose proof(reached_trans _ _ _ _ _ _ H At)as RootX.
pose proof(reached_trans _ _ _ _ _ _ Pre At)as Visit.
pose proof(YaP _ _ _ _ At)as T0;rewrite Run in T0;cbn[snd]in T0.
assert(EndX:lower<=clock z)by lia.
refine(Yffy x z floor sp v(path_mapped _ _ _ _ M RootX)Ptr Low _ _ Run).
- intros site y args L Here.
pose proof(Yaa _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(YaP _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:YdP3 site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
refine(Yli YdP3 start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
- assert(Trie:Yfuo x sp lower floor).
{ intros site y args b ls rt zz val L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qko.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(Yfux input ctxt s0 k sys s e h lower ws item D Sys Pre U P Work Heap0 Lim WC Time Call)as(hp&Heap&Ready).
assert(WS:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;refine(N.le_trans _ _ _ _ Floor);vm_compute;discriminate).
assert(A:YZ e).
{ refine(Yli YffR start e YwM lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M Base U P _ Path _).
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
intros a Big;exact(YfgH e zz hp fp sp ws item val(path_mapped _ _ _ _ M Path)Pt O WS Ready Body a(N.le_trans _ _ _ Low Big)). }
pose proof(Yfh8 input ctxt s0 k x floor D RootX High(Yfup input ctxt s0 k sys x z sp lower v bs floor D M Base Sys Visit U P Bs Limit Ptr EndX Run High Low Trie))as Writers.
intros q y f inputs body local sh u rv L Call Leaf Entry Body.
destruct Leaf as[Root|[Read|[Hash| ->]]].
+exact(Writers q y f inputs body local sh u rv L Call(or_introl Root)Entry Body).
+exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_introl Read))Entry Body).
+exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_intror Hash))Entry Body).
+intros a A;exact(Yfh0 input ctxt s0 k sys x u bs inputs body local sh rv D M Sys Visit Bs Limit q y L Entry Body a(N.le_trans _ _ _ High A)).
Qed.
End QbTw.
Module QbTx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbc QbTw QbIE QbCC QT FirstDirectRows QgY QQ Qac Qai QdK Qko Q6U QJ QbX Qaj Qdu QfM QEv QY QN SiteTracker QG Qae QGO Qad Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Import HostMemory.
Import ListNotations.
Definition YgHF f:=arithmetic_reader 8 f||bool_decide(f=strlit "ws_get_storage").
Lemma YgHG:Ye8 Yqd YgHF Ycu=true/\ Ye8 Yqd storage_quiet Ycu=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YgHH input ctxt s0 k sys s h lower ws item t ret sp floor bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->Yn s h ->w2n h<=w2n Yy ->Yb0 s h ws item ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YmF sp(globals s) ->scratchStart<=floor ->w2n sp<=floor ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YvJ s t floor.
Proof.
intros D start main M Base Sys Pre U Pair Work Heap Lim WC Bs Limit Ptr Low Bound Run Time.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>YvJ s x floor).
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H a A;rewrite(f_equal fst Eq:memory y=memory x);exact(H a A). }
refine(YfHm Ycu s P Same YgHF _ Ms(proj1 YgHG)_ t(fun _ _=>eq_refl)Run Logic.I).
intros site f args Allowed Here x b ls rt r z L H En Body Flow a High.
pose proof(Ydb _ _ _ _(proj1 Ms)L)as C.
rewrite<-(H a High).
unfold YgHF in Allowed;apply orb_true_iff in Allowed as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- apply bool_decide_spec in Writer;subst f.
destruct(YcN x z(strlit "ws_get_storage")args b ls rt r C ltac:(vm_compute;reflexivity)En Body Flow)as(v& ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YKv,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
pose proof(Yfft s x Ycu sp site Ms Ptr(proj2 YgHG)L)as K.
exact(YgHE input ctxt s0 k sys s h lower ws item(set_locals ls(dec_clock x))z v sp floor bs D M Base Sys Pre U Pair Work Heap Lim WC ltac:(rewrite Run;exact Time)Bs Limit(reached_child _ _ _ _ _ _(Yaa _ _ _ _ L)(Qko.call_child _ _ _ _ _ _ _ Here En))K Low Bound Body a High).
Qed.
End QbTx.
Module QbTy.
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
Import QEg Qjo QbTD QbO0 QbNz QbTv QbTx QT QU FirstDirectRows Qao QQ QtS Qb9j Qac Qai Qcn Q6U QJ QaV QbX Qab Qaj QY QaK QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Lemma Yrh {F}(x z:state 64 F)ev rec:Yj z=Yj x ->Ya7 x ev rec ->Ya7 z ev rec.
Proof. intros Eq;exact(YiI x z ev rec(f_equal(@Yx _)Eq)). Qed.
Theorem YgHI input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycu before ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya7 mark ev rec ->mapped mark ->Yam mark bs pl rows n bo arr tx log builder msg fence first ->YbS mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yfn mark bs addr ->Ya mark(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->Yj before=Yj marked ->evaluate(Ycu,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->Ya7 done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(YgHC mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(Yrh marked before ev rec Next Live)as Sb.
pose proof Sb as(_&_&_&base&sp&cap&fp&top&_&_&_&_&_&_&_&Ptr&_&_&_&Bound).
pose proof(Yfx4 mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value Cache Key Mk K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp&Heap&_&Lim&_&WC).
refine(Yfx5 before done_ ev rec(w2n ev)Fr(N.le_refl _)_ _ Sb).
- exact(YgHD before done_ top v(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Visit))Ptr Read).
- exact(YgHH input ctxt s0 k sys before hp lower ws item done_ v top(w2n ev)bs D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr(proj1 Fr)Bound Read End).
Qed.
Theorem YgHJ input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya7 c ev rec ->Yam c bs pl rows n bo arr tx log builder msg fence first ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yfn c bs addr ->Ya c(strlit "addr")addr ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya7 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yrh c t ev rec Frame Live).
- apply(Yrh done_ t ev rec Exit).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(YgHI input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb ev rec D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr(Yrh c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)_(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (YiX c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(Yha c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry) (f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
End QbTy.
Module QbTz.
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
Import QZ QT QU QbGe QaL Qr0 QQ QJ Qab QhJ QN Qa1 QaxH QaxJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition YF7 {F}(s:state 64 F):=forall v,FLOOKUP(locals s)(strlit "value")=Some v ->length(flatten v)=4%nat.
Lemma YgHK {F}(x:state 64 F)args ls rt:code x=Yi ->QJ.entry_call x(strlit "set_storage")args(Yh guestFn_set_storage)ls rt ->YF7(set_locals ls(dec_clock x)).
Proof.
intros C(vs&A&Look&_)value Read.
assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:G in Look;[injection Look as<- <-|discriminate Look].
apply andb_true_iff in G as(_&Shapes);apply bool_decide_spec in Shapes.
apply YfcJ.
cbn[set_locals dec_clock locals]in Read.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Read.
destruct(ALOOKUP _ _)as[w|]eqn:R;[injection Read as ->|discriminate Read].
apply ALOOKUP_In in R;apply List.in_rev in R.
pose proof(Qr0.zip_shapes _ vs(strlit "value")value Shapes R)as I.
destruct I as[E|[E|[E|[]]]];try discriminate E;now injection E as<-.
Qed.
Lemma YgHL {F}(s t:state 64 F)addr key ret:mapped s ->Ya s(strlit "addr")addr ->Ya s(strlit "key")key ->evaluate(Yh guestFn_set_storage,s)=(Some(panSem.Return ret),t) ->exists account after v en fin,reached(Yh guestFn_set_storage)s(Yh guestFn_get_account_optional)account/\ Ya account(strlit "addr")addr/\evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) /\ Yj account=Yj s/\Yj en=Yj after/\Yj t=Yj fin/\ (YF7 s ->YF7 en) /\ Ya en(strlit "addr")addr/\Ya en(strlit "key")key/\ (forall ts tab,FLOOKUP(globals after)(strlit "ts")=Some(ValWord ts) ->Yao after ts 32 tab ->Ya en(strlit "outer")tab) /\ evaluate(YeIk,en)=(Some(panSem.Return ret),fin).
Proof.
intros M A K Run.
change(Yh guestFn_set_storage)with(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]YeIo)in Run.
destruct(YLE _ s s t _ _ _ _ _ ret(reached_root _ s)Run)as(vs&b&ls&rt&val&after&last&Args&Look&At&Get&_&Rest&Exit).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(account:=x)in*end.
lazymatch type of Rest with evaluate(_,?x)=_=>set(c:=x)in*end.
unfold YeIo in Rest;rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest.
destruct(eval c YeIn)as[[[w]|fs|tag fs]|]eqn:G;try discriminate Rest.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Rest.
2:{ rewrite(evaluate_eqn(Raise _ _))in Rest;cbn[evaluate_body eval]in Rest;destruct(FLOOKUP _ _)in Rest;try destruct(_&&_)%bool in Rest;discriminate Rest. }
rewrite(evaluate_eqn panLang.Skip)in Rest;cbn[evaluate_body]in Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(out&fin&Loaded&Tail& ->).
set(en:=set_var(strlit "outer")out c)in*.
exists account,after,val,en,fin;refine(conj At(conj eq_refl(conj Get(conj eq_refl(conj eq_refl(conj Exit(conj _(conj _(conj _(conj _ Tail)))))))))).
- intros Shape value Read;apply Shape;unfold en,c in Read;cbn[set_var set_locals locals]in Read;now rewrite !FLOOKUP_UPDATE in Read.
- unfold en,c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A.
- unfold en,c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- intros ts tab Ts(Slot&Stored);cbn[YeIm eval extra.OPT_MMAP]in Loaded.
change(FLOOKUP(globals c)(strlit "ts")=Some(ValWord ts))in Ts;rewrite Ts in Loaded.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs c)(memory c)(structs c)=Some out)in Loaded.
rewrite(proj1 WORD_ADD_0)in Loaded;cbn[mem_load mem_load_f]in Loaded;destruct(classical_dec _)in Loaded;[|discriminate Loaded].
unfold Yl in Stored;change(memory c(ts+n2w 32)%w=Word tab)in Stored;rewrite Stored in Loaded;injection Loaded as<-.
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbTz.
Module QbU0.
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
Import QaD QbTz QT QU Qb3c QaN QQ QaWV Qax QJ Qab QY QN Qdz Qau Qazw QKw Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Permutation.
Import lemmas.
Lemma YgHM {F}(s t:state 64 F)hp ret:YF7 s ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->exists en fin,reached YIW s YeIZ en/\mapped en/\locals en=locals s|+(strlit "v",ValWord hp) /\globals en=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yy/\memaddrs en=memaddrs s/\be en=be s/\ (forall x,w2n x<w2n hp \/w2n hp+32<=w2n x ->memory en x=memory s x) /\evaluate(YeIZ,en)=(None,fin) /\Yj t=Yj fin.
Proof.
intros Width M H Fit Run;unfold YIW in Run.
destruct(YR5 _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&val&z&last& [= <-] &Look&_&Call&Continuation&Body& ->).
unfold lookup_code in Look;rewrite(proj1 M),Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(YdX entry z(n2w 32)val(proj1 M)eq_refl Call)as(p&P&Room&Limit& -> &Mem&G).
change(Yn s p)in P;unfold Yn in H,P;rewrite H in P;injection P as<-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaE value_store _ _ _ _ eq_refl Body)as(en&Store&Rest).
destruct(YaE YeIZ _ _ _ _ eq_refl Rest)as(fin&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybm _ _ _ _ Store)as(L&Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&Byte&_);destruct(evaluate_invariants _ _ _ _ Call)as(D' &_&Byte' &_).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(YI _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[|auto].
intros x[Low|High].
- rewrite(Ys6 b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low).
change(memory z x=memory s x);rewrite Mem;reflexivity.
- destruct(Qb3c.Y2U _ _ _ _ Store)as(value&Read).
pose proof(proj2(Qb3c.YenS b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp value Mb V Read Store))as Preserve.
change(FLOOKUP(locals b)(strlit "value")=Some value)in Read.
unfold b in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
pose proof(Width value Read)as Size.
assert(Sz:Galette.HOL.src.list.src.list.LENGTH(flatten value)=4)by(rewrite Galette.HOL.src.list.src.list.LENGTH_length,Size;reflexivity).
rewrite Preserve by(rewrite Sz;exact High);change(memory z x=memory s x);rewrite Mem;reflexivity.
Qed.
Theorem YgHN {F}(s t:state 64 F)hp row key ret:YF7 s ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "inner")(Yq row) ->Ya s(strlit "key")key ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->exists en fin rv,reached YIW s(Yh guestFn_jset)en/\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\ Yj t=Yj fin/\mapped en/\Ya en(strlit "t")(Yq row) /\Ya en(strlit "key")key/\Ya en(strlit "value")hp/\ globals en=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yy/\ memaddrs en=memaddrs s/\be en=be s/\forall x,w2n x<w2n hp \/w2n hp+32<=w2n x ->memory en x=memory s x.
Proof.
intros Width M H Fit T K Run;destruct(YgHM s t hp ret Width M H Fit Run)as(u&last&Site&Mu&Loc&G&Span&Dom&Byte&Old&Write&End).
destruct(YeaJ u last row hp key(strlit "inner")(strlit "key")(strlit "v")Mu ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Deep&Entry&Exit&Te&Ke&Ve&Body).
exists en,fin,rv;refine(conj(QY.reached_trans _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _(conj _ _))))))))))).
- change(mapped(Yj en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal(@globals 64 F)Entry)G).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
- intros x B;change(memory(Yj en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End QbU0.
Module QbU1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbTy QbO0 QbU0 QbTz QT QU Qao QaE QsF QQ Qac Qcn QJ QDq Qj1 QT4 QN0 Qajc QN Qat Qau QDe QKw Qae Qfk QcN Qb01 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import ListNotations.
Theorem YgHO {F}(s t:state 64 F)hp log inner key value ret ev rec:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YaR s hp inner ->w2n log+YP<=w2n(Yq inner) ->w2n log+YP<=w2n hp ->YH ev ->Ya7 s ev rec ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")(Yq inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya7 t ev rec.
Proof.
intros M H Lim Row Far Room Fr0 Live J Cap T K V Run.
pose proof(w2n_lt hp)as Dim.
destruct(YeaP _ s s t hp log inner key value ret Row M H Lim ltac:(lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&count&At&Ev&Fr&_&Te&Ke&Ve&Al&Span&_&Ge&De&Be&Jf).
set(top:=Yab hp(n2w(Yau inner)))in*.
assert(Hen:Yn en top).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:YaR en top inner).
{ apply(YY8 en hp top inner);[|exact(proj1 Span)].
apply(YeU s en hp inner Row De Be).
intros b len a Seg C.
pose proof(Yjm s hp inner b len Row Seg).
pose proof(YJ3 s hp log inner Row Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YC,YU in*;lia. }
apply(Yrh fin t ev rec Fr).
refine(Yfx5 s fin ev rec scratchStart Fr0(proj1 Fr0)_ _ Live).
- intros name I;rewrite(YYo en fin _(proj1(path_mapped _ _ _ _ M At))Ev name I).
rewrite Ge;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a High;change scratchStart with(w2n Yy)in High.
rewrite(YM2 en fin top inner key value rv(proj1 R)Hen(proj2 Span) (path_mapped _ _ _ _ M At)Te Ke Ve Ev a High).
apply Jf;lia.
Qed.
Theorem YgHP {F}(s t:state 64 F)hp log target key ret ev rec:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YaR s hp target ->w2n log+YP<=w2n(Yq target) ->w2n log+YP<=w2n hp ->YH ev ->Ya7 s ev rec ->YF7 s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "inner")(Yq target) ->Ya s(strlit "key")key ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->Ya7 t ev rec.
Proof.
intros M H Fit Tr Far Room Fr Live Width J Cap T K Run.
destruct(YgHN s t hp target key ret Width M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yab hp(n2w 32))in*.
assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:YaR en h target).
{ apply(YrQ en hp h target);[apply(YeU s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;left;pose proof(YC9 s hp target b len Tr Seg);unfold YC in W;lia. }
apply(Yrh fin t ev rec Exit).
refine(YgHO en fin h log target key hp rv ev rec Me He(proj2 Span)Re Far ltac:(lia)Fr _ Je C Tab Key Val Ev).
refine(Yfx5 s en ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros name I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a High;apply Old;right;change scratchStart with(w2n Yy)in High;lia.
Qed.
End QbU1.
Module QbU2.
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
Import QbO0 QT Qag Qao QEJ QbA QRD Qfl Qs0 QQ QOg Qax Qcn QJ Qab Qbk QN Qae Qcs Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YgHQ:forallb(fun key=>forallb(entry_ok key YT6)(functions guestAst) &&keeps_key key YT6(Yh guestFn_htab_new))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgHR {F}(s t:state 64 F)name hp ev rec:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YH ev ->Ya7 s ev rec ->evaluate(YeGV name,s)=(None,t) ->Ya7 t ev rec.
Proof.
intros M H Fit Fr Live Run.
destruct(Ydi s t(Some name)_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
pose proof(Ybpc(dec_clock s)vs ls rt body(proj1 M)Lookup)as Lex.
pose proof(table_decl)as D.
unfold lookup_code in Lookup;rewrite(proj1 M),D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
refine(Yfx5 s t ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros k I;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)YgHQ k I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yap _ _ Closed(_,en)(proj1 M)Checked _ _ Body).
- intros a High;change(memory(Yj t)a=memory s a);rewrite Frame.
change(Yh guestFn_htab_new)with(DecCall(strlit "t")One(strlit "alloc")[panLang.Const(n2w 88)]table_fields)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(av&pc&ll&sh&val&u&last&A&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(C:code en=Yi)by exact(proj1 M).
unfold lookup_code in Look;rewrite C,Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdX st u(n2w 88)val C eq_refl Call)as(p&Ptr&Room&Lim& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n hp+88<=w2n(Yab hp(n2w 88)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
pose proof(proj1(YI _ _ _ _ Call M))as Cu.
assert(W:Yft table_fields bound a).
{ apply(YbpY bound hp a);[exact Cu|reflexivity| |change scratchStart with(w2n Yy)in High;lia].
intros key shape Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold YKo;unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE.
repeat match goal with|-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key shape Known). }
change(memory last a=memory s a).
rewrite(YhE table_fields bound a Cu W(table_fields,bound)(reached_root _ _)ltac:(vm_compute;reflexivity)_ _ Tail).
change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
End QbU2.
Module QbU3.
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
Import QbU2 QbU1 QbTy QU Qao QaE QAQ QQ QOg QIe Qcn Qab QT4 QN0 QN Qat Qau QF7 Qae Qfk QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgHS {F}(s t:state 64 F)tx hp log kb target registry addr ev rec:mapped s ->YnB s tx hp log kb target registry ->w2n log+YP<=w2n hp ->YH ev ->Ya7 s ev rec ->Ya s(strlit "outer")(Yq target) ->Ya s(strlit "addr")addr ->evaluate(Yqr,s)=(None,t) ->Ya7 t ev rec.
Proof.
intros M(_&_&Base&Al&H&Fit&J&Cap& (Tr&Far&_) &_)Bound Fr Live T K Run.
unfold Yqr in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGi,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGW s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeIY mid t target hp addr(strlit "outer")(strlit "addr")(strlit "inner") (YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yj en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact(YI _ _ _ _ Alloc M)).
assert(He:Yn en h)by(change(Yn(Yj en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Re:YaR en h target).
{ apply(YrQ en hp h target);[apply(YeU s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YC9 s hp target b len Tr Seg);unfold YC in W;lia. }
apply(Yrh fin t ev rec Exit).
refine(YgHO en fin h log target addr hp rv ev rec Me He(proj2 Span)Re Far ltac:(lia)Fr _ _ _ Tab Key Val Ev).
- apply(Yrh mid en ev rec Entry). exact(YgHR s mid(strlit "inner")hp ev rec M H Fit Fr Live Alloc).
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.
End QbU3.
Module QbU4.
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
Import QT QU QR2 QPq QaE QaxE QQ QaxK Qbi QaK QN Qat Qau Qae QcN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Theorem YgHT {F}(s t:state 64 F)hp log target key val ret owns peers:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->YaR s hp target ->YN3 s hp target key ->Ya s(strlit "t")(Yq target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Ydd s hp owns(target::peers) -> (forall q,List.In q peers ->Yq target<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(js,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yq row=Yq target/\Yau row=Yau target/\ YaR t top row/\Ydd t top owns(row::peers) /\ (forall b len a,owns b len ->YU b len log YP ->YC b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YC b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:Yav(fun b n=>b=log/\n=YP)target).
{ intros b n c k[-> ->]D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_&_&End).
destruct(YeIf s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap Away Q M T K V Run)as(top&row&P&A&Grow&Id&Width&Done&Apart&Keep).
assert(Each:forall q b len,List.In q peers ->YV q b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\YU b len log YP/\ Yav(fun c k=>c=b/\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base&W&Wide&Rep) &Gap).
split;[exact(YcI s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold YU in*;tauto|].
intros x n c k[-> ->]D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->YV q b len ->YC b len a ->memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L&N&E) &Gap&S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply YeXG.
+destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Ylx s t hp top owns peers(YxQ s hp owns(target::peers)peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+exact(proj1 Done).
+intros b n c k O D.
refine(Apart b n(proj2(proj2(Bounds _ _ O)))_ b n c k(conj eq_refl eq_refl)D).
intros x m d l[-> ->]S;exact(Safe _ _ _ _ O S).
+intros q I _.
assert(Gap:Yav(YV q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_&_&E) &_&S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L&N&E).
refine(Keep b len a L N E Gap _ W);intros x m c k[-> ->]S;exact(Safe _ _ _ _ O S).
Qed.
End QbU4.
Module QbU5.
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
Import QbU4 QZ QT QU QaxP Qdj QOm Qaa QCO QaE QaL QQ QOg QIe Qab QaxK QT4 QN0 Qbi QaK QN Qat Qau QQy QF7 Qae Qfk QcN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Theorem YgHU {F}(s t:state 64 F)hp log target key owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->YaR s hp target ->YN3 s hp target key ->Ya s(strlit "outer")(Yq target) ->Ya s(strlit "addr")key ->Ydd s hp owns(target::peers) -> (forall q,List.In q peers ->Yq target<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(Yqr,s)=(None,t) ->exists top row src,Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Yq row=Yq target/\Yau row=Yau target/\ Yq src=hp/\Yau src=32/\YaR t top src/\Yep t(Yq src) /\ Ya t(strlit "inner")(Yq src) /\ (forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ Ydd t top owns(src::row::peers) /\ (forall q,List.In q(row::peers) ->Yq src<>Yq q) /\ (forall b len a,owns b len ->YU b len log YP ->YC b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YC b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.
unfold Yqr in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGi,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGW s mid(strlit "inner")hp owns _ M H Base Fit Al Group(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeIY mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner") (YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yj en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact(YI _ _ _ _ Alloc M)).
assert(He:Yn en h)by(change(Yn(Yj en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Ge:Ydd en h owns(target::src::peers)).
{ eapply(Ylx mid en h h owns _(YeX3 mid h owns(src::target::peers) (target::src::peers)ltac:(intros;cbn;tauto)Peers) (N.le_refl _)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Entry). }
assert(Re:YaR en h target).
{ apply(YrQ en hp h target);[apply(YeU s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YC9 s hp target b len Tr Seg);unfold YC in W;lia. }
assert(Qe:YN3 en h target key).
{ destruct Q as[Z|(Allocated&Pre&Apart)].
- left;unfold Yep,Yl;rewrite Old;[exact Z|].
pose proof(YC9 s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Allocated b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
assert(Ne':forall q,List.In q(src::peers) ->Yq target<>Yq q).
{ intros q[<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(YgHT en fin h log target key hp rv owns(src::peers)Me He(proj2 Span)ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Re Qe Tab Key Val Ge Ne' ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)as(top&row&P&At&Grow&Id&Size&Done&Gf&Keep&Rest).
assert(Same:forall b len a,YV src b len ->YC b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(Yj t)a=memory(Yj mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:Yao mid(Yq src)24(n2w 0))by(rewrite Addr;exact(YeIj s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeJ4 mid h src Ready Z)as(Src&Empty&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exists top,row,src;split;[change(Yn(Yj t)top);rewrite Exit;exact P|].
split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]].
split;[exact(YrQ t h top src(YeU mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold Yep,Yl;rewrite(Same(Yq src)88);[exact Empty|left;auto|].
unfold YC;rewrite Addr,Yo by(pose proof(w2n_lt h);lia);lia.
- split;[unfold Ya;rewrite(kl _ _(strlit "inner")_ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+eapply(Ylx fin t top top owns _(YeX3 fin top owns(row::src::peers) (src::row::peers)ltac:(intros;cbn;tauto)Gf) (N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
*intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
+split.
*intros q[<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
*split.
-- intros b len a O Gap W;change(memory(Yj t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YC in W;lia))).
-- intros q b len a I Seg W;change(memory(Yj t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq&Wq&Wide&Rep).
pose proof(YcI s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold YC in W;lia))).
Qed.
End QbU5.
Module QbU6.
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
Import QaC QZ QDN QL7 QPq Qaa QaE QeG Qg7 Qcy Q0d QaK QN Qat Qau QaT Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgHV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated:let owns:=YS bs pl rows n bo arr tx log builder fence first in let items:=(old++fresh)++warm in Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yn t top -> (forall b len a,owns b len ->YU b len log YP ->YC b len a ->memory t a=memory s a) ->Ydd t top owns(next++updated) -> (forall m,List.In m items ->exists q,List.In q updated/\Yq q=Yq m) -> (forall r m,List.In r next ->List.In m items ->Yq r<>Yq m) ->Yu9 t bs pl rows n bo arr tx log builder msg fence first next.
Proof.
intros owns items Lay Before After Pt Keep Group Cover Ne h os fs ws Post.
pose proof Lay as(_&_&_&_&Tx&Fm&Mf&Fh&_&_&Bl&Tl&Wl&_).
pose proof Post as(Ph&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr&_).
unfold Yn in Pt,Ph;rewrite Pt in Ph;injection Ph as<-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->Yl t(owner_record o bs tx msg)(record_offset spec)=Yl s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(YeVN o spec I)as B.
pose proof(w2n_lt hp);unfold Yl;destruct o;cbn[owner_record]in*.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold YC;rewrite Yo by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold YC;rewrite Yo by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YC;rewrite Yo by lia;lia. }
assert(From:forall q,List.In q((os++fs)++ws) ->exists m,List.In m items/\Yq q=Yq m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+destruct(YeyU s t bs _ _ _ Bl Bo(Cells block_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+destruct(YeyU s t tx _ _ _ Tl To(Cells transaction_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(YeyU s t msg _ _ _ Wl Wo(Cells warm_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
split.
- apply(YxQ t top owns(next++updated));[|exact Group].
intros q I;apply List.in_app_or in I as[I|I];[apply List.in_or_app;left;exact I|].
destruct(From q I)as(m&Im&E);destruct(Cover m Im)as(r&Ir&Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
rewrite(Ya9 t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)));exact Ir'.
- intros r q Ir Iq;destruct(From q Iq)as(m&Im&E);rewrite E;exact(Ne r m Ir Im).
Qed.
End QbU6.
Module QbU7.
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
Import QbU4 QZ QT QU Qdj Qaa QaE QQ Qab QaxK QT4 QN0 Qbi QaK QN Qat Qau Qb0E QKw Qae Qfk QcN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Theorem YgHW {F}(s t:state 64 F)hp log target key ret owns peers:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->YaR s hp target ->YN3 s hp target key ->Ya s(strlit "inner")(Yq target) ->Ya s(strlit "key")key ->Ydd s hp owns(target::peers) -> (forall q,List.In q peers ->Yq target<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yq row=Yq target/\Yau row=Yau target/\ YaR t top row/\Ydd t top owns(row::peers) /\ (forall b len a,owns b len ->YU b len log YP ->YC b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YC b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K Group Ne Bounds Log Run.
destruct(Yeae s t hp target key ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yab hp(n2w 32))in*.
assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Below:forall r b len,List.In r(target::peers) ->YV r b len ->w2n b+len<=w2n hp).
{ intros r b len I Seg;destruct(proj1(proj1 Group r I))as(B&W&Wide&Rep).
exact(proj2(proj2(YcI s hp _ _ _ _ Rep B Wide b len Seg))). }
assert(Ge:Ydd en h owns(target::peers)).
{ apply(Ylx s en hp h owns _ Group ltac:(lia)Dom Byte).
intros r b len a I Seg W;apply Old;specialize(Below _ _ _ I Seg);unfold YC in W;lia. }
assert(Re:YaR en h target).
{ apply(YrQ en hp h target);[apply(YeU s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YC9 s hp target b len Tr Seg);unfold YC in W;lia. }
assert(Qe:YN3 en h target key).
{ destruct Q as[Z|(Alloc&Pre&Apart)].
- left;unfold Yep,Yl;rewrite Old;[exact Z|].
pose proof(YC9 s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(YgHT en fin h log target key hp rv owns peers Me He(proj2 Span)Je C Re Qe Tab Key Val Ge Ne ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)as(top&row&P&A&Grow&Id&Width&Done&Gf&Keep&Rest).
exists top,row;split;[change(Yn(Yj t)top);rewrite Exit;exact P|].
split;[exact A|split;[lia|split;[exact Id|split;[exact Width|split;[exact(YiL fin t top row Exit Done)|]]]]].
split.
- apply(Ylx fin t top top owns _ Gf(N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
- split.
+intros b len a O Gap W;change(memory(Yj t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YC in W;lia))).
+intros q b len a I Seg W;change(memory(Yj t)a=memory s a);rewrite Exit.
exact(eq_trans(Rest _ _ _ _ I Seg W)(Old a ltac:(specialize(Below _ _ _(or_intror I)Seg);unfold YC in W;lia))).
Qed.
End QbU7.
Module QbU8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import QbU7 QGL QbB QaD QT QU QaE QQ QN Qat Qau Qae QcN Qad QaK Qbi QaxK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Theorem YgHX {F}(s t:state 64 F)hp log target key ret owns peers:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->YaR s hp target ->YN3 s hp target key ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yq target)]) ->Ya s(strlit "key")key ->Ydd s hp owns(target::peers) -> (forall q,List.In q peers ->Yq target<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yq row=Yq target/\Yau row=Yau target/\ YaR t top row/\Ydd t top owns(row::peers) /\ (forall b len a,owns b len ->YU b len log YP ->YC b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YC b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q Pair K Group Ne Bounds Log Run.
destruct(YaE YBo _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBo in Sel;rewrite evaluate_eqn in Sel;cbn[YEJ evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcZ _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yq target))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yq target))s)in*.
assert(T:Ya u(strlit "inner")(Yq target))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")key)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Gu:Ydd u hp owns(target::peers)).
{ exact(Ylx s u hp hp owns _ Group(N.le_refl _)eq_refl eq_refl(fun _ _ _ _ _ _ _=>eq_refl)). }
exact(YgHW u t hp log target key ret owns peers M H Fit J Cap(YiL s u hp target eq_refl Tr) (YeIp s u hp target key eq_refl Q)T Ku Gu Ne Bounds Log Tail).
Qed.
End QbU8.
Module QtF.
Import Base.
Import words.
Import panSem.
Import QaK QoL Qau QlP QAQ Qab QT QJ.
Open Scope N_scope.
Definition YhG {F}(s:state 64 F)hp sources(X:word 64->N->Prop) :=forall row,List.In row sources ->Yau row=32 ->Ybi s hp row/\ forall b len,YV row b len ->X b len.
Lemma YgHY {F}(s:state 64 F)tx hp log kbuf outer sources(X:word 64->N->Prop):YnB s tx hp log kbuf outer sources -> (forall row,List.In row sources ->Yau row=32 ->forall b len,YV row b len ->X b len) ->YhG s hp sources X.
Proof.
intros(_&_&_&_&_&_&_&_& (_&_&Rows&_) &_)Cover row I Width.
exact(conj(proj1(proj1(Rows row I)))(Cover row I Width)).
Qed.
Lemma YgHZ {F}(s t:state 64 F)hp sources X(Y:word 64->N->Prop):YhG s hp sources X ->memaddrs t=memaddrs s ->be t=be s -> (forall b len,X b len ->Y b len) -> (forall row,List.In row sources ->Yau row=32 ->Ycd(YV row)s t) ->YhG t hp sources Y.
Proof.
intros Rows D B More K row I Size;destruct(Rows row I Size)as((Base&Width&Wide&Contents) &Cover).
split;[|intros b len Part;exact(More b len(Cover b len Part))].
refine(conj Base(conj Width(conj Wide _))).
exact(Yma s t hp hp(Yq row)(Yau row)(table_stride row)(table_lanes row)(table_arrays_at row)Contents(N.le_refl _)Width eq_refl D B(K row I Size)).
Qed.
Lemma YgHa {F}(s t:state 64 F)hp sources X:YhG s hp sources X ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t ->YhG t hp sources X.
Proof.
intros R D B Kept;apply(YgHZ s t hp sources X X R D B(fun _ _ W=>W)).
intros row I Size b len a Part W;exact(Kept b len a(proj2(R row I Size)b len Part)W).
Qed.
Lemma YUW {F}(s t:state 64 F)hp sources X:Yj t=Yj s ->YhG s hp sources X ->YhG t hp sources X.
Proof.
intros E R;apply(YgHa s t hp sources X R(f_equal(@memaddrs 64 F)E) (f_equal(@be 64 F)E)).
intros b len a Part W;exact(f_equal(fun z=>memory z a)E).
Qed.
Definition Yde sources b len:=exists row,List.In row sources/\Yau row=32/\YV row b len.
Lemma YgHb {F}(s t:state 64 F)hp sources X(Y:word 64->N->Prop):YhG s hp sources X ->memaddrs t=memaddrs s ->be t=be s -> (forall b len,X b len ->Y b len) ->Ycd(Yde sources)s t ->YhG t hp sources Y.
Proof.
intros Rows D B More Keep;apply(YgHZ s t hp sources X Y Rows D B More).
intros row I Size b len a Part W;apply(Keep b len a);[exists row;auto|exact W].
Qed.
End QtF.
Module QbU9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat Qae Qa0 Qdi QaT Qbl QQ QG QJ Qaf QY Qab Qac QU Qad QT Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg QaP Qag Qg0 Qaq Qcj QG QaJ Qyo Qav QasS QzR Qb2.
Local Abbreviation YhC:=(Yh0 false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QXj Qnk Qdo QatG QatI QoL Qbj Qba Qat Qag QatJ QauY QauZ Qaua Qe6 QkC QPZ QjA.
Example index_set_heap_observer:forallb(YaF YGs QkC.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_index_setter_heap_range {F}storage(initial s en:state 64 F):let allocation:=Yh0 storage in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->YgH s ->reached allocation s setter en ->YgH en.
Proof.
intros allocation M Base Root Range At.
assert(Rel:YV5 allocation s 0).
{ intros p u args body ls sh w R;exact(Ywo initial M Base p u args body ls sh w(reached_trans _ _ _ _ _ _ Root R)). }
refine(YbdS allocation s 0(YJ _ _(proj1 M)_ _ Root) (eq_trans(YQU _ _ _ _ Root)Base)Rel YGs index_set_heap_observer Range ltac:(destruct storage;reflexivity)setter en At eq_refl(N.le_0_l _)).
Qed.
Example index_allocation_keeps_destination storage:forallb(Qag.entry_ok(Yag storage)YPr)(functions guestAst)=true/\ keeps_key(Yag storage)YPr(Yh0 storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.
Theorem builder_index_allocation_updates_row {F}storage(initial s t:state 64 F)hp r buf rv owns:let allocation:=Yh0 storage in let protected:=Yvf owns buf in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->Yau r<=60 ->YaD s hp r ->Yav protected r -> (forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->aligned 3 buf ->w2n buf+64<=dimword 64 ->Ya s(strlit "kb")buf ->FLOOKUP(globals s)(Yag storage)=Some(ValWord(Yq r)) ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YaD t top(YdP r arrays) /\Yav protected(YdP r arrays) /\ (YdP r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\ forall b len x,owns b len ->YC b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros allocation protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(proj1 Ms)as C.
destruct(YeBV storage s t rv C Run)as(en&z&ret&Site&SetRun&End).
destruct(Ye0T storage s en C Site)as(tab&key&val&Table&T&K&V).
rewrite(proj2(Yai _ _(proj1(index_allocation_keeps_destination storage))_ _ _ _ C(proj2(index_allocation_keeps_destination storage))Site)),Name in Table;injection Table as<-.
pose proof(YeBZ storage s en buf C KB Site)as Arg.
destruct(YpP Ybjp allocation s en setter(w2n hp)setter_floor_checked C ltac:(destruct storage;vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Ptr&Grow&Limit).
destruct(builder_index_setter_heap_range storage initial s en M Base Root(ex_intro _ hp(conj H(conj Low(conj Max A))))Site)as(h' &P&_&_&Al).
rewrite Ptr in P;injection P as<-.
assert(Live:YaD en h r).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbJ _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(YhM s hp _ _ _ _ Content L Wide b len Seg)as(_&_&B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Away.
apply(Ye7t storage s en hp buf Ms H Max KB Fit Site a);unfold YC in Cell;unfold YU in Away;lia. }
destruct(YeBa en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit Width Live Apart ltac:(intros b len O;specialize(Bounds b len O);lia)Align Fit T Arg V SetRun)as(top&arrays&Hp&Ag&Span&New&Away&Origin&Words).
exists top,arrays;split;[change(Yn(Yj t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|split;[|split;[exact Away|split]]]]].
- change(YaD(Yj t)top(YdP r arrays));rewrite End;exact New.
- destruct Origin as[Same|NewArrays];[left;exact Same|right;lia].
- intros b len x O Cell Outside;change(memory(Yj t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
apply(Ye7t storage s en hp buf Ms H Max KB Fit Site x);[specialize(Bounds b len(or_introl O));unfold YC in Cell;lia|exact Outside].
Qed.
Import Qaub QlP.
  End QbU9.
Module QbUA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import extra.
Import alignment.
Import Qbc Qey QT QU Qec QCF QnJ QaE Qit Qw8 QeZ QQ Qax Qkm QeL QbL Qaq QjN QN SiteTracker Qlp Qae Qad.
Import QCO.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem YgHc {F}(s y:state 64 F)log tab hp p args:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")tab ->lreach(Yh guestFn_jset)s p y ->YN p(strlit "htab_set")args ->Ya y(strlit "t")tab/\Yyo s y hp log/\mapped y.
Proof.
intros M Hp Hi0 LogFit J Cap T L Hc.
unfold Yn in Hp.
pose proof(proj1 M)as C;unfold Ya in T.
cbn[Yh guestFn_jset body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&S1&_&L)];[ncall E0 Hc|].
destruct(YIh v1 S1)as(ox&oy& ->).
pose proof En1 as(vs1&_&Lk1&_);unfold lookup_code in Lk1;rewrite C in Lk1.
pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock s))z1 _ C Run1)as Data.
injection Data as Mem1 Gl1.
set(x1:=set_var(strlit "old")(panSem.RStruct[ValWord ox;ValWord oy])(set_locals(locals s)z1))in L.
assert(C1:code x1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(Gx1:globals x1=globals s)by exact Gl1.
assert(Mx1:memory x1=memory s)by exact Mem1.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
apply YeE in L;destruct L as[[E0 _]|[L|(x2&E2&L)]];[ncall E0 Hc|exfalso;refine(YkU _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
assert(E2':evaluate(journal_guard,x1)=(None,x2))by(rewrite<-E2;f_equal;f_equal;vm_compute;reflexivity).
destruct(Yd2q x1 x2 _ C1 ltac:(rewrite Gx1;exact Cap)E2')as(-> &n0&N0&Room).
change(w2n n0<YbO)in Room.
apply YmG in L;destruct L as[[E0 _]|(v3&Ev3&_&L)];[ncall E0 Hc|].
destruct(ld1 x1 _ v3 Ev3)as(ad&_& ->).
assert(V3:exists bytes,Val(memory x1 ad)=ValWord bytes)by(destruct(memory x1 ad)as[w];exists w;reflexivity).
destruct V3 as(bytes&V3);rewrite V3 in L.
set(x3:=set_var(strlit "klen")(ValWord bytes)x1)in L.
apply Ygc in L;destruct L as[[E0 _]|(b4&ls4&rt4&v4&z4&En4&Run4&_&_&L)];[ncall E0 Hc|].
pose proof En4 as(vs4&A4&Lk4&_).
cbn[extra.OPT_MMAP eval]in A4;unfold x3 in A4;rewrite YoU in A4;cbn in A4;injection A4 as<-.
unfold lookup_code in Lk4;change(code x3)with(code x1)in Lk4;rewrite C1,Yez in Lk4.
destruct(_&&_)%bool in Lk4;[injection Lk4 as<- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY|++list.ZIP(List.map fst[(strlit "n",One)],[ValWord bytes]))(dec_clock x3))in Run4.
assert(Hn:Ya c4(strlit "n")bytes)by(unfold Ya,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdX c4 z4 bytes v4 C1 Hn Run4)as(p0&Pp&Room4&Lim4& -> &Mem4&G4).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite Gx1,Hp in Pp;injection Pp as<-.
set(stop:=Yab hp bytes)in*.
specialize(Room4 Hi0).
set(x4:=set_var(strlit "kc")(ValWord hp)(set_locals(locals x3)z4))in L.
assert(C4:code x4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C1).
assert(Gx4:globals x4=globals s|+(strlit "heap_ptr",ValWord stop))by(change(globals z4=globals s|+(strlit "heap_ptr",ValWord stop));rewrite G4;change(globals x1|+(strlit "heap_ptr",ValWord stop)=globals s|+(strlit "heap_ptr",ValWord stop));rewrite Gx1;reflexivity).
assert(Mx4:memory x4=memory s)by(change(memory z4=memory s);rewrite Mem4;exact Mx1).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4&_&B4&_).
apply YeE in L;destruct L as[[E0 _]|[L|(x5&E5&L)]];[ncall E0 Hc| |].
{ destruct(call_leaf _ _ _ _ _ L)as(E0&_);ncall E0 Hc. }
assert(Lkc:eval x4(Var Local(strlit "kc"))=Some(ValWord hp))by(cbn[eval];unfold x4;lk;reflexivity).
assert(Lkl:eval x4(Var Local(strlit "klen"))=Some(ValWord(n2w(w2n bytes))))by(rewrite n2w_w2n;cbn[eval];unfold x4,x3;lk;reflexivity).
rewrite YGa in Lim4,Hi0.
pose proof(copy_call_range x4 x5 _ _ _ hp(w2n bytes)C4 Lkc Lkl ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)E5)as W5.
assert(G5:globals x5=globals x4).
{ exact(Qlp.globals_check_sound _ YB0(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "kc");Var Local(strlit "key");Var Local(strlit "klen")])eq_refl x4 x5 None C4 E5). }
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(C5:code x5=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E5)C4).
assert(Lt5:FLOOKUP(locals x5)(strlit "t")=Some(ValWord tab))by(rewrite(kl _ _(strlit "t")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;exact T).
assert(Lo5:FLOOKUP(locals x5)(strlit "old")=Some(panSem.RStruct[ValWord ox;ValWord oy]))by(rewrite(kl _ _(strlit "old")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;reflexivity).
assert(Lk5:FLOOKUP(locals x5)(strlit "kc")=Some(ValWord hp))by(rewrite(kl _ _(strlit "kc")_ E5 ltac:(vm_compute;reflexivity));unfold x4;lk;reflexivity).
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
assert(J5:FLOOKUP(globals x5)(strlit "journal")=Some(ValWord log))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J).
assert(N5:FLOOKUP(globals x5)(strlit "journal_n")=Some(ValWord n0))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-Gx1;exact N0).
apply YmG in L;destruct L as[[E0 _]|(v6&Ev6&_&L)];[ncall E0 Hc|].
pose proof(Yd2r x5 log n0 J5 N5)as Es;change(eval x5 Yd2p=Some v6)in Ev6;rewrite Es in Ev6;injection Ev6 as<-.
set(slot:=YhD log n0)in*.
set(x6:=set_var(strlit "r")(ValWord slot)x5)in L.
destruct(YeVH log n0 LogFit Room)as(SE&SH);fold slot in SE,SH.
assert(SL:w2n log<=w2n slot)by lia.
assert(I6:jinv x6 s tab ox hp slot log oy(globals x5)).
{ unfold jinv,x6;lk;split;[exact Lt5|split;[exact Lo5|split;[exact Lk5|split;[reflexivity|]]]].
split;[reflexivity|split;[exact C5|split;[exact(eq_trans D5(eq_trans D4 D1))|split;[exact(eq_trans B5(eq_trans B4 B1))|]]]].
intros a Low _;change(memory x5 a=memory s a);rewrite(W5 a(or_introl Low));rewrite Mx4;reflexivity. }
jst I6 L Hc x7 E7 0 SL SH LogFit.
jst I6 L Hc x8 E8 8 SL SH LogFit.
jst I6 L Hc x9 E9 16 SL SH LogFit.
jst I6 L Hc x10 E10 24 SL SH LogFit.
apply YeE in L;destruct L as[[E0 _]|[L|(xi&Ei&L)]];[ncall E0 Hc|apply YJp in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|].
pose proof I6 as(Lt&_&_&_&G&Cx&Dx&Bx&Mo).
assert(N10:FLOOKUP(globals x10)(strlit "journal_n")=Some(ValWord n0))by(rewrite G;exact N5).
pose proof(YeVI x10 xi n0 N10 Ei)as ->.
apply YeE in L;destruct L as[[E0 _]|[L|(xr&_&L)]];[ncall E0 Hc| |apply YJp in L;[ncall L Hc|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
split;[exact Lt|split;[exact Mo|split;[exact Cx|exact(eq_trans Dx(proj2 M))]]].
Qed.
End QbUA.
Module QbUB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbU9 QbUA Qpa QT QU Qav QL7 QzA QaE QTX QbNY QQ QjA Qfe Qfj Qaq QJ Qaxm QoL QT4 QaK QN Qat Qau SiteTracker QDe Qae Qba Qfk QcN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Local Abbreviation hs:=(Yh guestFn_htab_set).
Lemma YgHd {F}(s en:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->reached js s hs en ->exists top,Yn en top/\w2n hp<=w2n top<=w2n Yy.
Proof.
intros C H Lim At.
assert(Check:excludes_site YmH YmR js=true)by(vm_compute;reflexivity).
refine(YnQ js s(w2n hp)C _ YGs index_set_heap_observer ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))_ _ At eq_refl).
intros p u args R Here.
pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _ C Check R)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
Theorem YgHe {F}(s:state 64 F)log hp r:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->YaR s hp r ->Ya s(strlit "t")(Yq r) ->w2n log+YP<=w2n(Yq r) ->YBL js s log.
Proof.
intros M H Lim J Cap Tr T Floor.
split.
2:{ intros en At;destruct(YfwI false true s en(proj1 M)At)as(Bad&_);discriminate. }
intros en At.
destruct(YgHd s en hp(proj1 M)H Lim At)as(top&Pt&Grow&Max).
destruct(YfwI false false s en(proj1 M)At)as(_&site&y&args&ls&rt&L&Call&Enter& ->).
pose proof(YC9 s hp r(Yq r)88 Tr(or_introl(conj eq_refl eq_refl)))as(_&_&End0).
destruct(YgHc s y log(Yq r)hp site args M H Lim ltac:(pose proof(w2n_lt hp);lia)J Cap T L Call)as(Ty&Frame&My).
destruct(targ js s site y(YfwE false)args(proj1 journal_targs)L Call)as(rest& ->).
pose proof(YeTr y(YfwE false)(strlit "t")rest _ ls rt ltac:(cbn;tauto)(proj1 My)Enter)as Tc.
assert(Te:Ya(set_locals ls(dec_clock y))(strlit "t")(Yq r)).
{ unfold Ya in*;rewrite Tc;exact Ty. }
pose proof(YJ3 s hp log r Tr Floor)as Apart.
assert(TrY:YaR y hp r).
{ eapply(YeU s y hp r Tr(YbJ _ _ _ _(Yaa _ _ _ _ L)) (QTX.reached_byte_order _ _ _ _(Yaa _ _ _ _ L))).
intros b len a Seg W;pose proof(YC9 s hp r b len Tr Seg)as(_&_&End).
pose proof(Apart log YP b len(conj eq_refl eq_refl)Seg)as Gap.
unfold YU in Gap;unfold YC in W;apply Frame;lia. }
destruct TrY as((Base&Width&Wide&Live) &Link).
assert(Ready:Ybi y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(Yma y y hp top _ _ _(table_lanes r)_ Live Grow Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
assert(TrE:YaR(set_locals ls(dec_clock y))top r)by(exact(Yij y(set_locals ls(dec_clock y))top r eq_refl eq_refl eq_refl(conj Ready Link))).
destruct Enter as(vs&_&Lookup&_);rewrite(proj1 My)in Lookup.
destruct(Y2K vs ls rt Lookup)as(_&key&value&_&_&K&V).
exists top,r,key,value;refine(conj TrE(conj Pt(conj Max(conj Te(conj K(conj V(conj Floor _))))))).
lia.
Qed.
End QbUB.
Module QbUC.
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
Import QaD QT QU Qav QaN QkC Qbp QbNY QQ QaWV Qax QJ Qab QN Qdz QKw Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Permutation.
Import lemmas.
Local Lemma YgHf {F} writer(s en:state 64 F):code s=Yi ->reached(Yh guestFn_alloc)s(update_body writer)en ->False.
Proof.
intros C At.
assert(Check:forallb(YaF(YfwF writer)writer_family)(functions guestAst)=true)by(destruct writer;vm_compute;reflexivity).
pose proof(YaU _ _ Check(Yh guestFn_alloc)s _ _ C ltac:(destruct writer;vm_compute;reflexivity)At)as Bad.
destruct writer;discriminate Bad.
Qed.
Local Lemma YgHg {F} writer(s en:state 64 F)k sh args q vs body ls rt val z:code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)(strlit "alloc")vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->reached(DecCall k sh(strlit "alloc")args q)s(update_body writer)en ->reached q(set_var k val(set_locals(locals s)z))(update_body writer)en.
Proof.
intros C A L E R.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(a&u&Step&Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(ws&W&B&_)end;rewrite A in W;injection W as<-;rewrite L in B;injection B as<- <- _.
- unfold lookup_code in L;rewrite C,Yez in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exfalso;eapply YgHf;[|exact Rest];exact C.
- match goal with H:evaluate _=_|-_=>first[rewrite E in H;injection H as<- <-;exact Rest|rewrite H in E;injection E as -> ->;exact Rest]end.
Qed.
Lemma YgHh {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->exists en fin,mapped en/\locals en=locals s|+(strlit "v",ValWord hp) /\globals en=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yy/\memaddrs en=memaddrs s/\be en=be s/\ (forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(YeIZ,en)=(None,fin) /\Yj t=Yj fin/\ (forall writer u,reached YIW s(update_body writer)u ->reached YeIZ en(update_body writer)u).
Proof.
intros M H Fit Run;unfold YIW in Run.
destruct(YR5 _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Call&_&Body& ->).
assert(Route:forall writer u,reached YIW s(update_body writer)u ->reached(Seq value_store(Seq YeIZ(panLang.Return(panLang.Const(n2w 0))))) (set_var(strlit "v")val(set_locals(locals s)z))(update_body writer)u).
{ intros writer u At;exact(YgHg writer s u _ _ _ _ _ _ _ _ _ _(proj1 M)Args Look Call At). }
injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(YdX entry z(n2w 32)val(proj1 M)eq_refl Call)as(p&P&Room&Limit& -> &Mem&G).
change(Yn s p)in P;unfold Yn in H,P;rewrite H in P;injection P as<-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaE value_store _ _ _ _ eq_refl Body)as(en&Store&Rest).
destruct(YaE YeIZ _ _ _ _ eq_refl Rest)as(fin&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybm _ _ _ _ Store)as(L&Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&Byte&_);destruct(evaluate_invariants _ _ _ _ Call)as(D' &_&Byte' &_).
exists en,fin;split;[exact(YI _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(Ys6 b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|].
split;[exact Write|split;[reflexivity|]].
intros writer u At.
destruct(Ya5 _ _ _ _(Route writer u At))as[(Bad&_)|(p&a&Step&Deep)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- destruct(Ya5 _ _ _ _ Deep)as[(Bad&_)|(q&c&S&_)];[destruct writer;discriminate Bad|inversion S].
- unfold b in Store;assert(en=a)by congruence;subst a.
destruct(Ya5 _ _ _ _ Deep)as[(Bad&_)|(q&c&S&Dp)];[destruct writer;discriminate Bad|].
inversion S;subst;[exact Dp|].
destruct(Ya5 _ _ _ _ Dp)as[(Bad&_)|(w&d&Z&_)];[destruct writer;discriminate Bad|inversion Z].
Qed.
End QbUC.
Module QbUD.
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
Import QbUB QbUC QT QU QaE Qbp QbNY QQ QIe QJ Qaxm QoL QT4 QaK QN Qat Qau QKw Qae Qfk QcN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Lemma YgHi {F} writer(s u:state 64 F)r value key target query val:mapped s ->Ya s target(Yq r) ->Ya s query key ->Ya s val value ->reached(YeIX target query val)s(update_body writer)u ->exists ls,Ya(set_locals ls(dec_clock s))(strlit "t")(Yq r) /\ reached js(set_locals ls(dec_clock s))(update_body writer)u.
Proof.
intros M T K V Run.
destruct(Ya5 _ _ _ _ Run)as[(Bad&_)|(a&b&Step&Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&Lookup&_)end.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,K,V;rewrite T,K,V in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(js,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
eexists;split;[|exact Rest];reflexivity.
Qed.
Theorem YgHj {F}(s t:state 64 F)log hp r addr ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->YaR s hp r ->Ya s(strlit "inner")(Yq r) ->Ya s(strlit "key")addr ->w2n log+YP<=w2n(Yq r) ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->YBL YIW s log.
Proof.
intros M H Fit J Cap Tr T K Floor Run.
destruct(YgHh s t hp ret M H Fit Run)as(y&fin&My&Loc&G&Span&Dom&Byte&Old&_&_&Route).
set(top:=Yab hp(n2w 32))in*.
assert(Hy:Yn y top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(TrY:YaR y hp r).
{ refine(YeU s y hp r Tr Dom Byte _).
intros b len x Seg W;pose proof(YC9 s hp r b len Tr Seg)as(_&_&End).
unfold YC in W;apply Old;lia. }
destruct TrY as((Base&Width&Wide&Live) &Link).
assert(Ready:Ybi y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(Yma y y hp top _ _ _(table_lanes r)_ Live ltac:(lia)Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
assert(P:forall ls,Ya(set_locals ls(dec_clock y))(strlit "t")(Yq r) ->YBL js(set_locals ls(dec_clock y))log).
{ intros ls Te;refine(YgHe(set_locals ls(dec_clock y))log top r My Hy(proj2 Span)_ _(Yij y(set_locals ls(dec_clock y))top r eq_refl eq_refl eq_refl(conj Ready Link))Te Floor).
- change(FLOOKUP(globals y)(strlit "journal")=Some(ValWord log));rewrite G,FLOOKUP_UPDATE;exact J.
- change(FLOOKUP(globals y)(strlit "journal_cap")=Some(ValWord(n2w YbO)));rewrite G,FLOOKUP_UPDATE;exact Cap. }
assert(Origin:forall writer u,reached YIW s(update_body writer)u ->exists ls,Ya(set_locals ls(dec_clock y))(strlit "t")(Yq r) /\ reached js(set_locals ls(dec_clock y))(update_body writer)u).
{ intros writer u At;refine(YgHi writer y u r hp addr(strlit "inner")(strlit "key")(strlit "v")My _ _ _(Route writer u At));unfold Ya;rewrite Loc,FLOOKUP_UPDATE;[exact T|exact K|reflexivity]. }
split;intros u At.
- destruct(Origin false u At)as(ls&Te&Deep);exact(proj1(P ls Te)u Deep).
- destruct(Origin true u At)as(ls&Te&Deep);exact(proj2(P ls Te)u Deep).
Qed.
End QbUD.
Module QbUE.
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
Import QaD QbUD QU QaE Qbp QbNY QQ QbB QJ Qaxm QN Qau QGL QKw Qae QcN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgHk {F}(s t:state 64 F)log hp r addr ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->YaR s hp r ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yq r)]) ->Ya s(strlit "key")addr ->w2n log+YP<=w2n(Yq r) ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->YBL Yru s log.
Proof.
intros M H Fit J Cap Tr Pair K Floor Run.
destruct(YaE YBo _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(Route:forall writer x,reached Yru s(update_body writer)x ->reached YIW u(update_body writer)x).
{ intros writer x At.
destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(a&b&Step&Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(p&c&S&D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord ?v)|-_=>cbn[YEJ eval]in W;rewrite Pair in W;change(Some(ValWord(n2w 0))=Some(ValWord v))in W;injection W as<- end.
change(reached(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))))c(update_body writer)x)in D.
destruct(Ya5 _ _ _ _ D)as[(Bad&_)|(q&d&Z&_)];[destruct writer;discriminate Bad|inversion Z].
- assert(b=u)by congruence;subst b;exact Rest. }
unfold YBo in Sel;rewrite evaluate_eqn in Sel;cbn[YEJ evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcZ _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yq r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yq r))s)in*.
assert(T:Ya u(strlit "inner")(Yq r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")addr)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(YgHj u t log hp r addr ret M H Fit J Cap(Yij s u hp r eq_refl eq_refl eq_refl Tr)T Ku Floor Tail)as(Sets&Deletes).
split;intros x At;[exact(Sets x(Route false x At))|exact(Deletes x(Route true x At))].
Qed.
End QbUE.
Module QbUF.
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
Import QaD QbU5 QbU7 Qez QT Qag QU Qa7 QaE QQ QaxK QaK QN Qat Qau QGL QF7 Qae QcN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Theorem YgHl {F}(s t:state 64 F)hp log target key valuekey ret owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->YaR s hp target ->YN3 s hp target key ->Ya s(strlit "outer")(Yq target) ->Ya s(strlit "addr")key ->Ydd s hp owns(target::peers) -> (forall q,List.In q peers ->Yq target<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->Ya s(strlit "key")valuekey ->eval s YEJ=Some(ValWord(n2w 1)) ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->exists top row src,Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Yq row=Yq target/\Yau row=Yau target/\ Yq src=hp/\Yau src=32/\YaR t top src/\ Ydd t top owns(src::row::peers) /\ (forall q,List.In q(row::peers) ->Yq src<>Yq q) /\ (forall b len a,owns b len ->YU b len log YP ->YC b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YC b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.
destruct(YaE YBo _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBo in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yqr,s)=(None,u))in Sel.
destruct(YgHU s u hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Sel)as(h&row&src&Ptr&A&Grow&Id&Width&Addr&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y7O k ->keeps_key k Ydx Yqr=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Table)Checked;exact(Yap _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
destruct(YgHW u t h log src valuekey ret owns(row::peers) (YI _ _ _ _ Sel M)Ptr(proj2 Grow)ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Gu Nu ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Tail)as(top&updated&Pt&At&Span&Eq&W&Rt&Gt&Keep' &Rest').
exists top,row,updated;split;[exact Pt|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End QbUF.
Module QbUG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzT Qui QFj Qas QU Qvx Qxr QaE QAQ Qng QII QGU QQ Qb4f Qab QaxI QKX Qax6 QFL Qau QaxU QaxH QGL QbTz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
  Definition YG3 {F}(en:state 64 F)tx(floor:word 64)log kb address lo items hp outer registry count:=FLOOKUP(globals en)journal_key=Some(ValWord count) /\ w2n floor<=w2n hp/\Yq outer=address/\ YnB en tx hp log kb outer registry/\ Yty en log(w2n count)(Yw9 en tx address registry) /\ Yyw en log(w2n count)outer registry/\ YlN en log(w2n count)hp outer/\YYs en tx log(w2n count)hp registry/\ YTh lo registry/\ (forall ptr,Ygu registry ptr ->exists q,List.In q items/\Yq q=ptr) /\ (eval en YEJ=Some(ValWord(n2w 1)) \/exists src,List.In src registry/\Yau src=32/\ FLOOKUP(locals en)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yq src)])).
Theorem YgHm {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in mapped s ->G s ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->evaluate(YeIk,s)=(Some(panSem.Return ret),t) ->exists en fin hp outer registry count,(YF7 s ->YF7 en) /\Yj en=Yj s/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YG3 en tx prior log kb address lo items hp outer registry count/\ evaluate(Yru,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros G R M Gs Rs Before After Addr Key Table Run.
pose proof Rs as(reg& (count&Count&Cap& (hp&outer&registry&Eq&Grow&Id&Live&Ptr&Keys&Inner) &Targets&_&_&_&Cover) &Low).
subst address.
pose proof Live as(_&_&_&_&_&_&_&_& (Row&_) &Owned).
destruct(YeIl s t hp outer registry target ret M Row Owned Table Addr Run)as(en&fin&Frame&Exit&Loc&Body&Choice).
exists en,fin,hp,outer,registry,count;split.
{ intros Width value Read;apply Width;rewrite Loc in Read by discriminate;exact Read. }
split;[exact Frame|].
split;[change(mapped(Yj en));now rewrite Frame|].
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)|].
split;[exact(YcX s en bs pl rows n bo arr tx prior log kb(Yq outer) (BuilderKeyBuffer buf)msg fence first lo items Before After Frame Rs)|].
split;[unfold Ya;rewrite Loc by discriminate;exact Addr|].
split;[unfold Ya;rewrite Loc by discriminate;exact Key|].
split;[unfold Ya;rewrite Loc by discriminate;exact Table|].
split;[|exact(conj Body Exit)].
unfold YG3.
assert(J:Yty s log(w2n count)(Yw9 s tx(Yq outer)registry)).
{ intros i I;destruct(Targets i I)as(tab&key&old&A&B&C&T).
exists tab,key,old;refine(conj A(conj B(conj C _))).
destruct T as[T|[T|T]];[now left|right;now left|right;right;exact(proj2(Eq tab)T)]. }
refine(conj _(conj Grow(conj eq_refl(conj _(conj _(conj _(conj _(conj _(conj _(conj _ Choice)))))))))).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals s);exact Count.
- exact(YeJQ s en tx hp log kb outer registry Frame Live).
- change(Yty(Yj en)log(w2n count)(Yw9(Yj en)tx(Yq outer)registry));rewrite Frame;exact J.
- change(Yyw(Yj en)log(w2n count)outer registry);rewrite Frame;exact Ptr.
- change(YlN(Yj en)log(w2n count)hp outer);rewrite Frame;exact Keys.
- change(YYs(Yj en)tx log(w2n count)hp registry);rewrite Frame;exact Inner.
- intros p H;exact(Low p(proj1(Eq p)H)).
- intros p H;exact(Cover p(proj1(Eq p)H)).
Qed.
End QbUG.
Module QbUH.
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
Import panProps.
Import QbUB QbUD QT QU Qav QCO QaE QAQ Qfl Qbp QbNY QQ QOg QJ Qaxm QoL QT4 QaK QN Qat Qau QF7 Qfk QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Lemma YgHn {F} writer(s u:state 64 F):code s=Yi ->reached YeGi s(update_body writer)u ->False.
Proof.
intros C At.
assert(Check:forallb(YaF(YfwF writer)YT6)(functions guestAst)=true)by(destruct writer;vm_compute;reflexivity).
pose proof(YaU _ _ Check YeGi s _ _ C ltac:(destruct writer;vm_compute;reflexivity)At)as Bad.
destruct writer;discriminate Bad.
Qed.
Theorem YgHo {F}(s t:state 64 F)tx hp log buf r prior addr:mapped s ->YnB s tx hp log buf r prior ->Ya s(strlit "outer")(Yq r) ->Ya s(strlit "addr")addr ->evaluate(Yqr,s)=(None,t) ->YBL Yqr s log/\ (forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros M(_&_&Base0&Al&H&Fit&J&Cap& (Tr&Floor&_) &_)T K Run.
unfold Yqr in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGi,s))as[[res|]y]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGW s y(strlit "inner")hp(fun _ _=>False) []M H Base0 Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Hy&Align&Span&Name&_).
pose proof(YI _ _ _ _ Alloc M)as My.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Route:forall writer u,reached Yqr s(update_body writer)u ->reached YeGh y(update_body writer)u).
{ intros writer u At.
destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(a&b&Step&Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- exfalso;exact(YgHn writer _ _(proj1 M)Rest).
- assert(b=y)by congruence;subst b;exact Rest. }
split.
2:{ intros k Ne;rewrite(kl _ _ k _ Run ltac:(vm_compute;reflexivity));exact(Loc k Ne). }
assert(TrY:YaR y hp r).
{ refine(YeU s y hp r Tr Dom Byte _).
intros b len x Seg W;pose proof(YC9 s hp r b len Tr Seg)as(_&_&End).
unfold YC in W;apply Old;lia. }
destruct TrY as((Base&Width&Wide&Live) &Link).
assert(Ready:Ybi y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(Yma y y hp top _ _ _(table_lanes r)_ Live ltac:(lia)Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
assert(P:forall ls,Ya(set_locals ls(dec_clock y))(strlit "t")(Yq r) ->YBL js(set_locals ls(dec_clock y))log).
{ intros ls Te;refine(YgHe(set_locals ls(dec_clock y))log top r My Hy(proj2 Span)_ _(Yij y(set_locals ls(dec_clock y))top r eq_refl eq_refl eq_refl(conj Ready Link))Te Floor).
- change(FLOOKUP(globals y)(strlit "journal")=Some(ValWord log));rewrite G by(cbn;tauto);exact J.
- change(FLOOKUP(globals y)(strlit "journal_cap")=Some(ValWord(n2w YbO)));rewrite G by(cbn;tauto);exact Cap. }
assert(Origin:forall writer u,reached Yqr s(update_body writer)u ->exists ls,Ya(set_locals ls(dec_clock y))(strlit "t")(Yq r) /\ reached js(set_locals ls(dec_clock y))(update_body writer)u).
{ intros writer u At;refine(YgHi writer y u r hp addr(strlit "outer")(strlit "addr")(strlit "inner")My _ _ Name(Route writer u At));unfold Ya;rewrite Loc by discriminate;[exact T|exact K]. }
split;intros u At.
- destruct(Origin false u At)as(ls&Te&Deep);exact(proj1(P ls Te)u Deep).
- destruct(Origin true u At)as(ls&Te&Deep);exact(proj2(P ls Te)u Deep).
Qed.
End QbUH.
Module QbUI.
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
Import Qa8 Qau QaK Qbk QaL Qad QT QU QQ QN Qhl Qab QaT QJ Qat Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawu.
Import lemmas.
Import Qdj Qit QaE QZ QaP.
Import QF7 QcN Qor Qxr QoK Qj1 Qfk QN0 QOg QaxP QQy QaxQ.
Theorem YgHp {F}(s t:state 64 F)hp log outer prior key owns peers:let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in sourceBase<=w2n hp ->aligned 3 hp ->Ydd s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->YaR s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->owns log YP -> (Yep s(Yq outer) \/YpU(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)) ->mapped s ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")key ->YhN s(Yq outer)bits(Ygu prior) ->evaluate(Yqr,s)=(None,t) ->exists top row src,Yq src=hp/\Yau src=32/\Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\Yq row=Yq outer/\ YaR t top row/\YhN t(Yq row)bits(Ygu(src::prior)) /\YW6 t row(src::prior) /\Yau row=Yau outer/\YaR t top src/\Yep t(Yq src) /\ Yav(fun b n=>b=log/\n=YP)row/\Yav(fun b n=>b=log/\n=YP)src/\Yav(YV row)src/\ Ya t(strlit "inner")(Yq src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold Yqr in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGi,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGW s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)as(Loc&G&Keep&next&src&Ptr&A&Grow&Name&Addr&Width&_&Ready&Others&Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Old:forall b n x,YV outer b n ->YC b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(Yjm s hp outer b n Row Seg);unfold YC in Cell;lia. }
assert(Q:Yep mid(Yq outer) \/YpU(Yq outer)next(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Z|Q].
- left;unfold Yep,Yl in*;rewrite(Old(Yq outer)88);[exact Z|left;auto|].
pose proof(Yjm s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yav(fun b n=>b=log/\n=YP)outer).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:Yav(fun b n=>b=log/\n=YP)src).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:Yao mid(Yq src)24(n2w 0))by(rewrite Addr;exact(YeIj s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeJ4 mid next src Ready Z)as(Src&Empty&_).
assert(Apart:Yav(YV src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(YeJ5 mid t next log outer src prior key(YrQ mid hp next outer(YeU s mid hp outer Row Dom Byte Old)ltac:(lia))Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)Outside Q(YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width(YYI s mid hp outer _ _ Row Dom Old Owned)Run)as(top&row&P&Align&Size&Id&R&O&I&W&Linked&E&Out&Pair).
destruct(Ydi mid t None _ _ Run)as(fn&ls&rt&rv&fin&_&_&_&Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold Ya;rewrite Locals,Addr;exact Name|intros k Ne;rewrite Locals;apply Loc;exact Ne].
Qed.
End QbUI.
Module QbUJ.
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
Import panProps.
Import QaD QbUH QbUD Qez QT Qag QU Qa7 QaE QAQ Qbp QbNY QQ QJ Qaxm QaxK QT4 QaK QN Qau QDe QGL QbUI QF7 QKw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Theorem YgHq {F}(s t:state 64 F)tx hp log buf r prior addr key ret:mapped s ->YnB s tx hp log buf r prior ->Ya s(strlit "outer")(Yq r) ->Ya s(strlit "addr")addr ->YN3 s hp r addr ->Ya s(strlit "key")key ->eval s YEJ=Some(ValWord(n2w 1)) ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->YBL Yru s log.
Proof.
intros M Dir T K Query KV Guard Run.
destruct(YaE YBo _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(Route:forall writer x,reached Yru s(update_body writer)x ->reached Yqr s(update_body writer)x \/reached YIW u(update_body writer)x).
{ intros writer x At.
destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(a&b&Step&Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- left;destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(p&c&S&D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord _)|-_=>rewrite Guard in W;injection W as<- end.
exact D.
- assert(b=u)by congruence;subst b;right;exact Rest. }
unfold YBo in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yqr,s)=(None,u))in Sel.
destruct(YgHo s u tx hp log buf r prior addr M Dir T K Sel)as((Sets&Dels) &Loc).
destruct Dir as(_&_&Base&Al&H&Fit&J&Cap& (R&L&_) &O).
pose proof(YC9 s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_&_&Header).
set(P:=fun(b:word 64)(n:N)=>b=log/\n=YP).
assert(G:Ydd s hp P[r]).
{ split;[intros q[<-|[]];exact(conj(proj1 R)(YJ3 s hp log r R L))|intros q p[<-|[]][<-|[]];congruence]. }
destruct(YgHp s u hp log r prior addr P[]Base Al G ltac:(intros c len[-> ->];lia)R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)as(top&row&src&Created&_&Ptr&_&Grow&_&_&_&_&_&Ready&_&_&_&_&Name&_).
assert(Stable:forall k,Y7O k ->keeps_key k Ydx Yqr=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Table)Checked;exact(Yap _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
destruct(YgHj u t log top src key ret(YI _ _ _ _ Sel M)Ptr(proj2 Grow)ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Ready Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)ltac:(rewrite Created;lia)Tail)as(VS&VD).
split;intros x At.
- destruct(Route false x At)as[A|A];[exact(Sets x A)|exact(VS x A)].
- destruct(Route true x At)as[A|A];[exact(Dels x A)|exact(VD x A)].
Qed.
End QbUJ.
