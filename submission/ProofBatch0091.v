From Candidate Require Import ProofBatch0082 ProofBatch0084 ProofBatch0083 ProofBatch0081 ProofBatch0000 ProofBatch0042 ProofBatch0066 ProofBatch0001 ProofBatch0035 ProofBatch0054 ProofBatch0005 ProofBatch0090 ProofBatch0077 ProofBatch0006 ProofBatch0016 ProofBatch0019 ProofBatch0067 ProofBatch0022 ProofBatch0003 ProofBatch0007 ProofBatch0009 ProofBatch0023 ProofBatch0047 ProofBatch0043 ProofBatch0064 ProofBatch0014 ProofBatch0004 ProofBatch0015 ProofBatch0027 ProofBatch0024 ProofBatch0030 ProofBatch0018 ProofBatch0028 ProofBatch0058 ProofBatch0010 ProofBatch0057 ProofBatch0041 ProofBatch0063 ProofBatch0062 ProofBatch0026 ProofBatch0012 ProofBatch0034 ProofBatch0036 ProofBatch0055 ProofBatch0051 ProofBatch0075 ProofBatch0013 ProofBatch0056 ProofBatch0011 ProofBatch0045 ProofBatch0037 ProofBatch0046 ProofBatch0040 ProofBatch0044 ProofBatch0059 ProofBatch0073 ProofBatch0031 ProofBatch0072 ProofBatch0061 ProofBatch0089 ProofBatch0088 ProofBatch0008 ProofBatch0065 ProofBatch0053 ProofBatch0086 ProofBatch0087 ProofBatch0076 ProofBatch0074 ProofBatch0069 ProofBatch0039 ProofBatch0038 ProofBatch0049 ProofBatch0078 ProofBatch0080 ProofBatch0071 ProofBatch0029 ProofBatch0017 ProofBatch0025 ProofBatch0032 ProofBatch0033 ProofBatch0020 ProofBatch0021 ProofBatch0052 ProofBatch0050 ProofBatch0060 ProofBatch0070 ProofBatch0068.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith Relations.Relation_Operators Relations.
From Galette.HOL.src.coretypes Require option.

Module Qy9.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qku QK7 Qyh QUc QTM QCr QBw Qeo Qn1 QG Qai Qxx Qaj Qau QQ QT QN.
Open Scope N_scope.

Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.

Definition Ybk3 {F}(s:state 64 F):=exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\Ytl s b.

Lemma Yg60 {F}(s t:state 64 F)ev rec j:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->
~YbM s t j ->Y7 s ->Ybk3 s ->Ydo s t ev rec.
Proof.
intros M Fr Gap L Run Work NC _(pc & b & Pc & Fetch & child & Active & Short).
unfold YD in Active;rewrite(proj1(proj1 L))in Active;injection Active as <-.
destruct(Ynt s t j(proj1 M)Run Work)as[Clean|(p & u & byte & h & P0 & B0 & Call & W & End & _)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(YatK(Ybj(Ya2 s)pc)u ev rec b M Fr Gap L Short Fetch Call)as Seen.
exact(YqN s u t ev rec(f_equal(@Yx _)End)Seen).
Qed.

Definition YqC {F}(s t:state 64 F)j:=YfoX s t j /\
(YbM s t j \/ ~Ybk3 s).
End Qy9.

Module QpU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYb Qfc QW2 QZg QWv Qc5 Qeo Qap Qy9 QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QaQ QdH QbU Qag Qaf QpM QMk QMC Qah Qce QUc QBw.
Open Scope N_scope.
Definition YjN4 {F}(en:state 64 F)msg addr :=
forall te count,Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word count ->count<>n2w 0 ->
forall entry,reached YaX en Ycy entry ->forall site s f args b ls rt,
reached Ycy entry site s ->YJ site f args ->YbdN f=true ->f<>strlit "keccak256" ->
QJ.entry_call s f args b ls rt ->YeI b(set_locals ls(dec_clock s))addr.
End QpU.

Module QdsE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QcK QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Open Scope N_scope.

Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import asm.
Import extra.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import Qch7 Qaf5 Qajr QabE Qxl Qd1 Qer Qd6 QeN Qbr QaV Qagw QHj Qcf Qbv QB3 Qam Qa2 ProtectedGlobal Qik QjF Qao Qni QdX Qom QO6 QMz Qag.
Import QBq Qe4 QeK QEi Qwe Qat Qbh Qaeg QaiW Qac QiU QaB Qav QiT Qdz QbV.
Lemma YgEp {F} root(start origin s t:state 64 F)ev rec key q rv:
let node:=DecCall key quad(strlit "stack_pop")[]q in
mapped start ->YG ev ->w2n rec+104<=w2n ev ->reached root start node s ->
Yi2 origin s ev rec ->evaluate(node,s)=(Some(panSem.Return rv),t) ->
exists x z,reached root start q x /\Yi2 origin x ev rec /\spendable x ev=spendable s ev /\
evaluate(q,x)=(Some(panSem.Return rv),z) /\Yl t=Yl z.
Proof.
intros node M Fr Gap At Live E.
destruct(YeE root start s t _ _ _ _ _ rv At E)as(vs & p & ls & rt & val & mid & last & A & Look & _ & Run & Visit & Tail & End & _).
assert(Enter:QJ.entry_call s(strlit "stack_pop")[]p ls rt)by(exists vs;split;[exact A|split;[exact Look|exact(YaoT _ _ _ _ _ _ _ _ E)]]).
assert(Here:YJ node(strlit "stack_pop")[])by exact(conj eq_refl eq_refl).
pose proof(Ydbr root start origin ev rec node(strlit "stack_pop")[]M Fr Gap eq_refl Here s p ls rt _ mid At Live Enter Run I)as B.
pose proof(YbKw root start ev rec(spendable s ev)M Fr node(strlit "stack_pop")[]eq_refl Here s p ls rt _ mid At(conj(proj1(proj1(proj1 Live)))eq_refl)Enter Run I)as(_ & Bal).
exists(set_var key val(set_locals(locals s)mid)),last;split;[exact Visit|split;[exact(YCq origin mid _ ev rec eq_refl B)|split;[exact Bal|exact(conj Tail End)]]].
Qed.
Definition Yfbz f:=Ydv(map strlit["stack_pop";"pc_add"])f.
Import QajI.
Lemma YloR wide:Yj7(Ydbx wide)Yfbz(Ycb0 wide)=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import QOG.
Lemma YloS {F} wide(origin s x t:state 64 F)ev rec cur gas rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YD s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YauD wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached(YayO wide)s(Ycb0 wide)x ->Yi2 origin x ev rec ->
evaluate((Ycb0 wide),x)=(Some(panSem.Return rv),t) ->spendable t ev=spendable x ev.
Proof.
intros M Fr Gap Ev Len Gas Bound Align Roof At Live E.
set(P:=fun y:state 64 F=>Yi2 origin y ev rec /\spendable y ev=spendable x ev).
assert(T:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D _ _(B & A);split;[exact(YCq origin u v ev rec D B)|].
unfold spendable,Qbh.Ybh,Yj;rewrite(f_equal fst D:memory v=memory u);exact A. }
assert(Helpers:forall site f args,Yfbz f=true ->YJ site f args ->YcC(YayO wide)s P site f args).
{ intros site f args H Here u p ls rt r z Hit(B & Bal)Enter Run Good.
assert(S:Ydbv f=true)by(apply Ymf in H;destruct H as[<-|[<-|[]]];reflexivity).
assert(N:Yyp f=true)by(apply Ymf in H;destruct H as[<-|[<-|[]]];reflexivity).
split;[exact(Ydbr(YayO wide)s origin ev rec site f args M Fr Gap S Here u p ls rt r z Hit B Enter Run Good)|].
exact(proj2(YbKw(YayO wide)s ev rec(spendable x ev)M Fr site f args N Here u p ls rt r z Hit(conj(proj1(proj1(proj1 B)))Bal)Enter Run Good)). }
assert(W:forall q,(Ydbx wide)q=true ->YdX(YayO wide)s P q).
{ intros q Mark u r v Hit(B & Bal)Step Good.
destruct(Yhdv wide origin s ev rec cur gas M Fr Gap Ev Len Gas Bound Align Roof q Mark u r v Hit B Step Good)as(K & G).
exact(conj K(eq_trans G Bal)). }
exact(proj2(Yzp(YayO wide)s P T Yfbz Helpers M(Ydbx wide)W
(Ycb0 wide) (YloR wide)x _ t At(conj Live eq_refl)E I)).
Qed.




Import QaCF.
Local Opaque evaluate Yi guestAst.
Lemma YhYJ {F}(s:state 64 F) (base:word 64)args p ls rt:
mapped s ->QJ.entry_call s(strlit "charge_with_memory")(panLang.Const base::args)p ls rt ->
FLOOKUP ls(strlit "base")=Some(ValWord base).
Proof.
intros M Enter.
apply(Ydv7 s(strlit "charge_with_memory")(panLang.Const base)args(strlit "base")base
[(strlit "start",quad);(strlit "size",quad)]One(Yh guestFn_charge_with_memory)One p ls rt
(proj1 M)eq_refl eq_refl ltac:(vm_compute;reflexivity)Enter).
Qed.

Theorem Yloy {F} wide(s t:state 64 F)ev rec cur gas rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yi2 s s ev rec ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YauD wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate((YayO wide),s)=(Some(panSem.Return rv),t) ->spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Gap Live Len Gas Fund Align Roof E.
pose proof E as FirstRun;rewrite Yhdu in FirstRun.
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
destruct(YgEp(YayO wide)s s s t ev rec(strlit "start")(Yhc8 wide)rv M Fr Gap
ltac:(rewrite <-Yhdu;apply reached_root)Live FirstRun)as(x & z & At1 & L1 & Bal1 & End1 & Z1).
destruct(YgEp(YayO wide)s s x z ev rec(strlit "value")(Yfbu wide)rv M Fr Gap
At1 L1 End1)as(y & u & At2 & L2 & Bal2 & End2 & Z2).
unfold Yfbu in End2,At2.
destruct(YaB(YfbC wide) (Ycb0 wide)y u rv eq_refl End2)as(after & Charge & End).
assert(Visit:reached(YayO wide)s(Ycb0 wide)after)by(eapply reached_child;[exact At2|apply seq_right_run;exact Charge]).
unfold YfbC in Charge.
destruct(YbI _ _ _ _ _ Charge I)as(vs & pc & ls & rt & val & mid & A & Look & Exec & _ & ->).
lazymatch type of Charge with evaluate(panLang.Call _ _ ?args,_) =_=>set(argv:=args)in * end.
assert(Enter:QJ.entry_call y(strlit "charge_with_memory")argv pc ls rt)by(exists vs;split;[exact A|split;[exact Look|eapply Yaw0;exact Charge]]).
pose proof(path_mapped _ _ _ _ M At2)as My.
pose proof(Yhc9 s y mid ev rec argv pc ls rt _ My Fr Gap L2 Enter Exec I)as B3.
pose proof(YloS wide s s _ u ev rec cur gas rv M Fr Gap Ev Len Gas Fund Align Roof Visit
(YCq s mid _ ev rec eq_refl B3)End)as Bal3.
destruct(YbDW y argv pc ls rt My Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
assert(Three:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)))by(eapply YhYJ;[exact My|exact Enter]).
rewrite Three in Base;injection Base as <-.
destruct L2 as(B & Buf & Arena).
pose proof(proj1(YeIW(set_locals ls(dec_clock y))mid val ev rec(n2w 3)
a b c d h i j k My Fr Buf(proj1(proj1 B))Arena Three Start Size Exec))as Pay.
change(spendable mid ev+3<=spendable y ev)in Pay.
change(spendable u ev=spendable mid ev)in Bal3.
change(spendable(Yl t)ev+3<=spendable s ev);rewrite Z1,Z2;change(spendable u ev+3<=spendable s ev);lia.
Qed.
End QdsE.

Module QaSz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Q7J Qsg Q2A.
Import QGu QiU.
Import QHj QuN QahV QgZ Que QCW QgS.
Import QI4 QbGs.
Import QaiE QMz QbQ Qaw.
Import Qrd QdsE QBq QZ1.
Import QEB QajI.
Import QOG.
Theorem Yhdt {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:
w2n b=Y3Q wide ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yi2 s s ev rec ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->YauD wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
Ysm s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr Gap Live Len Gas Cap Al Limit(pc & z & rv & Pc & Fetch & Grade & Body & End).
set(en:=YaY(Ybj(Ya2 s)pc)(w2w b))in Body.
assert(Route:exists cost,YfR(w2w b:word 64)dispatcher=Some(cost,Some(YkV(YeI0 wide)))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;apply YaW5. }
destruct Route as(cost & R);destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
pose proof(YaW4 wide)as Fn.
destruct(Yakn _ _ en z rv(proj1 M) (YwS _ _ Fn)Body)as(v & last & E & Mem & G).
pose proof(Yloy wide(set_locals FEMPTY(dec_clock en))last ev rec cur gas v M Fr Gap Live Len Gas Cap Al Limit E)as Debit.
change(spendable(Yl t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qbh.Ybh,Yj;rewrite Mem;exact Debit.
Qed.

Theorem Ylox {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:
w2n b=Y3Q wide ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yi2 s s ev rec ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
Ysm s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof. intros;eapply(Yhdt wide s t b price ev rec cur gas);eauto;now left. Qed.
End QaSz.

Module QcYW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR QsD Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QBw QMz QbQ.
Import QCr QmK QaSz QEB Qga.
Theorem Yi8d wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YLa start ->Ygw start ->reached QG.entry_call start Ycc s ->
mapped s ->Yoc s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->
Ysm(dec_clock s)t e ->source_work YI YU(dec_clock s)=Some j ->
~YbM(dec_clock s)t j ->YeSL wide(dec_clock s) ->
Yys d s=Some n ->exists depth,YaBl depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem Input.
pose proof(proj1 Mem)as Fetch.
destruct(Ycga _ _(YeAu input ctxt s0 k D Banks Sites s At On Tick))
as(ev & rec & tail & origin & stack & Live & Nest & Spill & _).
pose proof Live as((Es & Rs & _) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(YhG start M0(Yad _ _ _ D)(YhK _(proj1 M0)Sites))as(U & P).
pose proof(YlZ start s Ycc 0 M0(Yad _ _ _ D)U P eq_refl At(N.le_0_l _))as Arena.
destruct(YhdD wide(dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next & Watch).
destruct Next as((Et & Rt & _) & _).
destruct(YHh(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct Fetch as(addr & Pc0 & B0).
set(byte:=(n2w(Y3Q wide):word 8)).
assert(ByteCast:(w2w byte:word 64)=n2w(Y3Q wide))by(destruct wide;reflexivity).
rewrite <-ByteCast in B0.
assert(Em:Ybd s)by exact(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:YZq(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YDe(dec_clock s)t j q(proj1 M)Run Work Event).
- pose proof Event as(pc & z & rv & Pc & Fetch & _).
assert(Byte:w2n b=w2n byte)by exact(Yj3(dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
assert(ByteEq:w2n b=Y3Q wide)by(destruct wide;exact Byte).
destruct(proj2 Mem ev Es)as(Buf0 & Al & Checked).
destruct(Yezv wide(dec_clock s)ev rec Fr(proj1 Live)Buf0 Al Checked)as(cur & gas & Len & Gas & Cap & Align & Roof).
pose proof(Yhdt wide(dec_clock s)t b q ev rec cur gas ByteEq M Fr Gap
(conj(conj Live(fun _ _=>eq_refl))(conj Buf0 Arena))Len Gas Cap Align Roof Event)as Debit.
unfold YZq;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YbXV(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+ exfalso;destruct Event as(pc & z & ex & Pc & Fetch & _);destruct Keep as(p & u & P0 & Raise).
rewrite Pc in P0;injection P0 as <-;pose proof(YbX1(Ybj(Ya2(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
pose proof(Yj3(dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;assert(w2n byte<>253)by(destruct wide;discriminate);lia.
+ unfold YZq;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YbZp(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
exact(Yb4b(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input).
Qed.

Theorem YfB0 wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YLa start ->Ygw start ->reached QG.entry_call start Ycc s ->
mapped s ->Yoc s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->
Ysm(dec_clock s)t e ->source_work YI YU(dec_clock s)=Some j ->
~YbM(dec_clock s)t j ->Y6f wide(dec_clock s) ->
Yys d s=Some n ->exists depth,YaBl depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem.
exact(Yi8d wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC
(YgF3 wide(dec_clock s)Mem)).
Qed.

Theorem YiT5 wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YLa start ->Ygw start ->reached QG.entry_call start Ycc s ->
mapped s ->Yoc s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->
Ysm(dec_clock s)t e ->source_work YI YU(dec_clock s)=Some j ->
~YbM(dec_clock s)t j ->YdZ7 wide(dec_clock s) ->
(forall ev,YD s ev ->Yab s ev /\Ydp s ev) ->
Yys d s=Some n ->n<=200000001 ->exists depth,YaBl depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Fetch Placed Input Limit.
apply(YfB0 wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC);[|exact Input].
split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as[Buf Align].
exact(conj Buf(YloI s ev d n Active Align Input Limit)).
Qed.
End QcYW.

Module QagP.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QQ QiV.
Import QQK.
Import Qbjh QY9.
Import QFm QSU QbF QHG.
Import QRs Qcc.
Definition Yf2o {F} root(start:state 64 F) (credit:N):=
(forall s t b k,reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->
evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->
Ysm(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/ b=n2w 91) ->Yeb6 s) /\
(forall s t b,reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->
evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->YaDl b=true ->
YbYS(dec_clock s)t b ->Ydug(Yl s)) /\
(forall s t e n,reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->
evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->Ysm(dec_clock s)t e ->
YcEJ e ->Yfv s n ->n<=credit ->exists m,Yfv t m /\m<n).
Lemma YiT0 {F} root(start:state 64 F)credit:Yf2o root start credit ->YazX root start credit.
Proof.
intros(Basic & Rejected & Other)s t n Site M On Fuel Pot Bound Run Active.
destruct(QaH.YaQ YI YU(dec_clock s))as(j & W).
destruct(YHh(dec_clock s)t j Run W)as[Clean|Live].
{ exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Clean Logic.I Pot Bound). }
destruct(YfPE(dec_clock s)t j(proj1 M)Run W)as[Cleanup|[(b & k & Returned)|(b & k & h & Failed & Path)]].
- exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Cleanup Logic.I Pot Bound).
- destruct(classical_dec(b=n2w 0 \/ b=n2w 91))as[Known|Rest].
+ exact(Yftf s t b k n(proj1 M)Known(Yftg s Live(Basic s t b k Site M On Fuel Run Active Returned Known))Pot Returned).
+ apply(Other s t(opcode_returned b k)n Site M On Fuel Run Active Returned);[split;[exact(YgVK(dec_clock s)t b k Returned)|tauto]|exact Pot|exact Bound].
- destruct(YaDl b)eqn:B.
+ apply(YgcL(dec_clock s)t b n(proj1 M) (YfVb(Yl s)Live(Rejected s t b Site M On Fuel Run Active B Path))).
* exact(YOs s(dec_clock s)n eq_refl eq_refl Pot).
* exact B.
* exact Path.
+ exact(Other s t(opcode_failed b k h)n Site M On Fuel Run Active Failed B Pot Bound).
Qed.
End QagP.

Module Q2q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR QsD Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QBw QMz QbQ.
Import QCr QmK QaSz QEB Qga.
Import QcYW QagP Qxd Qjw QnM.
Import Submission.
Import Challenge NatE SubmissionModel.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QQ QiV.
Import QQK.
Import Qbjh QY9.
Import QFm QSU QbF QHG.
Import QRs Qcc.
Definition Ycfo {F}(s t:state 64 F):=exists wide j,
source_work YI YU(dec_clock s)=Some j /\~YbM(dec_clock s)t j /\
YdZ7 wide(dec_clock s) /\forall ev,YD s ev ->Yab s ev /\Ydp s ev.
Definition Yf2p {F} root(start:state 64 F) (credit:N):=
(forall s t b k,reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->
evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->
Ysm(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/ b=n2w 91) ->Yeb6 s) /\
(forall s t b,reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->
evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->YaDl b=true ->
YbYS(dec_clock s)t b ->Ydug(Yl s)) /\
(forall s t e n,reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->
evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->Ysm(dec_clock s)t e ->
YcEJ e ->Yfv s n ->n<=credit ->~Ycfo s t ->exists m,Yfv t m /\m<n).
End Q2q.

Module Qahq.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QOG QhQ QN QT QmJ Qob Qhw QeT QZ1 QajI QQ Qay Qa1 QaK Qca Qek QaSz QEB Qbp QI4 QSC Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.










Import QgZ Qrd Que QaE QZ QCr Q2q QbA QcK Qbh QQK Q3D QcWQ.




Definition Ylol {F} (s:state 64 F)(b:word 8):=
exists ev wide a c d h,YD s ev /\w2n b=Y3Q wide /\
fst(evaluate(Yh guestFn_stack_pop,Yl s))=Some(panSem.Return(YiK a c d h)) /\
w2n(Y8(memory s)ev 32)<w2n(Yhb a c d h)+(if wide then 32 else 1) /\ wide=true /\ dimword 64+w2n(Y8(memory s)ev 40)<w2n(Yhb a c d h)+32.



Import QJ QiV QFm Qek QaQ Qaa Qbj Qa1.
End Qahq.

Module Qahj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR QsD Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QBw QMz QbQ.
Import QCr QmK QaSz QEB Qga.
Import QcYW QagP Qxd Qjw QnM.
Import Submission.
Import Challenge NatE SubmissionModel.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QQ QiV.
Import QQK.
Import Qbjh QY9.
Import QFm QSU QbF QHG.
Import QRs Qcc.
Import QbA Q2q QmK QCr QY.
Definition YkX8 {F} root(start:state 64 F)credit:=forall s t e n,
reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->
evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->Ysm(dec_clock s)t e ->
YcEJ e ->Yfv s n ->200000001<n<=credit ->Ycfo s t ->
(exists ev,YD s ev /\w2n(Y8(memory s)ev 64)=18446744073709551615) ->
exists m,Yfv t m /\m<n.
Theorem YlQ9 input ctxt s0 k credit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YLa start ->Ygw start ->Yf2p QG.entry_call start credit ->
YkX8 QG.entry_call start credit ->Yf2o QG.entry_call start credit.
Proof.
intros D start Banks Sites(Basic & Rejected & Other)Saturated;split;[exact Basic|split;[exact Rejected|]].
intros s t e n At M On Tick Run End Event Case Pot Bound.
destruct(classic(Ycfo s t))as[Aligned|Miss];[|exact(Other s t e n At M On Tick Run End Event Case Pot Bound Miss)].
destruct(proj1(Y0e s n)Pot)as(d & Read).
pose proof Aligned as(wide & j & Work & NC & Fetch & Placed).
destruct(classic(exists ev,YD s ev /\w2n(Y8(memory s)ev 64)=18446744073709551615))as[Full|Room].
- destruct(N.le_gt_cases n 200000001)as[Low|High].
+ destruct(YiT5 wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Fetch Placed Read Low)as(depth & Check).
unfold YaBl in Check;destruct(Yys depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply Y0e;exists depth;exact Next|now apply N.ltb_lt].
+ exact(Saturated s t e n At M On Tick Run End Event Case Pot(conj High Bound)Aligned Full).
- assert(Ready:Y6f wide(dec_clock s)).
{ split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as(Buf & len & Len & Align);split;[exact Buf|].
unfold YJA;apply andb_true_iff;split.
- apply N.eqb_eq;unfold Y8,Yj in *;change(w2n(theWord(memory s(ev+n2w 32)%w))mod 32=0);now rewrite Len.
- apply N.ltb_lt;change(w2n(Y8(memory s)ev 64)<18446744073709551615).
assert(NotFull:w2n(Y8(memory s)ev 64)<>18446744073709551615)by(intro Eq;apply Room;now exists ev).
pose proof(w2n_lt(Y8(memory s)ev 64));change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(YfB0 wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Ready Read)as(depth & Check).
unfold YaBl in Check;destruct(Yys depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply Y0e;exists depth;exact Next|now apply N.ltb_lt].
Qed.
End Qahj.

Module Qahk.
Import QEv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QcL QFR QA3 Q8Z Qek QDH Qlg Qbh QkS QiV Qbj Qa1 Qcc Qbq Qaw QcEC QbK QEA QQ Qaj Qau QJ Qaf Qaa QN QT QU QKR Qac Qcy QbE Qa5 QbF QdX QaQ Qab Qadt QY9 Qq1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcB QdC QcfS.
Import Qb8 Qp2 QHv Qpf QbS QaE Qcf QY QxF.
Import Qs9 Qadk Qku QJR Q2q.
Definition YgSe {F} root(start:state 64 F)credit:=
forall s t e n,reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->
evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->Ysm(dec_clock s)t e ->
YSd e ->YSm e=false ->YR0 e=false ->
Yfv s n ->n<=credit ->~Ycfo s t ->exists m,Yfv t m /\m<n.

Theorem YhGT input ctxt s0 k credit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YLa start ->Ygw start ->YgSe QG.entry_call start credit ->
Yf2p QG.entry_call start credit.
Proof.
intros D start Banks Sites Other.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YhG start M0(Yad _ _ _ D)(YhK _(proj1 M0)Sites))as(U & P).
assert(Fields:forall s,reached QG.entry_call start Ycc s ->Yoc s ->clock s<>0 ->
YaN2 s /\YbBQ s /\Y7 s /\Ybd s).
{ intros s Hit On Tick.
destruct(YeAu input ctxt s0 k D Banks Sites s Hit On Tick)
as(ev & rec & tail & root & stack & Live & Nest & Spill & _).
assert(Head:YerH s)by(exists ev,rec,tail,root,stack;auto).
pose proof(YlZ start s Ycc 0 M0(Yad _ _ _ D)U P eq_refl Hit(N.le_0_l _))as Arena.
split;[|split;[|split;[exact Arena|exact(YeD input ctxt s0 k QG.entry_call Ycc s(strlit "evm_empty")D Hit(or_introl eq_refl))]]].
- intros child r older Ch;destruct(Ydqh s child r older Ch)as(d & I);apply YeGC.
exact(proj1(Ydun s d child r older Head I)).
- intros child r older Ch;destruct(Ydqh s child r older Ch)as(d & I).
destruct Arena as(hp & fp & sp & Ptr & Ord);apply(Yg95 s child r older hp fp sp Ptr Ord).
exact(proj2(proj2(Ydun s d child r older Head I)hp fp sp Ptr)). }
split;[|split].
- intros s t b j Hit M On Tick _ _ _ _ ev rec tail Ch.
exact(Yag3 ev rec tail(proj1(Fields s Hit On Tick)ev rec tail Ch)).
- intros s t b Hit M On Tick _ _ _ _.
destruct(Fields s Hit On Tick)as(Geo & _ & _ & Empty).
apply(YgDo(Yl s)M Empty).
intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(YrG(Yl s)s _ _ _ eq_refl Ch)).
- intros s t e n Hit M On Tick Run Active _ _ Pot Bound NoStore.
destruct(Fields s Hit On Tick)as(Geo & Ops & Arena & Empty).
refine(Ygkr s t n M Empty Geo(fun _ _ _=>Ops) (fun _ _ _=>conj Ops Arena)_ Run Pot).
intros event Step Need Push Imm Input;exact(Other s t event n Hit M On Tick Run Active Step Need Push Imm Input Bound NoStore).
Qed.
End Qahk.

Module QcGr.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qww.
Import Qaop Qau7 Qs1 QajP.
Import Qavr Qas6 QbM4.
Local Opaque guestAst Yi evaluate.
Definition Yem1(p:prog 64)f:=
YbXq f || bool_decide(f=strlit "mpt_fail") ||bool_decide(p=YaAk).
Example decoder_writer_sites:site_writer_check YckG(fun _ _=>false)Yem1 decoder_body=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Theorem Yinn input ctxt s0 k site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site s ->YJ site(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->
(forall q u g xs body loc sh,reached b(set_locals ls(dec_clock s))q u ->YJ q g xs ->
List.In g YbXr ->QJ.entry_call u g xs body loc sh ->YeI body(set_locals loc(dec_clock u))addr) ->
YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter Floor Rlp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
apply(YcBF YckG(fun _ _=>false)Yem1 decoder_body en addr decoder_writer_sites).
- intros q u g xs body loc sh Visit Call Class Entry;unfold Yem1 in Class;repeat rewrite Bool.orb_true_iff in Class.
destruct Class as[[Read|Fail]|Clear].
+ unfold YbXq in Read;apply existsb_exists in Read as(name & In & Eq);apply bool_decide_spec in Eq;subst;exact(Rlp _ _ _ _ _ _ _ Visit Call In Entry).
+ apply bool_decide_spec in Fail;subst g.
assert(Fn:FLOOKUP Yi(strlit "mpt_fail")=Some([(strlit "code",One)],(Yh guestFn_mpt_fail,One)))by(vm_compute;reflexivity).
pose proof Entry as(_vs & _ & Lu & _);pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ en C _ _ Visit)Fn Lu)as ->.
apply(YcBF(fun _ _=>false)(fun _ _=>false)(fun _ _=>false) (Yh guestFn_mpt_fail) (set_locals loc(dec_clock u))addr eq_refl);intros;discriminate.
+ apply bool_decide_spec in Clear;subst q;destruct Call as[Name Args];change(strlit "memzero"=g)in Name;subst g;subst xs.
exact(YfMU start s u site args _ ls rt body loc sh addr M Base At Here Enter Visit Entry Floor).
- intros a e u dst v Visit Class Dest Val;unfold YckG in Class;apply Bool.orb_true_iff in Class as[Fixed|Lane].
+ apply existsb_exists in Fixed as(i & Inside & Eq);apply bool_decide_spec in Eq;subst a.
destruct(YbIn start s u site args _ ls rt i e v(proj1 M)
(YZB input ctxt s0 k D)At Here Enter Visit Val)as(w & ->).
exact(YfM4 _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i Inside)Floor Dest).
+ apply Bool.andb_true_iff in Lane as[Eq Scalar];apply bool_decide_spec in Eq;subst a.
destruct(YbyA e u v Scalar Val)as(w & ->);split;[|exact Logic.I].
pose proof(Yb1o start s site args _ ls rt M Base At Here Enter e u dst Visit Dest);intro Eq;subst;lia.
- intros;discriminate.
Qed.
End QcGr.

Module QcGs.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qww.
Import Qaop Qau7 Qs1 QajP.
Import Qavr Qas6 QbM4.
Import Qc5 QcGr Qcr Qjb QbV.
Local Opaque guestAst Yi evaluate.
Definition Ye2s:=Eval vm_compute in
List.filter YY2(subs(Yh guestFn__rlp_validate_items_body)++subs(Yh guestFn_rlp_list_to_slices)).


Definition YhlQ(q:prog 64):=match q with
|Store _ _=>negb(existsb(fun p=>bool_decide(p=q))Ye2s)
|StoreByte _ _=>true|_=>false end.
Definition YinR:=Eval vm_compute in grow_preparation 12 YbXr.
Definition Yf8G:=Ydv YinR.
Example rlp_writers_closed:forallb(YaE YhlQ Yf8G)(functions guestAst)=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Lemma YkSM g:List.In g YbXr ->Yf8G g=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition Ye2u {F}(en:state 64 F)addr:=forall a e u dst v,
List.In(Store a e)Ye2s ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v).
Theorem Yink input ctxt s0 k site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site s ->YJ site(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->
Ye2u(set_locals ls(dec_clock s))addr ->YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Safe.
apply(Yinn input ctxt s0 k site s args b ls rt addr D At Here Enter High).
intros q u g xs body loc sh Visit Call In Entry.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ start Cs _ _ At)as C.
pose proof Enter as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code L)as ->.
set(en:=set_locals ls(dec_clock s))in *;pose proof(YN _ en C _ _ Visit)as Cu.
pose proof(Yeh _ _ rlp_writers_closed u g xs body loc sh Cu Entry(YkSM g In))as Checked.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Call Entry)as AtBody.
split.
- intros a e st dst v Hit Dest Val.
pose proof(YaT _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit)as Listed.
cbn[YhlQ]in Listed;apply Bool.negb_false_iff in Listed;apply existsb_exists in Listed as(p & Ip & Eq).
apply bool_decide_spec in Eq;subst p;exact(Safe a e st dst v Ip(Yn _ _ _ _ _ _ AtBody Hit)Dest Val).
- intros a e st dst Hit;pose proof(YaT _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit);discriminate.
Qed.
End QcGs.

Module QcYX.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qww.
Import Qaop Qau7 Qs1 QajP.
Import Qavr Qas6 QbM4.
Import Qc5 QcGr Qcr Qjb QbV.
Local Opaque guestAst Yi evaluate.

Import QcGs Qbk Qbwq QHn QGQ Qbby QaJ.
Definition push_locals:list(varname*shape):=[(strlit "after",One);(strlit "end",One);(strlit "top",One)].
Lemma Yj6c {F}(en:state 64 F)addr:
code en=Yi ->YaEG push_locals en ->YcYp en addr ->
YeI Yaca en addr.
Proof.
intros C Loc Room;unfold Yaca.
apply(Yf1q en _ _ _ _ push_locals[]24 addr C);try reflexivity.
- exact Loc.
- intros h I;contradiction.
- exact(scratch_room en(n2w 24)addr C Room).
Qed.
Definition YgIU:=Eval vm_compute in List.filter YY2(subs Yc7L).
Definition Yc3a(q:prog 64):=match q with Store a(Var Local k)=>
match YyK(strlit "rec")a with Some _=>Ydv(map strlit["after";"end";"top"])k|_=>false end|_=>false end.
Definition Ybbw(q:prog 64):=match q with DecCall k One f[Const n]_ =>
bool_decide(k=strlit "rec") && bool_decide(f=strlit "scratch_alloc") && (w2n n=?24)|_=>false end.
Definition YinG:=Eval vm_compute in grow_preparation 12[strlit "decode_account_from_leaf"].
Definition YemY:=Ydv YinG.
Example parser_push_cut:
forallb(cut_entry Ybbw Yc3a YemY)(functions guestAst)=true /\
Ye0 Ybbw Yc3a YemY decoder_body=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;auto.
Qed.
Import QaU.
Example push_bindings:YeS Ybbw decoder_body=[Yaca].
Proof. vm_compute;reflexivity. Qed.
Example marked_push_stores:forallb Yc3a YgIU=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdXR:=Eval vm_compute in List.filter YY2(subs(Yh guestFn_rlp_list_to_slices)).
Example parser_store_partition:Ye2s=YgIU++YdXR.
Proof. reflexivity. Qed.
Theorem Yinw {F}(en:state 64 F)addr:
code en=Yi ->
(forall x,reached decoder_body en Yaca x ->YaEG push_locals x /\YcYp x addr) ->
(forall a e u dst v,List.In(Store a e)YdXR ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)) ->
Ye2u en addr.
Proof.
intros C Push Slices a e u dst v Listed Visit Dest Value;rewrite parser_store_partition in Listed.
apply in_app_or in Listed as[Ip|Ip];[|exact(Slices _ _ _ _ _ Ip Visit Dest Value)].
assert(Bad:Ye0 Ybbw Yc3a YemY(Store a e)=false).
{ cbn[Ye0 Ybbw];assert(W:Yc3a(Store a e)=true)by(exact((proj1(forallb_forall _ _))marked_push_stores _ Ip)).
now rewrite W. }
destruct(Yft _ _ _(proj1 parser_push_cut)_ _ _ _ C(proj2 parser_push_cut)Bad Visit)as(q & x & K & At & R).
pose proof(Yc9 Ybbw _ _ _ _ C At K)as Pick;rewrite push_bindings in Pick;destruct Pick as[<-|[]];destruct(Push x At)as(Sh & Room).
exact(proj1(Yj6c x addr(YN _ _ C _ _ At)Sh Room)a e u dst v R Dest Value).
Qed.
End QcYX.

Module QdsF.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qww.
Import Qaop Qau7 Qs1 QajP.
Import Qavr Qas6 QbM4.
Import Qc5 QcGr Qcr Qjb QbV.
Local Opaque guestAst Yi evaluate.

Import QcGs Qbk Qbwq QHn QGQ Qbby QaJ.

Import alist.
Import QcYX QnV Qoe QaP Qa3 QEY QaU.
Definition push_shape x sh:=match tab_find push_locals x with Some expected=>bool_decide(sh=expected)|None=>true end.
Lemma YgIS {F}(s:state 64 F)x sh v:YaEG push_locals s ->
push_shape x sh=true ->shape_of v=sh ->YaEG push_locals(set_var x v s).
Proof.
intros P Ty <- y sy w Y Found;cbn[set_var set_locals locals]in Found;rewrite FLOOKUP_UPDATE in Found.
destruct(decide _)as[->|_];[injection Found as <-;unfold push_shape in Ty;rewrite Y in Ty;now apply bool_decide_spec in Ty|exact(P _ _ _ Y Found)].
Qed.
Lemma YgIR {F} p(s t:state 64 F)r:
shape_checked p=true ->YaEG push_locals s ->evaluate(p,s)=(r,t) ->resumes r ->YaEG push_locals t.
Proof.
intros Check P Run Ok x sh v X V.
pose proof(YaKV x p Check s t r Run Ok)as Same;unfold YH3 in Same;rewrite V in Same.
destruct(FLOOKUP(locals s)x)as[w|]eqn:Old;[injection Same as ->;exact(P _ _ _ X Old)|discriminate].
Qed.
Lemma Yj6a {F} p(s u:state 64 F)q:
shape_checked p=true ->decls_good push_shape p=true ->YaEG push_locals s ->
lreach p s q u ->YaEG push_locals u.
Proof.
intros S D P R;assert(I:shape_checked q=true /\decls_good push_shape q=true /\YaEG push_locals u).
{ induction R as[|a st b fin Visit IH Edge];[auto|destruct IH as(C & G & Ts)].
destruct Edge;cbn[shape_checked decls_good]in C,G;try discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply YgIS;eauto]].
- apply andb_true_iff in G;apply andb_true_iff in C;tauto.
- apply andb_true_iff in G as[_ G];apply andb_true_iff in C as[K C];split;[exact C|split;[exact G|exact(YgIR _ _ _ _ K Ts H Logic.I)]].
- apply andb_true_iff in G;apply andb_true_iff in C;destruct(negb _);tauto.
- auto.
- split;[exact C|split;[exact G|apply(YgIR _(dec_clock s0)_ _ C Ts H2);destruct H3 as[->| ->];exact Logic.I]].
- destruct dst as[[sc nm]|];try destruct sc;discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply(YgIS(set_locals(locals s0)u));eauto]].
} tauto.
Qed.
Definition YgIM(d:funname*(list(varname*shape)*(prog 64*shape))):=
match collect_sites Ybbw(fst(snd(snd d)))with[]=>true|_=>YbZJ push_shape d &&shape_checked(fst(snd(snd d)))end.
Example push_owners:forallb YgIM(functions guestAst)=true.
Proof. vm_compute;destruct(excluded_middle_informative(One=One));congruence. Qed.
Theorem YinH {F}(en x:state 64 F):
code en=Yi ->reached decoder_body en Yaca x ->YaEG push_locals x.
Proof.
intros C Hit;destruct(YNI _ _ _ _ Hit)as[Inside|(site & s & f & args & b & ls & rt & At & Here & Entry & Inside)].
- pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ Ybbw Inside eq_refl)as Bad;change(List.In Yaca[])in Bad;contradiction.
- pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ Ybbw Inside eq_refl)as Mark.
pose proof(YN _ _ C _ _ At)as Cs.
destruct Entry as(vs & Args & Look & Clock);unfold lookup_code in Look;rewrite Cs in Look.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_ && _)%bool eqn:OK in Look;[injection Look as <- <- <-|discriminate Look].
pose proof((proj1(forallb_forall _ _))push_owners _(guest_table_in f _ Fn))as Owner.
unfold YgIM in Owner;cbn[fst snd]in Owner;destruct(collect_sites Ybbw body);[contradiction|].
apply andb_true_iff in Owner as[G Shape];apply andb_true_iff in G as[Body Params].
refine(Yj6a body _ x Yaca Shape Body _ Inside).
intros key sy v T L;cbn[set_locals locals]in L.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in L;destruct(ALOOKUP _ _)as[w|]eqn:A;[injection L as ->|discriminate].
apply ALOOKUP_In in A;apply List.in_rev in A;apply andb_true_iff in OK as[_ OK];apply bool_decide_spec in OK.
pose proof((proj1(forallb_forall _ _))Params _(zip_shapes ps vs key v OK A))as K.
change(push_shape key(shape_of v)=true)in K;unfold push_shape in K;rewrite T in K;now apply bool_decide_spec in K.
Qed.

Definition Yinu {F}(en:state 64 F)addr:=
(forall x,reached decoder_body en Yaca x ->YcYp x addr) /\
(forall a e u dst v,List.In(Store a e)YdXR ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)).
Theorem Yinv {F}(en:state 64 F)addr:
code en=Yi ->Yinu en addr ->Ye2u en addr.
Proof.
intros C[Room Slices];apply(Yinw en addr C);[|exact Slices].
intros x At;split;[exact(YinH en x C At)|exact(Room x At)].
Qed.
End QdsF.

Module QdsG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qiz Qae QJU Qa3 QEY QaU QQ QN QJ Qaf Qao Qaa Qaj QHn QbV QbU Qab QnV QEg Qro QLN QcA Qdw QG.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Definition Yc9U(q:prog 64):=match q with
|Store(Op Add(Var Local arr::_))e=>bool_decide(arr=strlit "arr") &&
match e with
|Var Local t=>bool_decide(t=strlit "total")
|Op Add[Var Local p;Var Local off]=>bool_decide(p=strlit "p") &&bool_decide(off=strlit "off")
|_=>false end
|_=>false end.
Definition YfOK(d:funname*(list(varname*shape)*(prog 64*shape))):=
match collect_sites Yc9U(fst(snd(snd d)))with
|[]=>true|_=>bool_decide(fst d=strlit "rlp_list_to_slices")end.
Example descriptor_owners:forallb YfOK(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yisc input ctxt initial k root en u de dv dst v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)root en ->
mapped en ->collect_sites Yc9U root=[] ->
Yc9U(Store de dv)=true ->reached root en(Store de dv)u ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->scratchStart<=w2n addr ->
misses_words addr dst(flatten v).
Proof.
intros Decls Origin M NoneAtRoot Mark Hit D V Gap.
destruct(YNI _ _ _ _ Hit)as[Inside|(site & s & f & args & b & ls & rt & At & Here & Entry & Inside)].
- pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ Inside Mark)as E;rewrite NoneAtRoot in E;contradiction.
- pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ Inside Mark)as InBody.
pose proof(YN _ _(proj1 M)_ _ At)as C;pose proof Entry as(vs & _ & Look & _).
unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof((proj1(forallb_forall _ _))descriptor_owners _(guest_table_in f _ Fn))as Owner.
unfold YfOK in Owner;cbn[fst snd]in Owner;destruct(collect_sites Yc9U body);[contradiction|].
apply bool_decide_spec in Owner;subst f;destruct Yldr as(rf & Lk).
destruct(entry2w s _ _ _ _ _ args body ls rt Lk C Entry)as(-> & P & Len & ->).
pose proof(reached_child _ _ _ _ _ _ At(YiBM _ _ _ _ _ _ _ Here Entry))as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(Ylds _ u 0 P Len de dv dst v Me
ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(intros y shape0 argv tl st Within;
destruct(YaBO input ctxt initial k y shape0 argv tl st Decls
(Yn _ _ _ _ _ _ Origin(Yn _ _ _ _ _ _ Re(Yac _ _ _ _ Within))))
as(hp & Ptr & _ & Hi & _);exists hp;split;[exact Ptr|split;[lia|exact Hi]])
Inside D V)as(_ & Below & Scalar).
apply flatten_one;[exact Scalar|intro E;subst addr;change(w2n Yy)with scratchStart in Below;lia].
Qed.
End QdsG.

Module QdsH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbw QN QJ Qaf Qaa QaN QqC QjC QU4 Qdd QqB QdH Qax QiB Qiq Qao Qj5.
Open Scope N_scope.
Import QVl Qmc QabH.
Import Qbby QGQ QG.
Definition YdLe(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example parser_outside_arena_writers:
forallb(YaE YdLe YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yirx {F}(en st:state 64 F)cap:
code en=Yi ->YdS cap(globals en) ->
reached YaX en Yaca st ->YdS cap(globals st).
Proof.
intros Code Init To.
assert(Prior:YbnW en cap 0).
{ intros u sh tail At _;exact(YaGC en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached YaX en p s ->
(YpF p /\YdS cap(globals s)) \/excludes_site YdLe YlE p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(YaiG _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(Ydry en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(Yeh YdLe YlE parser_outside_arena_writers _ _ _ _ _ _ C Enter(YbnA f In)).
+ right;exact(YDk YdLe YlE parser_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_ & Good)|Bad];[exact Good|].
pose proof(YaT _ _ parser_outside_arena_writers _ st _ st(YN _ _ Code _ _ To)Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.
End QdsH.

Module QdsI.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfZ QaB QbL Qad QLN QcA Qae Qdw QU QT QN QJ Qao Qaf QaaY QaX QaC QaJ QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qbwq QZ QMk QbU QbK Qs1 Qaj Qam Qc5.
Local Opaque guestAst Yi.


Import lemmas.
Import QaNp QaQn QbSQ Qafy Qagq Qaa Qa3 Qcr QjK Qi8 Qro QyI.

Import Qblv QXa QYb Q9V Qtg QMC Qby Qt4 Qxf Qab QbV Qau QJh QrW QQ.

Import Qays QaCl QaGX.

Import Qb23 Qtd QdP Qzo.
Definition YciD:=match Yams with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition YdnB:=match YciD with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition YeiF:=match YdnB with Seq(If _(DecCall _ _ _ _ tail)_)_=>tail|_=>Skip end.
Definition YfER:=match YdnB with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition YfE3(k:varname)(i:N):exp 64:=Op asm.Add[Var Local k;Const(n2w i)].
Lemma YfE4 {F}(s:state 64 F)k i hp dst:Ya s k hp ->
eval s(YfE3 k i)=Some(ValWord dst) ->dst=(hp+n2w i)%w.
Proof. intros H E;cbn[YfE3 eval extra.OPT_MMAP]in E;rewrite H in E;cbn in E;
rewrite(proj1 WORD_ADD_0)in E;now injection E. Qed.

Theorem Yk8i input ctxt s0 k en u de dv dst v addr src n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yams en ->Ya en(strlit "code")src ->Ya en(strlit "code_len")n ->
scratchStart<=w2n addr ->lreach Yams en(Store de dv)u ->eval u de=Some(ValWord dst) ->
eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin Src Len High L Dest Value.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(SrcU:Ya u(strlit "code")src)by(unfold Ya;rewrite(YiQ(strlit "code")Yams en _ u eq_refl L);exact Src).
assert(LenU:Ya u(strlit "code_len")n)by(unfold Ya;rewrite(YiQ(strlit "code_len")Yams en _ u eq_refl L);exact Len).
change(lreach(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]YciD)en(Store de dv)u)in L.
apply Yhi in L;destruct L as[[Eq _]|(b & ls & rt & h & z & Entry & Run & Sh & Got & L)];[discriminate Eq|].
destruct(Ya0a h Sh)as[hp ->].
set(x:=set_var(strlit "h")(ValWord hp)(set_locals(locals en)z))in *.
assert(HU:Ya u(strlit "h")hp).
{ unfold Ya;rewrite(YiQ(strlit "h")YciD x _ u eq_refl L);unfold x;cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
assert(To:reached QG.entry_call start YciD x)by
exact(reached_child _ _ _ _ _ _ Origin(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh Got)).
cbn[YciD Yams Yh guestFn_set_code]in L;fold YdnB in L.
apply Yew in L;destruct L as[[Eq _]|[L|(y & Hash & L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ To(seq_right_run _ _ _ _ Hash))as Mid.
apply Yhi in L;destruct L as[[Eq _]|(b1 & ls1 & rt1 & eq & z1 & E1 & R1 & Sh1 & Got1 & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Mid(continuation_run _ _ _ _ _ _ _ _ _ _ _ E1 R1 Sh1 Got1))as ToEq.
set(x1:=set_var(strlit "eq")eq(set_locals(locals y)z1))in *.
cbn[YdnB YciD Yams Yh guestFn_set_code]in L;fold YeiF YfER in L.
apply Yew in L;destruct L as[[Eq _]|[L|(y2 & Cond & L)]];[discriminate Eq| |].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_left_run _ _ _))as IfAt.
apply YFo in L;destruct L as[[Eq _]|(w & Guard & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ IfAt(branch_run _ _ _ _ _ Guard))as Alloc.
destruct(negb(bool_decide(w=n2w 0)))eqn:Choose in Alloc,L;[|sfree L].
apply Yhi in L;destruct L as[[Eq _]|(bs & lsl & rts & sl & zs & Es & Rs & _ & _ & L)];[discriminate Eq|].
destruct(YfwP x1(n2w 16)addr(YN _ _ C0 _ _ Alloc)
(YaBO input ctxt s0 k _ _ _ _ _ D Alloc)High _ _ _ _ _ Es Rs)
as(base & -> & Bound & Apart).
assert(Sl:Ya u(strlit "sl")base).
{ unfold Ya;rewrite(YiQ(strlit "sl")YeiF _ _ u eq_refl L);
cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
unfold YeiF in L;apply Yew in L;destruct L as[[Eq _]|[L|(y3 & _ & L)]];[discriminate Eq| |].
+ destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & _).
change(FLOOKUP(locals u)(strlit "sl")=Some(ValWord dst))in Dest;rewrite Sl in Dest;injection Dest as <-.
change(FLOOKUP(locals u)(strlit "code")=Some v)in Value;rewrite SrcU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|change(w2n(n2w 16:word 64))with 16 in Apart;intro E;subst;lia].
+ apply Yew in L;destruct L as[[Eq _]|[L|(last & _ & L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & _).
pose proof(YfE4 u _ 8 base dst Sl Dest)as ->.
change(FLOOKUP(locals u)(strlit "code_len")=Some v)in Value;rewrite LenU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;change(w2n(n2w 16:word 64))with 16 in Bound,Apart;
rewrite Yq in Apart by lia;lia].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_right_run _ _ _ _ Cond))as Acc.
apply Yhi in L;destruct L as[[Eq _]|(ba & la & ra & va & za & Ea & Ra & Sha & Gota & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Acc(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ea Ra Sha Gota))as Tail.
unfold YfER in L;apply Yew in L;destruct L as[[Eq _]|[L|(after & Copy & L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Cp.
destruct(YdAD input ctxt s0 k(strlit "a")_ after addr D Cp
(YN _ _ C0 _ _ Cp)High Copy)as(base & A & Bound & _).
apply Yew in L;destruct L as[[Eq _]|[L|(last & _ & L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
pose proof(YfE4 _ _ 48 base dst A Dest)as ->.
change(FLOOKUP(locals after)(strlit "h")=Some v)in Value;rewrite HU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;rewrite Yq in High by(change scratchStart with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QdsI.

Module QaaB.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qxx Qph Qfg QpU QYb Q2O Qahq Qahj QcY Qy9 Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QG QnM QkF QtE QeP Qb2 QcB Qau Qaj QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst baselineSubmission YT6.
Import Qao QdH Qj7 Qko QrW QkO QY QG QcGs QYb Qy9 QAV QWv QW2 Qb1 QcY QaE QZ Qmn Qap Qa7 QaL QbU Qbr Qaa Qaf QJ QU QbF Qcy.
Import finite_map.
Import QdsF QcYX QdsG Qbby QGQ Qiz QaU Qau7 Qww Qab.
Import QdsH QabH Qdd QajP Qam Qc5.
Example slice_descriptor_marks:forallb Yc9U YdXR=true.
Proof. reflexivity. Qed.
Import Qays Qblv Qb23 QaGX QdsI.
Import QamL Qaog Qbey QcYs QlZ Qad6 QCz.
Definition Yfr6 {F} site f b(en:state 64 F)addr:=
f<>strlit "decode_account_from_leaf" ->if bool_decide(f=strlit "increment_nonce")then YbIQ(Yh guestFn_increment_nonce)en
else if bool_decide(f=strlit "set_code")then YbIQ Yams en
else if bool_decide(f=strlit "htab_set")then YaD6 site=false ->YaDy site=false ->exists hp r,YKf en hp r
else if bool_decide(f=strlit "recover_authority")then True else YeI b en addr.

Lemma YbFb {F}(start en:state 64 F)rec cap:
panSem.code start=Yi ->reached QG.entry_call start YaX en ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=cap ->
YdS cap(globals en).
Proof.
intros C Depth Cur Bound;destruct(YFU _ _ C Depth)as(_ & actual & Name & fp & sp & Fp & Sp & Range).
rewrite Cur in Name;injection Name as <-;exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.

Theorem YemS input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaX en ->reached YaX en site s ->
YJ site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
scratchStart<=w2n addr ->YdS(w2n addr)(globals en) ->
YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Within Here Enter Floor Order.
pose proof(Yn _ _ _ _ _ _ Depth Within)as At.
apply(Yink input ctxt s0 k site s args b ls rt addr D At Here Enter Floor).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Yinv(set_locals ls(dec_clock s))addr(proj1 Ms));split.
- intros x Push;pose proof Enter as(vs & _ & L & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Within Here Enter)as Inside.
destruct(Yirx en x(w2n addr)(Qaf.YN _ _(proj1 M)_ _ Depth)Order
(Yn _ _ _ _ _ _ Inside Push))as(fp & sp & Fp & Sp & Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|split;[lia|right;lia]]].
- intros de dv u dst val Listed Visit Dest Value.
pose proof Enter as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
exact(Yisc input ctxt s0 k decoder_body(set_locals ls(dec_clock s))u de dv dst val addr D
(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)Ms
eq_refl((proj1(forallb_forall _ _))slice_descriptor_marks _ Listed)Visit Dest Value Floor).
Qed.
Example nonce_declaration:FLOOKUP Yi(strlit "increment_nonce")=
Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Yfr7 input ctxt s0 k en entry site s f args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaX en ->reached YaX en Ycy entry ->reached Ycy entry site s ->
YJ site f args ->QJ.entry_call s f args b ls rt ->
scratchStart<=w2n addr ->YdS(w2n addr)(globals en) ->
Yfr6 site f b(set_locals ls(dec_clock s))addr ->
YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Deleg Local Here Enter High Order Sites.
pose proof(Yn _ _ _ _ _ _ Deleg Local)as Within.
destruct(decide(f=strlit "decode_account_from_leaf"))as[->|Diff].
{ exact(YemS input ctxt s0 k en site s args b ls rt addr D Depth Within Here Enter High Order). }
specialize(Sites Diff);assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Depth Deleg)as Root.
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Eq in Sites.
2:{ destruct(bool_decide(f=strlit "set_code"))eqn:Sc in Sites.
2:{ destruct(bool_decide(f=strlit "htab_set"))eqn:S in Sites.
2:{ destruct(bool_decide(f=strlit "recover_authority"))eqn:Rec in Sites;[|exact Sites].
apply bool_decide_spec in Rec;subst f;pose proof(Yn _ _ _ _ _ _ Root Local)as At.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(YJo,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(Qaf.YN _ _ C _ _ At)Fn Look)as ->.
exact(YdAU input ctxt s0 k _ addr D(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)High). }
apply bool_decide_spec in S;subst f;apply(YgaQ input ctxt s0 k s args b ls rt addr D Enter
(YbQ _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Root Local)Here Enter)High).
destruct(YaD6 site)eqn:Mark;[exact(Yg4n input ctxt s0 k entry site s args b ls rt D Root Local Mark Here Enter)|].
destruct(YaDy site)eqn:Rec;[exact(YgOU input ctxt s0 k entry site s args b ls rt D Root Local Rec Here Enter)|exact(Sites eq_refl eq_refl)]. }
apply bool_decide_spec in Sc;subst f.
destruct(YaNu entry s site args b ls rt
(Qaf.YN _ _ C _ _ Root)Local Here Enter)as(-> & src & n & Src & Len & Small).
pose proof(YbQ _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(Yh5O input ctxt s0 k entry _ n addr D Root Inside Len Small High).
{ split;[exact(YgaS input ctxt s0 k Yams _ addr D(Yn _ _ _ _ _ _ Root Inside)High Sites)|intros de dv u dst v;exact(Yk8i input ctxt s0 k _ u de dv dst v addr src n
D(Yn _ _ _ _ _ _ Root Inside)Src Len High)]. }
intros q u xs body loc sh Visit Call E.
exact(YemS input ctxt s0 k en q u xs body loc sh addr D Depth
(Yn _ _ _ _ _ _ Deleg(Yn _ _ _ _ _ _ Inside Visit))Call E High Order). }
apply bool_decide_spec in Eq;subst f.
pose proof Enter as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _
(Qaf.YN _ _ C _ _(Yn _ _ _ _ _ _ Root Local))nonce_declaration L)as ->.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(Yjdp input ctxt s0 k _ addr D(Yn _ _ _ _ _ _ Root Inside)High).
apply(YjNL input ctxt s0 k entry _ addr D Root Inside High
(YgaS input ctxt s0 k(Yh guestFn_increment_nonce)_ addr D
(Yn _ _ _ _ _ _ Root Inside)High Sites)).
intros q u xs body loc sh Visit Call E.
exact(YemS input ctxt s0 k en q u xs body loc sh addr D Depth
(Yn _ _ _ _ _ _ Deleg(Yn _ _ _ _ _ _ Inside Visit))Call E High Order).
Qed.
End QaaB.

Module Q7b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QaLj QXq QpM Qah Qce QaE Qag Qap Qb1 Qbzt Qbwt Qbey QaaB QamL Qaog QrW QaWR Qaa QJ Qao Qaf QG QWv Qc5 QaGX Qblv QQ QN QT Qays Qab Qau Qaj QA3 Qam QdH QY QJh Qad6 QCz.
Open Scope N_scope.
Local Opaque evaluate.

Theorem Ygg7 {F}(en:state 64 F):
code en=Yi ->YbIQ Ycy en ->
forall site s f args b ls rt,reached Ycy en site s ->YJ site f args ->
YbdN f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->
forall addr,Yfr6 site f b(set_locals ls(dec_clock s))addr.
Proof.
intros C Layout site s f args b ls rt Visit Here Class Diff Enter addr.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)as Inside.
assert(Child:YbIQ b(set_locals ls(dec_clock s))).
{ intros q u g xs body loc sh L H K E;exact(Layout _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Inside L)H K E). }
unfold YbdN in Class;apply existsb_exists in Class as(g & InG & Eq);apply bool_decide_spec in Eq;subst g.
cbn[List.map]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- intros _ _ _;exact(Layout site s _ args b ls rt Visit Here eq_refl Enter).
- intros _;exact Logic.I.
- intros _;destruct(YaNu _ _ _ _ _ _ _ C Visit Here Enter)as(-> & _);exact Child.
- intros _;pose proof Enter as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _
(YN _ _ C _ _ Visit)nonce_declaration L)as ->;exact Child.
- intros FalseEq;contradiction.
- contradiction.
Qed.

Import QaOZ QVl Qaw QvL.
End Q7b.

Module Qbh8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ QDD QaLj QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU.
Import Qau QA5 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjRU input ctxt s0 k o ls rt t child(depth:state 64 HostMemory.HostMemory)lower msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YnZ o ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfI ls rt ->
evaluate(YfI,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->Yx depth=Yx t ->Ya o(strlit "msg")msg ->
YaUM o msg ->
Yj depth child 112=Word msg /\YaUM depth msg.
Proof.
intros D start U P Ro Enter Run Time Same Arg(key & hp & H & Sized & Base & End & Slot).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
set(en:=set_locals ls(dec_clock o))in *.
assert(V:reached QG.entry_call start YfI en).
{ eapply reached_child;[exact Ro|unfold YnZ;apply bound_run with(rt:=rt);exact Enter]. }
pose proof(YX9 en t _ Run)as Step.
destruct(Y3X start en(lower+1)Map(Yad _ _ _ D)U P V ltac:(lia))
as(h & fp & sp & (Ptr & _) & _ & Cap & _).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord h))in Ptr.
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(Y3W input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Arg ltac:(lia))as(Field & Keep).
assert(C:code o=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Ro).
pose proof(Yao _ _ opening_heap_table(YfI,set_locals ls(dec_clock o))C opening_heap_check _ t Run)as Heap.
assert(M:memory depth=memory t)by exact(f_equal fst Same).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
split;[unfold Yj;rewrite M;exact Field|].
exists key,hp;split;[unfold Yo;rewrite G,Heap;exact H|].
split;[exact Sized|split;[exact Base|split;[exact End|]]].
unfold Yj;rewrite M,Keep;[exact Slot|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qbh8.

Module QcYY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QDD QaLj QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU.
Import Qaep Qbt Qau Qnc QZ QaZ Qa8 Qo8 QLi Qi9 QtI Qsi Qf0 Qaw Qdb Qdy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yhf1 input ctxt s0 k sc e w(o:state 64 HostMemory.HostMemory)msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yg0 sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->
reached QG.entry_call start Yjo e ->Ya e(strlit "msg")msg ->Yx e=Yx sc ->
follows_route Y0u Yjo e(YtD(strlit "process_message"))w ->memory o=memory w ->
exists te,Yg4 o msg te.
Proof.
intros D start U P Rc Time Mc Re Me Same Route MemO.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YJC start sc msg lower M(Yad _ _ _ D)Rc U P Time Mc)as(ptr & _ & Region & Field).
destruct(Y6O input ctxt s0 k sc msg lower D Rc U P Time Mc)as(te & _ & TEnd & MEnd & E & Z).
assert(Gl:globals e=globals sc)by exact(f_equal snd Same).
assert(Mem:memory e=memory sc)by exact(f_equal fst Same).
pose proof(Yad4 sc e msg Gl Region)as Reg.
assert(C:code e=Yi)by exact(YN _ _(proj1 M)_ _ Re).
change(follows_route(YqV++[seq_first;conditional_no])Yjo e(YtD(strlit "process_message"))w)in Route.
destruct(YQt _ _ _ _ _ _ Route)as(r & mid & Pre & Tail).
assert(Cell:Yj e msg 24=Word ptr)by(unfold Yj;rewrite Mem;exact Field).
destruct(YPy e mid r msg ptr C Me Reg Cell Pre)as(-> & _).
pose proof(YaKu _ _ _ Tail)as ->.
destruct Reg as(hp & fp & sp & Ptr & Ord & Ext).
destruct(YOo e mid YdI hp fp sp C Ptr Ord Pre)as(_ & _ & _ & Keep).
exists te;split;[exact MEnd|split;[exact TEnd|]].
split;unfold Yj;rewrite MemO,Keep,Mem;[exact E|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact Z|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcYY.

Module Qbdp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QDD QaLj QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU.
Import Qaep Qau Qnc QZ QaZ Qa8 Qo8 QLi Qi9 QtI Qsi Qf0 Qaw Qdb Qdy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcYY Qaho QaeH QauC QaN.
Definition YgvI {F}(start o:state 64 F)msg:=exists en w,
reached Ycl en YnZ o /\Yx o=Yx w /\
((reached QG.entry_call start YeY w /\Ya w(strlit "msg")msg /\reached YeY w Ycl en) \/
(exists sc e,reached QG.entry_call start Ydd sc /\Ya sc(strlit "m")msg /\
reached Ydd sc Yjo e /\Ya e(strlit "msg")msg /\Yx e=Yx sc /\
follows_route Y0u Yjo e(YtD(strlit "process_message"))w /\
reached(YtD(strlit "process_message"))w Ycl en)).
Theorem Ye2W input ctxt s0 k o msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YnZ o ->lower<=clock o ->Ya o(strlit "msg")msg ->
(exists te,Yg4 o msg te) \/YgvI start o msg.
Proof.
intros D start U P Ro Time Omsg.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeWh start o msg C Ro Omsg)as(en & Ren & Men & Gen & Path).
destruct(YgPs _ _ _ _ _ start en process_callers C Ren)as(site & w & m & I & Rw & Mw & Me & Gw & Pw).
unfold Ya in Me,Men;rewrite Men in Me;injection Me as <-.
assert(Data:Yx o=Yx w)by exact(eq_trans Gen Gw).
destruct I as[<-|[<-|[]]];[right;exists en,w;split;[exact Path|split;[exact Data|left;auto]]|].
destruct(Ye9 _ _ _ _ start w ordinary_route_checked C Rw)as(e & Re & Route).
destruct(YgPs _ _ _ _ _ start e route_callers C Re)as(c & sc & m & I & Rc & Mc & Msg & Gc & Pc).
pose proof(YaKw _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YN _ _ C _ _ Re)Route)as L.
unfold Ya in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- left;apply(Yhf1 input ctxt s0 k sc e w o _ lower D U P Rc);[|exact Mc|exact Re|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(YbgF _ _ _ _ _ _ _(reached_root _ _)Route)as Steps.
pose proof(YaH _ _ _ _ Pc);pose proof(YaH _ _ _ _ Steps);
pose proof(YaH _ _ _ _ Pw);pose proof(YaH _ _ _ _ Path);lia.
- right;exists en,w;split;[exact Path|split;[exact Data|right;exists sc,e;auto 8]].
Qed.
End Qbdp.

Module Qa6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ QDD QaLj QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qbh8 Qfc QdH QaN QaE Qce QpM QQ8.
Import Qbdp QA5.
Definition YcZ2 {F}(start:state 64 F)lower:=forall o msg,
reached QG.entry_call start YnZ o ->lower<=clock o ->Ya o(strlit "msg")msg ->
YgvI start o msg ->(exists te,Yg4 o msg te) \/YaUM o msg.
End Qa6W.

Module QbeB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG QdH Qmc QcR QbB Qch QaK5 Qaf Qao QaU Qax QfD QaQ Qam QDD.
Import QabH Qag Qac Qaa QQ.
Local Opaque evaluate Yi guestAst.
Lemma YgWc {F}(s t:state 64 F)v:evaluate(Yaes,s)=(Some(panSem.Return v),t) ->Yx t=Yx s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem YirA {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start YaX en ->
exists prep,reached QG.entry_call start preparation prep /\reached preparation prep YaX en /\
Yx en=Yx prep.
Proof.
intros C Site;destruct depth_origins as((D & P) & Only).
destruct(Ygb _ _ _ D P QG.entry_call start en YaX C eq_refl eq_refl Site eq_refl)
as(p & s & Seen & Edge & [Bad|(f & xs & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
assert(Inv:YcpY p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Name).
pose proof(Yc9 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_ & _ & _ & _ & A & B & D1 & E & G).
destruct(Yks _ _ _ _ _ A C Seen eq_refl)as(u5 & P5 & X5).
destruct(Yks _ _ _ _ _ B C P5 eq_refl)as(u6 & P6 & X6).
destruct(Yks _ _ _ _ _ D1 C P6 eq_refl)as(u7 & P7 & X7).
destruct(Yks _ _ _ _ _ E C P7 eq_refl)as(u8 & P8 & X8).
exists u8;split;[exact P8|split].
- refine(reached_child _ _ _ _ _ _ _ Edge).
refine(reached_child _ _ _ _ _ _ _ X5).
refine(reached_child _ _ _ _ _ _ _ X6).
refine(reached_child _ _ _ _ _ _ _ X7).
exact(reached_child _ _ _ _ _ _(reached_root _ _)X8).
- assert(G5:Yx s=Yx u5)by(unfold Ybeq in X5;inversion X5;subst;reflexivity).
assert(G6:Yx u5=Yx u6)by(unfold YaZg in X6;inversion X6;subst;reflexivity).
assert(G7:Yx u6=Yx u7).
{ pose proof(YN _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yaes,One)))by(vm_compute;reflexivity).
unfold Yaer in X7;inversion X7;subst;
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & _);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(YgWc _ _ _ H)end. }
assert(G8:Yx u7=Yx u8)by(inversion X8;subst;reflexivity).
change(Yx s=Yx u8);now rewrite G5,G6,G7,G8.
Qed.
End QbeB.

Module QbeC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ QDD QaLj QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU.
Import Qau QA5 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbeB QaK5 QmU QdH Qadh QhK.
Theorem Yc2n {F}(start prep:state 64 F):
code start=Yi ->reached QG.entry_call start preparation prep ->
exists o ls rt child t msg,
reached QG.entry_call start YnZ o /\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfI ls rt /\
evaluate(YfI,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C P.
destruct preparation_origins as(_ & Mid & Upper);destruct checked_child_restore_parents as(_ & _ & _ & _ & _ & _ & _ & _ & First).
destruct(Yks _ _ _ _ _ First C P eq_refl)as(v & Pv & Ev).
unfold QbB.after_open_site in Ev;inversion Ev;subst.
destruct(Yks _ _ _ _ _ Mid C Pv eq_refl)as(w & Pw & Ew).
unfold Y8Y in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as <- end.
destruct(Yks _ _ _ _ _ Upper C Pw eq_refl)as(o & Ro & Edge).
pose proof(YN _ _ C _ _ Ro)as Co.
unfold YnZ in Edge;inversion Edge;subst;
match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt |- _=>destruct(YeuJ o b ls rt Co Ent)as(Eb & msg & Msg)end.
- exfalso;assert(Mk:YctH Y8Y=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One |- _=>destruct(Ye4 v Sh)as(child & ->)end.
match goal with E:evaluate(YfI,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt |- _=>
exists o,ls,rt,child,z,msg end.
split;[exact Ro|split;[assumption|split;[assumption|auto]]].
Qed.
End QbeC.

Module Qa9D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ QDD QaLj QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qbh8 Qfc QdH QaN QaE Qce QpM QQ8.
Import Qbdp QA5.
Import Qa6W QbeC.
Theorem YeSK input ctxt s0 k prep(depth:state 64 HostMemory.HostMemory)lower ev msg te count:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YcZ2 start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx depth=Yx prep ->
YD depth ev ->Yj depth ev 112=Word msg ->Yj depth msg 8=Word te ->
Yj depth te 152=Word count ->count<>n2w 0 ->YaUM depth msg.
Proof.
intros D start U P Cases At Time Same Active Message Env Count Pos.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yc2n start prep C At)as(o & ls & rt & child & t & m & Ro & Enter & Run & -> & Named).
change(lower<=clock t)in Time;rename Time into T.
change(Yx depth=Yx t)in Same.
destruct(Y1z input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_ & _ & Ev & _).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
unfold YD in Active;rewrite G,Ev in Active;injection Active as <-.
pose proof(YX9 _ _ _ Run)as Step.
change(clock t<clock o-1)in Step.
assert(To:lower+1<=clock o)by lia.
assert(Choice:(exists env,Yg4 o m env) \/YaUM o m).
{ destruct(Ye2W input ctxt s0 k o m(lower+1)D U P Ro To Named)as[Empty|Ordinary];[now left|exact(Cases o m Ro To Named Ordinary)]. }
destruct Choice as[(env & Empty)|Recipient].
- destruct(YdIG input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T m env Named Empty)
as(Link & _ & _ & E & Z).
assert(M:memory depth=memory t)by exact(f_equal fst Same).
unfold Yj in Message,Env,Count;rewrite M in Message,Env,Count.
unfold Yj in Link,E,Z;rewrite Link in Message;injection Message as <-.
rewrite E in Env;injection Env as <-;rewrite Z in Count;injection Count as <-;contradiction.
- destruct(YjRU input ctxt s0 k o ls rt t child depth lower m
D U P Ro Enter Run T Same Named Recipient)as(Link & Words).
rewrite Link in Message;injection Message as <-;exact Words.
Qed.
End Qa9D.

Module QMq.
Import Base.
Import words.
Import panSem.
Import QY Qdp QaR.

Definition YMo {F}(s:state 64 F)(bs tx msg fence first:word 64):Prop:=
exists from(regions:word 64->N->Prop),Yj s msg 16=Word from /\Yb5 20 regions from /\
YZ s bs tx msg fence first regions.

Import Qbo Qad QsS QZ.
Open Scope N_scope.

Lemma YaPu {F}(s t:state 64 F)bs tx msg fence first h top:
YMo s bs tx msg fence first ->table_heap_frame s t h top ->
w2n msg+176<=w2n h ->YMo t bs tx msg fence first.
Proof.
intros(sender & regions & Cell & Query & Group)Frame Limit.
pose proof Group as(h0 & os & fs & ws & H0 & A & _).
pose proof(eq_trans(eq_sym H0)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as <-.
exists sender,regions;split.
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact Cell|rewrite Yq by(pose proof(w2n_lt h0);lia);lia].
- split;[exact Query|exact(YEO s t bs tx msg fence first h0 top regions Group H0
(table_heap_after _ _ _ _ Frame) (table_heap_aligned _ _ _ _ Frame) (table_heap_span _ _ _ _ Frame) (table_block_pointer _ _ _ _ Frame)
(table_transaction_pointer _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_older_words _ _ _ _ Frame))].
Qed.
End QMq.

Module QNW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ0 Q3r Qsw QgJ QbX Qas Qem Qb7 Qan Qad Qde QG QJ Qa8 Qbt QeK Qaa Qaw QaN Qai QbM QU QN QT QQ Qaj Qaf Qab.
Open Scope N_scope.




Import Qew QOS.
Import QEz QD6 Qiu Qamq QY Qae.
Definition Ybq8 {F}(e:state 64 F)(bs:word 64):=
exists tx key,Ya e(strlit "tx")tx /\Yj e tx 152=panSem.Word key /\
(key=n2w 0 \/w2n YF<=w2n key /\w2n key+20<=w2n bs).

Lemma Yhoo {F}(e site:state 64 F)msg bs:
YbA6 site msg(Ycmb e) ->
Ybq8 e bs ->
YbA6 site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key /\w2n key+20<=w2n bs).
Proof.
intros(key & Target & Dest & Safe & FromTx)(tx & actual & Named & Cell & Range).
specialize(FromTx tx Named);rewrite Cell in FromTx;injection FromTx as <-.
exists actual;split;[exact Target|split;[exact Dest|]];destruct Range as[Zero|Range];[now left|].
destruct Safe as[Zero|Low];[now left|right;lia].
Qed.

Import QrE QgA QcP QaA.
Import QmN QY.
Import QMq.
Definition YYW {F}(start site:state 64 F)bo arr pl rows n bs c protected:=
exists tx log buf directory floor fence e,
reached QG.entry_call start Yeo e /\reached Yeo e Ydd site /\Yo e fence /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)Ybz=Some(ValWord buf) /\
w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
YaV site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN site bs pl rows n bo arr tx log buf c directory floor(w2n fence) /\
YaE3 site bs pl rows n bo arr tx log buf c directory floor fence /\
(forall msg first,YLR site msg fence first ->YaR site bs tx msg fence first
(YOL(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr) /\Y7s site bs tx fence /\storage_before site tx fence) /\
exists msg first,Ya site(strlit "m")msg /\YLR site msg fence first /\(exists gas,Yj site msg 40=Word gas /\w2n gas<=16777216) /\YMo site bs tx msg fence first /\(Yj site msg 24=Word(n2w 0) ->Yg4 site msg fence) /\YbA6 site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key /\w2n key+20<=w2n bs).

Lemma Yhoj {F}(start site:state 64 F)bo arr pl rows n bs c protected msg:
YYW start site bo arr pl rows n bs c protected ->Ya site(strlit "m")msg ->
exists gas,Yj site msg 40=Word gas /\w2n gas<=16777216.
Proof.
intros(tx & log & buf & dir & floor & fence & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & m & first & Named & _ & Cap & _)Ptr.
unfold Ya in Named,Ptr;rewrite Ptr in Named;injection Named as <-;exact Cap.
Qed.
End QNW.

Module Qb3m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QDD QaLj QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU.
Import Qaep Qbt Qau Qnc QZ QaZ Qa8 Qo8 QLi Qi9 QtI Qsi Qf0 Qaw Qdb Qdy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qaa Qbt QaN Qvm QvR QNW QD6 QcP Qiu.
Local Lemma Ykca(key:word 64):sourceBase<=w2n key ->key<>n2w 0.
Proof. intros Low ->;vm_compute in Low;intuition congruence. Qed.

Theorem YjiX {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ydd sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->
YYW start sc bo arr pl rows n bs c protected ->
reached Ydd sc Yjo e ->Yx e=Yx sc ->
follows_route Y0u Yjo e(YtD(strlit "process_message"))w ->Yx o=Yx w ->
(exists te,Yg4 o msg te) \/YaUM o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out.
destruct Cat as(tx & log & buf & dir & floor & fence & anchor & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Install &
mv & first & Named & Warm & _ & _ & Empty & key & Target & (Dest & _) & Safe).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as <-.
destruct(Install msg first Warm)as((top & old & fresh & warm & H & A & Cap & Bs & Tx & Fence & Msg & Top & _) & _).
assert(Reg:Yra sc msg).
{ apply(YbgT start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YQQ start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Yad4 sc e msg(f_equal snd G0)Reg)as(hp & fp & sp & Ptr & Ord & Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yo in H;rewrite Ge,H in He;injection He as <-.
assert(C:code e=Yi)by exact(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rc Entry)).
change(follows_route(YqV++[seq_first;conditional_no])Yjo e(YtD(strlit "process_message"))w)in Route.
destruct(YQt _ _ _ _ _ _ Route)as(r & mid & Pre & Tail).
destruct(Yaog e mid r C Pre)as(_ & ->).
pose proof(YaKu _ _ _ Tail)as ->.
destruct(YOo e mid YdI top fp sp C Ptr Ord Pre)as(New & _ & Grow & Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
destruct Safe as[Zero|(Low & High)].
- left;rewrite Zero in Target;destruct(Empty Target)as(Sized & Gap & Link & Z).
exists fence;split;[exact Sized|split;[exact Gap|]];split;unfold Yj;rewrite Mo,Keep,Me;
[exact Link|rewrite Yq by(pose proof(w2n_lt top);lia);lia|exact Z|rewrite Yq by(pose proof(w2n_lt top);lia);lia].
- assert(Ne:key<>n2w 0)by exact(Ykca key Low).
right;exists key,(Yaa top(n2w 96));split;[unfold Yo;rewrite Go;exact(proj1 New)|].
split;[lia|split;[exact Low|split;[lia|]]];unfold Yj;rewrite Mo,Keep,Me;[exact(Dest Ne)|].
rewrite Yq by(pose proof(w2n_lt top);lia);lia.
Qed.
End Qb3m.

Module QvS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QDD QaLj QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU.
Import Qaep Qbt Qau Qnc QZ QaZ Qa8 Qo8 QLi Qi9 QtI Qsi Qf0 Qaw Qdb Qdy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qaa Qbt QaN Qvm QvR QNW QD6 QcP Qiu.

Import Qb3m Qa6W Qbdp QAf.
Definition YbIG {F}(start:state 64 F)lower:=forall sc,
reached QG.entry_call start Ydd sc ->lower<=clock sc ->
exists bo arr pl rows n bs c protected,YYW start sc bo arr pl rows n bs c protected.
Definition Y7x {F}(start:state 64 F)lower:=forall w msg,
reached QG.entry_call start YeY w ->lower<=clock w ->Ya w(strlit "msg")msg ->
(exists te,Yg4 w msg te) \/YaUM w msg.
Lemma YkzF {F}(s t:state 64 F)msg:
Yx t=Yx s ->YaUM s msg ->YaUM t msg.
Proof.
intros D(key & hp & H & Msg & Low & High & Slot).
exists key,hp;split;[unfold Yo;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[exact Msg|split;[exact Low|split;[exact High|unfold Yj;rewrite(f_equal fst D:memory t=memory s);exact Slot]]].
Qed.
Theorem Ydma {F}(start:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YbIG start lower ->Y7x start lower ->YcZ2 start lower.
Proof.
intros M B U P Catalog Create o msg Ro Time Name(en & w & Path & Same & [Creation|Call]).
pose proof(YaH _ _ _ _ Path)as ToOpen.
- destruct Creation as(Rw & Mw & Pw);pose proof(YaH _ _ _ _ Pw).
destruct(Create w msg Rw ltac:(lia)Mw)as[(te & Empty)|Words].
+ left;exists te;unfold Yg4,Yj;rewrite(f_equal fst Same:memory o=memory w);exact Empty.
+ right;exact(YkzF w o msg Same Words).
- destruct Call as(sc & e & Rc & Mc & Entry & Me & G & Route & Pw).
pose proof(YaH _ _ _ _ Path);pose proof(YaH _ _ _ _ Pw);
pose proof(YaaC _ _ _ _ _ Route);pose proof(YaH _ _ _ _ Entry).
assert(T:lower<=clock sc)by lia.
destruct(Catalog sc Rc T)as(bo & arr & pl & rows & n & bs & c & prot & Cat).
exact(YjiX start sc e w o msg lower bo arr pl rows n bs c prot M B U P Rc T Mc Cat Entry G Route Same).
Qed.
End QvS.

Module Qe6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QaLj QXq QpM Qah Qce QaE Qag Qap Qb1 Qbzt Qbwt Qbey QaaB QamL Qaog QrW QaWR Qaa QJ Qao Qaf QG QWv Qc5 QaGX Qblv QQ QN QT Qays Qab Qau Qaj QA3 Qam QdH QY QJh Qad6 QCz.
Open Scope N_scope.
Local Opaque evaluate.

Import QaOZ Qaw QvL Q7b QbU QYb QW2 QaLj Qdd Qb1 QWv QMk QMC Q5T.
Import QaQ QfD Qai QdE Qa9D Qa6W QvS.
Definition depth_authorizations {F}(en:state 64 F):=forall ev msg te count,
YD en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->
Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,
reached YaX en Ycy entry ->YaUM en msg /\YhFs entry.
End Qe6.

Module QdsJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QZ QmX Qcw QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

 
Fixpoint ev_stores_avoid_handles_buf(se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles_buf se a && ev_stores_avoid_handles_buf se b
|While _ b=>ev_stores_avoid_handles_buf se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_buf((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_buf(srem key se)b
|Store dst value=>match Yi5 dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((48<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma YiDC {F} p(s:state 64 F)q u se:
ev_stores_avoid_handles_buf se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles_buf se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_buf]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YDD _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YEb(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YEb(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y6G se s _ key Shape);intros x Apart.
rewrite YgK by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YDD se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma YiDx {F} root(start s:state 64 F)se p:
ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles_buf se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YiDC a u b t se' Ok Exact Edge).
Qed.

Theorem Ygh5 {F} root(start s:state 64 F)se dst value offset v:
ev_stores_avoid_handles_buf se root=true ->sok se start ->
lreach root start(Store dst value)s ->
Yi5 dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YiDx root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_handles_buf]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Yaik se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_buf:
forallb(fun item=>negb(YYn(fst item)) ||
ev_stores_avoid_handles_buf(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[YYn].
Local Lemma YfTT {F}(s:state 64 F)f args body ls rt:
code s=Yi ->YYn f=true ->
QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_buf(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_buf _
(QnV.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import QAP Q3q.
Theorem Ykdi {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YG ev ->(off=24 \/ off=32 \/ off=40) ->
Yi5 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YBm caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(YafR u e offset ev dst Offset At Address).
assert(Safe : w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YNI body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(Ygh5 body(set_locals ls(dec_clock caller))u(params f)e value offset v
(YfTT caller f args body ls rt Code(YbMg f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YN body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(Yb6C caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(Ygh5 b(set_locals als(dec_clock s))u(params g)e value offset v
(YfTT s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YaCJ;rewrite !Yq by
(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QdsJ.

Module QrU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QRa QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

Import Qb2G QAP QZ.
 
Import QKo QdsJ.

 
Definition Yaoo(ev a:word 64) :=
Yaon ev a \/(exists off, (off=24 \/ off=32 \/ off=40) /\ a=(ev+n2w off)%w).

Theorem YgE2 {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YG ev ->Yaoo ev a ->
Yi5 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Old|(i & Off & ->)]Offset Address Value.
- exact(Yc2b caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Old Offset Address Value).
- exact(Ykdi caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem Ycv3 {F}
summary(caller:state 64 F)f args body ls rt ev a:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaoo ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->
Yi5 dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->YJ site g actual ->summary g=true ->
QJ.entry_call s g actual pc ls0 sh0 ->YnE a s pc ls0) ->
YnE a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YaFb summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(YaC2 caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(Yi5 e)as[offset|]eqn:Place.
* exact(YgE2 caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active(Yjv _ _ _ _ _ _ _ At)Record Outside Place Address Value).
* apply YWe.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Import QtL QCg QvK QbXk QlG Qd7 QeV Qeq Qap Qbw QbU Ql1 SiteEm QJ QN QT.

Import QFa.
Local Example buffer_read_quiet:Yeu(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem YcCi {F}(s:state 64 F)f args body ls rt ev a rs:
code s=Yi ->YxO f=true ->
QJ.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaoo ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
YnE a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Old|(off & Handle & ->)].
{ exact(Ybzu s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set(a := (ev+n2w off)%w)in *.
unfold YxO in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(Yani s t f args body ls rt r Code Heap Entry Run a).
- apply(YEA s f args body ls rt a Code Entry).
exact(YbD4 s f args body ls rt scratchStart rs
(YqT _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply YqT in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo3 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo2 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(YcG s t(strlit "buffer_read")args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(YbVP s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(Ya2W s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YvO in Eq
by(destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QrU.

Module Qacq.
Import QKo.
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

Import Qaak QrU.
Local Example batch1_call_check_bf:
forallb(fun r=>YQd isW1
(Qhn.bodyof r)(rootS r)YxO)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_bf:
YQd isW3
(Qhn.bodyof b2R)b2S YxO=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma YhG5 r:In r closed ->Yoh r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[b2S rootS].

Theorem YjbQ input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaoo ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(YhG5 r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv3 isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y67 isW1 wreq1 spT _[]scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(Ya20 r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(Ya21 r Batch)).
- exact(Yciy r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW1(Qhn.bodyof r)en
(rootS r)YxO b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_bf r Batch)At Called Summary)as Standard.
pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YciA r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(YcCi s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem Yjb8 input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site b2R args ->
QJ.entry_call caller b2R args(Qhn.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaoo ev a ->
YnE a caller(Qhn.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:Yoh b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller b2R args
(Qhn.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv3 isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qhn.bodyof b2R)en
[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YbCx).
- exact(Yciu scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW3(Qhn.bodyof b2R)en
b2S YxO b be p s f actual(proj1 Map)
batch4_call_check_bf At Called Summary)as Standard.
pose proof(YBm caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(Yciv scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YcCi s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qacq.

Module QacL.
Import QKo.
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

Import Qaal QrU Qacq.
Local Definition YfRq f:=memb f(strlit "divmnu"::dvC).
Local Definition Yfym(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_bf:
forallb(YaE Yfym YfRq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition Ye71 f:=YxO f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_bf:
forallb(fun r=>YQd isW1(Qhn.bodyof r)(rootS r)
Ye71)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma YhG7 r:In r closed2 ->Yoh r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rootS].
Local Opaque Yi.

Theorem YjbW input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed2 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaoo ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(YhG7 r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv3 isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y67 isW1 wreq1 spT _ statT scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(YbDp r Batch)).
- exact(Ycip r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW1(Qhn.bodyof r)en(rootS r)
Ye71 b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold Ye71 in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YbEf r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(YcCi s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(YEA s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(Yi5 de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qhn.bodyof r)en(Store de dv)u).
{ eapply Yn;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YgE2 caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YWe.
pose proof(Yciq r scratchStart en Batch(proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site Yfym YfRq bd=true).
{ exact(Yeh _ _ division_without_bytes_bf _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaT _ _ division_without_bytes_bf bd(set_locals als(dec_clock s))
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
End QacL.

Module Qac9.
Import QKo.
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

Import Qaaj QrU Qacq QacL.
Local Definition YeMn := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_bf:
forallb(fun f=>YxO f || memb f YeMn)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_bf:
forallb(fun r=>forallb(fun f=>YboY isW3
(Qhn.bodyof r)(rootS3 r)f(fun _=>false))YeMn)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.

Local Lemma YhG9 f:isW3 f=true ->
YxO f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f YeMn.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply YqT in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_bf f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply YqT;exact Other.
- apply YqT in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma YhHb r:In r closed3 ->Yoh r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem Yjb2 input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed3 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaoo ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(YhHb r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv3 isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Y67 isW3 wreq3 spT3 _ statT scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _)
(YbDq r Batch)b be de dv s dst v At Raw Address Value).
- exact(Ycir r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(YhG9 f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YbEg r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YcCi s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(YcG s t(strlit "sha256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(Ycit r scratchStart en Batch(proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(YcG s t(strlit "ripemd160")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(Ycis r scratchStart en Batch(proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_bf r Batch)as Check.
exact(Bool.diff_false_true(YbTn isW3(Qhn.bodyof r)en
(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qac9.

Module Qado.
Import QKo.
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

Import Q9U QrU Qacq QacL Qac9.
Local Definition YePS f:=YxO f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_bf:
forallb(fun r=>YQd isWB
(Qhn.bodyof r)nSB YePS)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma YhHe r:In r closed5 ->Yoh r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.

Local Lemma YiBO {F}(s:state 64 F)f args body ls rt rewrite_arg:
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

Definition YjiN {F}(s:state 64 F)args body ls rt a:Prop:=
code s=Yi -> QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
YnE a s body ls.

Theorem Yjce input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed5 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaoo ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qhn.bodyof r)en p s ->
YJ p(strlit "fq12_inv")actual ->YjiN s actual body als art a) ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(YhHe r Batch)as Name.
assert(Mark:YKP site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(Yb1d input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qhn.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(Ycv3 isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart
(Qhn.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap
(YbnK r Batch)Room(okH5 _ _)(sok5 _)(YbnJ)).
- exact(YbWh r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isWB(Qhn.bodyof r)en nSB
YePS b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold YePS in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YaGg r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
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
exact(YcCi s f _ bd als art ev a rs Cs Standard
(YiBO s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply Yn;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(Yb1g input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(YaGg r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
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
End Qado.

Module QadD.
Import QKo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qzo QDm Qhn Qua Qh7 QCj LinRel QAP QEh QFa QFI QlG QtL Qap QCg Qd7 QeV Qpl QGt Qvl Qzm QJ Qao Qaf QN QT QG QQ Ql1 SiteEm Qnp QU Qpj.

Open Scope N_scope.
Local Opaque evaluate.

Import Qwc QrU Qacq QacL Qac9 Qado.
Local Definition YeJ9 f:=Ya4Q f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_bf:
YQd isWR(Qhn.bodyof mR)rS YeJ9=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable_bf:Yoh mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word_bf:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl_bf:
FLOOKUP Yi(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_bf:
FLOOKUP Yi(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_bf:
FLOOKUP Yi(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_bf:Yeu(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_bf:
FLOOKUP Yi(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rS].
Local Opaque Yi.

Local Lemma YfUT {A B}(f:A->option B)xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma YeZp {F}(s:state 64 F)args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
YQT scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(YfUT _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(YfUT _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YbwC vs j 1%Z[]len AtL),YbwD in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma YjBw {A B}(f:A->option B)xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma YfT0 {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:
code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(YNu _ _ Shape).
Qed.

Local Lemma YeqX {F}(s:state 64 F)f args body ls rt params rt0:
code s=Yi ->QJ.entry_call s f args body ls rt ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick)Decl.
rewrite(YjBw _ _ _ Args).
exact(YfT0 s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma YjJi {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(YeqX s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_bf))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydi s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_bf eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_bf eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(YeZp s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YaCp(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_bf;lia)ltac:(lia)).
Qed.

Local Lemma YjJo {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(YeqX s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_bf))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydi s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_bf eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_bf eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(YeZp s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
refine(YaW7(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_bf;lia.
- lia.
Qed.

Local Lemma YjJf {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(YeqX s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_bf))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_bf eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_bf eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_bf eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_bf eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(YeZp s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcG s t(strlit "buffer_read")_ _ ls rt r
Code buffer_quiet_bf Enter Run Flow)as(ret & ->).
pose proof scratch_word_bf as Narrow.
destruct(YbbY(set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition YjI3(vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition Ygp7 {F}(a:word 64):Prop:=
forall(s:state 64 F)args vs body ls rt,
code s=Yi ->
QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YjI3 vs scratchStart ->
YnE a s body ls.

Theorem Yjdj input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site mR args ->
QJ.entry_call caller mR args(Qhn.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaoo ev a ->
@Ygp7 HostMemory.HostMemory a ->
YnE a caller(Qhn.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_bf Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_bf;lia).
refine(Ycv3 isWR caller mR args _ ls rt ev a Code modular_portable_bf Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart
(Qhn.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YbCy)
retsR_sound rrelR_sound).
- exact(Yciw scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ en Code _ _ AtSite)as Cs.
pose proof(YRu isWR(Qhn.bodyof mR)en rS
YeJ9 b be p s f actual Code modular_helpers_checked_bf At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(YbWi scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold YeJ9 in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(Yani s out f actual bd als art r Cs Heap Enter Run a).
+ apply YqT in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(YBm caller mR args _ ls rt ev Code modular_portable_bf Entry Active
_ _ AtSite)as Current.
exact(YcCi s(strlit "charge_gas")actual bd als art ev a[]Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
* exact(YjJf s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(YjJi s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(YjJo s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(YfT0 s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_bf))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(Ycix scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QadD.

Module Qtu.
Import QKo.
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
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import QQs QrU Qacq QacL Qac9 Qado QadD.
Local Definition YfQu:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_bf:
forallb(fun f=>memb f YfQu)YaYa=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma YkbU f:Yoh f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold Yoh;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(YqT _ _(proj1(forallb_forall _ _)portable_cases_checked_bf f In))as Cases.
unfold YfQu in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev_bf:Yme(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma Yimf input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.

Theorem YeAE input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args YgL ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaoo ev a ->
let en:=set_locals ls(dec_clock caller)in
@Ygp7 HostMemory.HostMemory a ->
evaluate(YgL,en)=(r,t) ->Yaf r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(Yimf input ctxt initial k Decls)as C0.
pose proof(YN _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)YgL en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(Yzm _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_bf)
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
destruct(YkbU f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YjbQ input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YjbW input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(Yjb2 input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(Yjb8 input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(Yjce input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply Yn;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(Yb1n input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(Yjdj input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.




Import Qo6 QZ.
 
End Qtu.

Module QadE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qam Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_cell_callee f:=Ya45 f ||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:YeM(Ylk Ya45)dispatch_cell_callee YjT=true.
Proof. vm_compute;reflexivity. Qed.
Import QKo QrU Qtu.
Theorem YjdG input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)YjT mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YG ev ->
scratchStart<=w2n a ->Yaoo ev a ->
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
* rewrite(YeAE input ctxt initial k p s args ls rt ev a rr t D
(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(YZQ a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End QadE.

Module QtT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qak QkT QY Q8t.
Local Opaque guestAst.
Import QKo QrU QadE.
Theorem Yga1 input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YG ev ->
scratchStart<=w2n a ->Yaoo ev a ->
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
rewrite(YjdG input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow || contradiction.
Qed.
End QtT.

Module Qzy.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import QK7 Qyh QBw QTM Qdi Qek Qak Qa1 Qca QaK Qbj Qbp QPf Qjf QU QT QN.
Open Scope N_scope.
Definition Yczd x:=negb(x=?86) && negb(x=?87) &&
negb(existsb(N.eqb x)YauJ) && negb(x=?81).
Definition YajN:=List.filter Yczd Yabq.
Example funded_residual_bytes_checked:YajN=
[32;49;55;57;59;60;62;63;71;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold YajN;rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.

Definition YgUf {F}(s:state 64 F):=exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
List.In(w2n b)YajN.

Local Lemma YkK5(test bank:N->bool)x:
x<256 ->bank x=false ->test x=true ->
List.In x(List.filter test(List.map N.of_nat
(List.filter(fun i=>negb(bank(N.of_nat i)))YyO))).
Proof.
intros Range Bad Keep;apply filter_In;split;[|exact Keep].
apply in_map_iff;exists(N.to_nat x);split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;lia|now rewrite N2Nat.id,Bad].
Qed.

Lemma Ye0I {F}(s t:state 64 F)j:after_mload_cases s t j ->
YbM s t j \/YgUf s.
Proof.
intros([Clean|([Clean|(pc & b & Pc & Fetch & Bad & J & Ji)] & NoAr)] & [Clean0|NoLoad]);
try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
refine(YkK5 Yczd Ypr(w2n b)_ Bad _).
- exact(w2n_lt b).
- assert(A:existsb(N.eqb(w2n b))YauJ=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply NoAr.
apply existsb_exists in E as(v & Iv & Eq);apply N.eqb_eq in Eq;subst v;exists pc,b;auto. }
assert(L:w2n b<>81).
{ intro E;apply NoLoad;exists pc;split;[exact Pc|].
change(eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(n2w(w2n b))))in Fetch.
now rewrite E in Fetch. }
apply N.eqb_neq in J,Ji,L;unfold Yczd;now rewrite J,Ji,A,L.
Qed.
End Qzy.

Module Qux.
Import QY.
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
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko Qfm.

Import QLP Qn1.

Open Scope N_scope.

 
Theorem YkUA input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
(forall s t ev,reached QG.entry_call start preparation s ->YD s ev ->lower<=clock t ->
evaluate(preparation,s)=(None,t) ->YctO s t ev) ->
(forall s t ev,reached QG.entry_call start Ycq s ->YD s ev ->lower+1<=clock t ->
evaluate(Qcl.start_call,s)=(None,t) ->YctO s t ev) ->
forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y15 head.
Proof.
intros D start U P Prep Begin head At Time ev rec E Cur.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ybat _ _(proj1 M)At)as(x & y & Cl & Cy & Xt & Call & End).
destruct(YccK start x(proj1 M)Xt)as(post & z & T & Ready & Store & Eq & w & Snap).
destruct(Yauc start post(proj1 M)Ready)as(open & s & op & fin & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Ycpy input ctxt s0 k lower s D U P Site ltac:(lia))
as(child & r & Fr & Lo & Gap & (Ev & R & Empty & Stack) & Bank).
pose proof(YOm s post(YN _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybi _ _ _ _ Store)as(_ & G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
assert(Head:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals head)key=FLOOKUP(globals x)key).
{ intros key[->| ->];rewrite(f_equal snd End:globals head=globals y).
- exact(Yao _ _(proj1 active_writer_table)(Qcl.start_call,x)(YN _ _(proj1 M)_ _ Xt)eq_refl _ _ Call).
- exact(Yao _ _(proj2 active_writer_table)(Qcl.start_call,x)(YN _ _(proj1 M)_ _ Xt)eq_refl _ _ Call). }
unfold YD in E,Ev;rewrite Head,KeysX,Ev in E by auto;injection E as <-.
rewrite Head,KeysX,R in Cur by auto;injection Cur as <-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbE _ _ _ _ _ _(Ydy z _ r 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_ & _ & Keep).
assert(Fields:YctO s head child).
{ intros a A;rewrite(f_equal fst End:memory head=memory y).
rewrite(Begin x y child Xt ltac:(unfold YD;rewrite KeysX by auto;exact Ev)ltac:(lia)Call a A).
rewrite Keep;[rewrite(f_equal fst Eq:memory z=memory post);exact(Prep s post child Site Ev ltac:(lia)Run a A)|].
pose proof(proj2(Yaoa child r a Fr Gap A))as Above.
intro Bad;subst a;rewrite Yq in Above by(pose proof(w2n_lt child);lia);lia. }
destruct(YepR start head(proj1 M)At)as(r0 & R0 & fp & top & Fp & Top & Order).
rewrite Head,KeysX,R in R0 by auto;injection R0 as <-.
pose proof(Yn _ _ _ _ _ _ At(Ycf head _(prefix_entry head)))as Loop.
destruct(YlZ start _ Ycc(lower+1)M(Yad _ _ _ D)U P eq_refl Loop Time)
as(h & f & sp & (_ & Fp' & _) & _ & _ & Floor & _);change(FLOOKUP(globals head)(strlit "frame_mem_ptr")=Some(ValWord f))in Fp'.
rewrite Fp in Fp';injection Fp' as <-.
split.
- apply(YaC0 s head child Stack Fields);exists fp,top;intuition lia.
- destruct Bank as(b & cap & top0 & B & C & _ & _ & Side).
exists b,cap,top;assert(W:forall i,List.In i[8;16;232] ->Yj head child i=Yj s child i)
by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia.
Qed.

 



Import QZg Qeo QbQ QmT Q41 Qet QjD Qtz Qel.

 
End Qux.

Module QwP.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qxx Qph Qfg QpU QYb Q2O Qahq Qahj QcY Qy9 Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QG QnM QkF QtE QeP Qb2 QcB Qau Qaj QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst baselineSubmission YT6.
Import Relations.Relation_Operators.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Definition YfGK {F}(x y:state 64 F):=
Yal Yap x=true /\ evaluate(YU,dec_clock x)=(None,y).
Definition YhUT {F}(start target:state 64 F):=
exists head before after,reached QG.entry_call start driver head /\QbE.driver_prefix head before /\
YfGK before after /\Yal Yap after=true /\
31<=YcGJ before /\YcGJ after<31 /\
clos_refl_trans _ YfGK after target.








Definition Yel8 {F} root(start:state 64 F)credit:=forall s t b price n,
let e:=opcode_returned b price in
reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->
evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->Ysm(dec_clock s)t e ->
YcEJ e ->Yfv s n ->2^64<=n<=credit ->Ycfo s t ->
(exists ev,YD s ev /\w2n(Y8(memory s)ev 64)=18446744073709551615) ->
Ylol s b ->YhUT start s ->exists m,Yfv t m /\m<n.
End QwP.

Module Qaeu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbnk QaR Qaqq QdY QfT QcT Qeo QZc QJ Qao Qaf QG QfU QaA Qbb QaT QaO QU QaI QY.
Open Scope N_scope.

Definition YeSG {F}(start:state 64 F):=forall en site s xs b ls rt,
reached QG.entry_call start YaF en ->reached YaF en site s ->
YJ site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->
let call:=set_locals ls(dec_clock s)in exists bs tx msg fence first owns,
YZ call bs tx msg fence first owns /\
(forall ev tab key,YDl call warm_addresses ev tab key ->Yaj call msg 152 tab).

Theorem YkeE {F}(start:state 64 F):
YeSG start ->YdO1 start.
Proof.
intros Rows en site s xs b ls rt Root Visit H E field h tab key At;right.
destruct(Rows en site s xs b ls rt Root Visit H E)as(bs & tx & msg & fence & first & owns & Tables & Address).
set(call:=set_locals ls(dec_clock s))in *.
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
assert(Slot:YbO3 call bs tx msg tab).
{ destruct field.
- destruct At as(G & Dom & Slot & _);rewrite B in G;injection G as <-.
exists bs,(block_rows++[YaC]),YaC;split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- destruct At as(G & Dom & Slot & _);rewrite T in G;injection G as <-.
exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- destruct At as(G & Dom & Slot & _);rewrite T in G;injection G as <-.
exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Address h tab key At)]]. }
destruct(YchJ call bs tx msg fence first owns tab Tables Slot)as(top & r & Ptr & Fit & Id & Ready & _).
exists top,r;auto.
Qed.
End Qaeu.

Module Qahr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfc QW2 QZg QWv Qeo Qap Qy9 QG QQ QT QN QJ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QaQ QdH QbU Qag Qaf QpM QMk QMC Qah Qce QUc QBw.
Import Qab QZ Qc5 QaaB QYb.
Open Scope N_scope.
Import QpU QaaB.
Import QacA QbP QQ8 QaE QA5 QDD Qfc QaOZ Qaw Qaz Qap QXq QiN QbF Qb1 QkD QdE.
Example opening_arena_check:arena_check(Yp4 YbKP(strlit "frame_new"))YfI=true.
Proof. vm_compute;reflexivity. Qed.

Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx en=Yx prep ->Y7 en.
Proof.
intros M B U P Site Time Same.
destruct(Yasz start prep(proj1 M)Site)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(YX9 op z ret Run)as Tick.
pose proof(Y3X start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(YvL _(YbYL YbKP(strlit "frame_new")YdII)
YfI opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp & fp & sp & Pointers & Place);exists hp,fp,sp;split;[|exact Place].
unfold YaL;rewrite(f_equal snd Same:globals en=globals prep).
change(YaL(Yl prep)hp fp sp);rewrite End;exact Pointers.
Qed.
End Qahr.

Module Qq5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfc QW2 QZg QWv Qeo Qap Qy9 QG QQ QT QN QJ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QaQ QdH QbU Qag Qaf QpM QMk QMC Qah Qce QUc QBw.
Import Qab QZ Qc5 QaaB QYb.
Open Scope N_scope.
Import QpU QaaB.
Import QacA QbP QQ8 QaE QA5 QDD Qfc QaOZ Qaw Qaz Qap QXq QiN QbF Qb1 QkD QdE.
Example opening_arena_check:arena_check(Yp4 YbKP(strlit "frame_new"))YfI=true.
Proof. vm_compute;reflexivity. Qed.

Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx en=Yx prep ->Y7 en.
Proof.
intros M B U P Site Time Same.
destruct(Yasz start prep(proj1 M)Site)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(YX9 op z ret Run)as Tick.
pose proof(Y3X start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(YvL _(YbYL YbKP(strlit "frame_new")YdII)
YfI opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp & fp & sp & Pointers & Place);exists hp,fp,sp;split;[|exact Place].
unfold YaL;rewrite(f_equal snd Same:globals en=globals prep).
change(YaL(Yl prep)hp fp sp);rewrite End;exact Pointers.
Qed.

Import Qe6.
End Qq5.

Module Q37.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd QU QhP Qav QbL Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import panSem.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QxK QyF Qzx.
Import SourceSemantics.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Import Qaw Qae.
Import QVC.
Import extra.
Import finite_map alist.
Import QJ Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QlF QcL Qae3 QZd QaK Qiq.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Ycnk(p:prog 64):bool:=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _ =>bool_decide(f=strlit "mem_init" \/ f=strlit "frame_mem_release")
|_=>false end.
 
Definition YcQV:=outside_names(map strlit["finish_child";"run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++QU5.YFD).
Example fp_family_table:forallb(YaE Ycnk YcQV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fp_dispatch_root:excludes_site Ycnk YcQV Yz=true.
Proof. vm_compute;reflexivity. Qed.

 
Definition alloc_site(p:prog 64):bool:=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _ =>bool_decide(f=strlit "frame_mem_alloc")
|_=>false end.
Example alloc_site_checks:
forallb(YaE alloc_site YlE)(functions guestAst)=true /\
forallb(YaE alloc_site Yjl)(functions guestAst)=true /\
excludes_site alloc_site Yjl Yf2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ya11 {F}(s u:state 64 F)p lower:
mapped s ->base_addr s=n2w sourceBase ->
YC QG.entry_call s lower ->YB QG.entry_call s lower ->
alloc_site p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y7 u.
Proof.
destruct alloc_site_checks as(A & B & C).
apply(YkX alloc_site s u p lower A B).
- reflexivity.
- reflexivity.
- exact C.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.

Definition Y7L(floor:N)(gs:fmap mlstring(panSem.v 64)):=exists fp,FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\floor<=w2n fp.
Lemma Ycnj floor g h:FLOOKUP h(strlit "frame_mem_ptr")=FLOOKUP g(strlit "frame_mem_ptr") ->Y7L floor g ->Y7L floor h.
Proof. intros E(fp & Fp & L);exists fp;rewrite E;auto. Qed.
Lemma YiPn floor g h:(forall k,List.In k YHv ->FLOOKUP h k=FLOOKUP g k) ->Y7L floor g ->Y7L floor h.
Proof. intros Eq;apply Ycnj,Eq;right;left;reflexivity. Qed.

Section FrameFloor.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=Yi.
Hypothesis RootExcl:excludes_site Ycnk YcQV root=true.
Hypothesis RootSafe:YpF root.
Variable floor lower:N.
Hypothesis Arenas:forall p s args,reached root en p s ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s.
Lemma YfZ0(s:state 64 F)p f args:reached root en p s ->YJ p f args ->f=strlit "mem_init" \/f=strlit "frame_mem_release" ->False.
Proof.
intros At Here Bad;pose proof(YaT Ycnk YcQV fp_family_table root en p s Code RootExcl At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[Ycnk]in Good;
rewrite(proj2(bool_decide_spec _)Bad)in Good;discriminate Good.
Qed.
Lemma YfZ3 p s q u:reached root en p s ->YbYt p s q u ->YVZ(Y7L floor)lower q u.
Proof.
intros Site(f & args & ls & sh & In & Here & Enter & ->)r t Run Ok Low Ord.
pose proof(YN _ _ Code _ _ Site)as Cs;pose proof Enter as(vs & Args & Look & Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold Ycfq in Ex;rewrite D in Ex;pose proof(YbSV _ false Ex _ _ _ Run)as Exit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock t<=clock s-1)in Tk.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Ycnj floor(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold YbGq in All;rewrite D in All;rewrite forallb_forall in All.
assert(A:List.In(strlit "frame_mem_ptr")YHv)by(right;left;reflexivity).
exact(YbUq 8 _ _(All _ A)(set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(YfZ0 s p _ args Site Here(or_introl eq_refl)).
- apply(Ycnj floor(globals s));[|exact Ord].
refine(Yvk _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(Ycnj floor(globals s));[|exact Ord].
refine(Yvk _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(YdY _ _ _ _ _ _ _ _ YyY Look)as(n & _ & N & ->).
destruct(Yya n(set_locals ls(dec_clock s))t v Cs N Run)as(old & low & S & Fp & Above & Room & _ & _ & G).
apply(Ycnj floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- destruct(YdY _ _ _ _ _ _ _ _ Qav.release_lookup Look)as(w & -> & W & ->).
destruct(Yas6 _ _ _ s t w v Look Run)as(G & _).
apply(Ycnj floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- assert(Dl:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Dl Look)as(n & _ & Arg & ->).
destruct(Arenas p s args Site Here ltac:(lia))as(hp & fp & sp & (Hp & Fp & Sp) & (O1 & O2 & O3 & O4 & O5 & _)).
destruct(Yeuv(set_locals ls(dec_clock s))t fp sp n v Cs Fp Sp O4 O5 Arg Run)as(_ & _ & G & Le & _).
destruct Ord as(fp0 & F0 & L0);change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in F0;rewrite Fp in F0;injection F0 as <-.
exists(Yaa fp n);rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[split;[reflexivity|lia]|exfalso;exact(Ne eq_refl)].
- exfalso;exact(YfZ0 s p _ args Site Here(or_intror eq_refl)).
Qed.
Lemma YfZ1 x:reached root en(fst x)(snd x) ->YpF(fst x) ->YVZ(Y7L floor)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbZW YHv(Y7L floor)_ lower p s(YN _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply YiPn;intros k In;apply Eq;exact In.
- intros q u Edge;destruct(YaiG p s q u Edge(YN _ _ Code _ _ Site)Safe)as[Child|Writer].
+ exact(IH(q,u)(YLd _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+ exact(YfZ3 _ _ _ _ Site Writer).
Qed.
Theorem YfZZ r t:evaluate(root,en)=(r,t) ->Y5D r ->lower<=clock t ->Y7L floor(globals en) ->Y7L floor(globals t).
Proof. intros Run Ok Low Init;exact(YfZ1(root,en)(reached_root _ _)RootSafe r t Run Ok Low Init). Qed.
End FrameFloor.

Example dispatch_directly_safe:YpF Yz.
Proof. intros k In;vm_compute;reflexivity. Qed.

 
Theorem Ybd4 {F}(en t:state 64 F)floor lower r:
code en=Yi ->
(forall p s args,reached Yz en p s ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s) ->
evaluate(Yz,en)=(r,t) ->Y5D r ->lower<=clock t ->Y7L floor(globals en) ->Y7L floor(globals t).
Proof.
intros C Ar;exact(YfZZ Yz en C fp_dispatch_root dispatch_directly_safe floor lower Ar r t).
Qed.
End Q37.

Module Qafh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QdO.
Import QKc QUS QzF Q9w QTx Qh8 Qdi.
Import QuS Qep QcE QeL Qbr Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.

Import Qpu Qgb Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qa8 Qbl Qat QeK QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi QbA QcK Qgn Qaj QgB QiX QnL.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.

Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import QBE QoH QQl Qak.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import Qc6 Qai Qao Qaw Qcy.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg.
Import Q0Q QBw QMz QbQ.
Import QUc QsD QaN.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.

Import Qeo QZg Qk7 Qku QK7 Qn1 Qxx QbS QcY Qaj Qau Qgw QBw QbZ Qji.
Import QaeM QVa.
Import QUc.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ QgZ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import Qae.
Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import QaK Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.

Import Qqu Q37 Qox QcL Qc6 QiT.

Open Scope N_scope.
Local Opaque evaluate.

Lemma Ycgd {F}(start s:state 64 F):YbL start s ->YbL start(dec_clock s).
Proof.
intros(ev & rec & tail & root & stack & Live & Nest & Spill & L & Banks & Buf & Ch).
destruct(YTB start s(dec_clock s)root stack ev rec tail Nest Spill L
ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp & La).
exists ev,rec,tail,root,stack;split;[exact Live|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Banks|split;[exact Buf|exact Ch]]]]]].
Qed.

 




Import QHo.
 
End Qafh.

Module Qafi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QdO.
Import QKc QUS QzF Q9w QTx Qh8 Qdi.
Import QuS Qep QcE QeL Qbr Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.

Import Qpu Qgb Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qa8 Qbl Qat QeK QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi QbA QcK Qgn Qaj QgB QiX QnL.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.

Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import QBE QoH QQl Qak.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import Qc6 Qai Qao Qaw Qcy.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg.
Import Q0Q QBw QMz QbQ.
Import QUc QsD QaN.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.

Import Qeo QZg Qk7 Qku QK7 Qn1 Qxx QbS QcY Qaj Qau Qgw QBw QbZ Qji.
Import QaeM QVa.
Import QUc.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ QgZ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import Qae.
Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import QaK Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 Qox QcL Qc6 QiT.
Import QHo.
Import Qku QRg Qsg Qjf.
Import QQQ QI4 Qyh QGu QuN Qor.
Import QK7 QSC QMz QbQ.
Import QBw QTM QmK QEB QBq.
Import QOG Qga QbA QcK.
Import Base.
Import Qku Qeo Qn1 QG Qai Qxx Qaj Qau QQ QT QN.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QMD QBL QyP Qsg Qj6 Qpp QHr Qr9.

Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc Qjf.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma Yfti {F}(start s t:state 64 F):
YbL start s ->evaluate(YU,s)=(None,t) ->
(forall ev rec,Yaw s ev rec ->YG ev ->w2n rec+104<=w2n ev ->Ydo s t ev rec) ->
(forall ev,YD t ev ->Yab t ev) ->
(forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
YbL start t.
Proof.
intros(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks & Buf & fp & Fp & Chk)Run Obs BufT Mono.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Obs ev rec Live Fr Gap)as(Next & Keep).
destruct(YTB start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp & La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YaP2 s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt;pose proof Bt as(fp' & Fp' & _).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(YdK9 s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.

Lemma Yeh5 {F}(s t:state 64 F)j:YbM s t j ->YqC s t j.
Proof. intro C;unfold YqC,YfoX,Yfop,QTM.after_mload_cases,Ybnf;repeat split;left;exact C. Qed.

 
Theorem YhHm input ctxt s0 k x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU(dec_clock x) ->mapped(dec_clock x) ->
YbL start(dec_clock x) ->Y7(dec_clock x) ->
evaluate(YU,dec_clock x)=(None,y) ->source_work YI YU(dec_clock x)=Some j ->
(forall ev,YD y ev ->Yab y ev) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
YabV(dec_clock x)y j ->
(YqC(dec_clock x)y j ->YbL start y) ->
YbL start y.
Proof.
intros D start Iter M Bh Arena Run W P1 P2 Un Res.
set(s:=dec_clock x)in *.
assert(T:(forall ev rec,Yaw s ev rec ->YG ev ->w2n rec+104<=w2n ev ->Ydo s y ev rec) ->YbL start y)
by(intros O;exact(Yfti start s y Bh Run O P1 P2)).
destruct(classic(Ybbg s y j))as[AJ|NJ].
2:{ apply T;intros ev rec L Fr Gap;destruct(YdCb s y ev rec j M Fr Gap L Run W Un)as[A|B];[contradiction|exact B]. }
destruct(classic(YbM s y j))as[Cl|NC];[exact(Res(Yeh5 s y j Cl))|].
destruct(classic(Ya2b s))as[Af|NAf].
{ apply T;intros ev rec L Fr Gap;destruct(Ydic input ctxt s0 k s y ev rec j D Iter M Fr Gap L Run W Af)as[C|B];[contradiction|exact B]. }
assert(A1:Ybnf s y j)by(right;exact(conj AJ NAf)).
destruct(classic(YbMo s))as[PM|NPM].
{ apply T;intros ev rec L Fr Gap;exact(YdG0 s y ev rec j M Fr Gap L Run W NC Arena PM). }
assert(NMF:~Ybho s).
{ intro MF;apply NPM;apply(YgpY s);[|exact MF].
exact(YapT(dec_clock s)s eq_refl(proj2(YbnP start s Bh))). }
destruct(classic(YbiA s))as[PB|NPB].
{ apply T;intros ev rec L Fr Gap;exact(Ydbz false s y ev rec j M Fr Gap L Run W NC Arena PB). }
destruct(classic(Y6f true s))as[PW|NPW].
{ apply T;intros ev rec L Fr Gap;exact(Ydbz true s y ev rec j M Fr Gap L Run W NC Arena PW). }
destruct(classic(Ybk3 s))as[SF|NSF].
{ apply T;intros ev rec L Fr Gap;exact(Yg60 s y ev rec j M Fr Gap L Run W NC Arena SF). }
apply Res;split;[split;[split;[split;[exact A1|right;exact NMF]|right;exact NPB]|right;exact NPW]|right;exact NSF].
Qed.

 



Import Qo3.
 
End Qafi.

Module BBPc.
Import QY.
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
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ QgZ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import Qae.
Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import QaK Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QBL QyP Qsg Qj6 Qpp QHr Qr9.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc Qjf.


Import Qafi Qox Qo3.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem YajZ {F} root(start s t:state 64 F):
panSem.code s=Yi ->reached root start YU s ->evaluate(YU,s)=(None,t) ->
(exists mid fin,reached root start Ybv mid /\evaluate(Ygf,Ya2 s)=(None,mid) /\
Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s /\evaluate(Ybv,mid)=(None,fin) /\t=YcP s fin(strlit "done")) \/
(exists pc u,let call:=Ybj(Ya2 s)pc in eval s(Ya7(strlit "ev")0)=Some pc /\reached root start Yz call /\
evaluate(Yz,call)=(None,u) /\t=Yjq s u pc).
Proof.
intros C At E;destruct(YaR0 _ _ _ _ _ _ _ _ At E)as(x & fin & [= <-] & Sq & B & ->).
destruct(Ya3 _ _ _ _ B)as(mid & Left & Right).
assert(Visit:reached root start Ygf(Ya2 s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YdV1 _ _ _ _ Visit Left)as[(D & Data)|(pc & u & Pc & Path & Call & ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaQ YI Yz(Ybj(Ya2 s)pc))as(n & N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YavL(Ybj(Ya2 s)pc)u n C Call N);
unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in * end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcP,Ya;cbn[set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaQ YI Ybv last)as(j & J);destruct(YbY6 _ _ _ Dl Right J)as(-> & _).
exists pc,u;split;[exact Pc|auto].
Qed.

Theorem Yeca input ctxt s0 k lower head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->~YqC(dec_clock x)y j ->
~(YcJU a op \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->YE4 a ->YE4 u) ->
(YqC(dec_clock x)y j ->YbL start y) ->
YbL start y.
Proof.
intros D start U P At Past On Run Cut Bx W OtherB ShortRes.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(Qaa.Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(YqC(dec_clock x)y j))as[AS|NAS];[exact(ShortRes AS)|].
assert(NC:~YbM(dec_clock x)y j)by(intro C;exact(NAS(Yeh5 _ _ _ C))).
destruct(YajZ _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc & u & Pc & Site & Body & Ey)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(YaQ YI Ybv mid)as(j' & J').
apply(YDe(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P1:forall ev,YD y ev ->Yab y ev).
{ assert(Live:YE4(dec_clock x))by exact(proj2(YbnP start x Bx)).
assert(Cu0:lower<=clock u)by(subst y;exact Cut).
assert(By:YE4 y).
{ subst y;set(a:=Ybj(Ya2(dec_clock x))pc)in *.
pose proof(YapT(dec_clock x)a eq_refl Live)as La.
destruct(YQv a u Body)as(op & Fetch);apply(YapT u);[reflexivity|].
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(classic(YcJU a op))as[C|Bad];[exact(YhZs a u op C Fetch Ma La Body)|].
destruct(classic(95<=w2n op<=127 \/ 144<=w2n op<=159))as[Rg|OtherByte];[|exact(OtherB pc u op Pc Site Body eq_refl Fetch NAS ltac:(tauto)La)].
destruct La as(ev & rec & Fr & Gap & Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YaiS a u ev rec(w2w op)Fetch Ma Fr Gap Stack);[|exact Body].
intros z r Call Flow;destruct Rg as[Pu|Sw].
- destruct Arena as(hp & fp & sp & (Hp & _) & _ & Hi & _).
exact(Yi7U(w2n op)(YaY a(w2w op))z ev rec hp r Pu eq_refl Ma Fr Hp Hi(YL1 a _ ev rec eq_refl Stack)Call Flow).
- exact(YlrK(w2n op)(YaY a(w2w op))z ev rec r Sw eq_refl Ma Fr(YL1 a _ ev rec eq_refl Stack)Call Flow). }
intros ev Ev;destruct By as(ev' & rec' & _ & _ & (Sy & Bf)).
unfold YD in Ev;pose proof(proj1 Sy)as Ev';unfold YD in Ev';rewrite Ev in Ev';injection Ev' as <-;exact Bf. }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Y7L(w2n fp)(globals(Ybj(Ya2(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybj(Ya2(dec_clock x))pc)p s ->
YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Ya11 start s p lower M(Yad _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Ybd4 _ u(w2n fp)lower None(YN _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
exact(YhHn start(dec_clock x)y j Mi(Ycgd start x Bx)Arena Run W P1 P2
(fun Un=>YhHm input ctxt s0 k x y j D Inside Mi(Ycgd start x Bx)Arena Run W P1 P2 Un(fun AS=>False_rect _(NAS AS)))).
Qed.

 
Definition Yfto {F}(start:state 64 F)lower:=
(forall head x y j pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->~YqC(dec_clock x)y j ->
~(YcJU a op \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->YE4 a ->YE4 u) /\
(forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
YqC(dec_clock x)y j ->YbL start y).

Theorem Yftu input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yfto start lower ->Ycgc start lower.
Proof.
intros D start U P(OtherB & Short)head x y j At Past On Run Next Cut Bx W.
exact(Yeca input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W
(fun pc u op=>OtherB head x y j pc u op At Past On Run Next Cut Bx W)(Short head x y j At Past On Run Next Cut Bx W)).
Qed.
End BBPc.

Module QuP.
Import QY.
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
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.


Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.


Import BBPc Qzr Qx9 Qr9 Qjf.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma YfWC(op:word 8):Ypr(w2n op)=true ->
~(YvU YcE 3(w2w op)=true \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->w2n op=231 \/w2n op=232.
Proof.
intros C Not;unfold Ypr in C;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;[left|right];exact A.
- exfalso;apply Not;unfold Y9n in Old;apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up;right;right;lia.
+ unfold YaJl in Placed;apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B;right;left;lia.
* left;exact Static.
Qed.

 
Lemma Ygwo {F}(s y:state 64 F)j pc(op:word 8):
eval s(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w op)) ->~YqC s y j ->
~(YcJU(Ybj(Ya2 s)pc)op \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->
(w2n op=231 \/w2n op=232) \/(w2n op=86 \/w2n op=87) \/Ya2b s \/Ybho s \/
YbiA s \/Y6f true s \/Ybk3 s.
Proof.
intros Pc Fetch NAS NB.
destruct(classic(Ya2b s))as[A|NA];[right;right;left;exact A|].
destruct(classic(Ybho s))as[Mf|NMf];[right;right;right;left;exact Mf|].
destruct(classic(YbiA s))as[Pb|NPb];[right;right;right;right;left;exact Pb|].
destruct(classic(Y6f true s))as[Pw|NPw];[right;right;right;right;right;left;exact Pw|].
destruct(classic(Ybk3 s))as[Sf|NSf];[right;right;right;right;right;right;exact Sf|].
assert(NAJ:~Ybbg s y j).
{ intro AJ;apply NAS;split;[split;[split;[split;[right;exact(conj AJ NA)|right;exact NMf]|right;exact NPb]|right;exact NPw]|right;exact NSf]. }
destruct(Ypr(w2n op))eqn:E.
- left;apply(YfWC op E);intros[S|R];apply NB;[left;left;exact S|right;exact R].
- right;left;destruct(N.eq_dec(w2n op)86)as[->|N86];[left;reflexivity|].
destruct(N.eq_dec(w2n op)87)as[->|N87];[right;reflexivity|].
exfalso;apply NAJ;right;exists pc,op;auto.
Qed.

Import QVa QBw QcL Qc6.

 
Definition YacK {F}(start:state 64 F)lower(C:state 64 F->word 8->Prop):=
forall head x y j pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->~YqC(dec_clock x)y j ->
C(dec_clock x)op ->YE4 a ->YE4 u.

Definition Yftp {F}(start:state 64 F)lower:=
YacK start lower(fun _ op=>w2n op=231 \/w2n op=232) /\YacK start lower(fun _ op=>w2n op=86 \/w2n op=87) /\
YacK start lower(fun s _=>Ya2b s) /\YacK start lower(fun s _=>YbiA s) /\
YacK start lower(fun s _=>Y6f true s) /\YacK start lower(fun s _=>Ybk3 s) /\
(forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
YqC(dec_clock x)y j ->YbL start y).

 
Theorem YgUn input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yftp start lower ->Yfto start lower.
Proof.
intros D start U P(Ext & Jmp & Ari & Byt & Wid & Sho & Short);split;[|exact Short].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS NB La.
destruct(Ygwo(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- exact(Ext head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS E La).
- exact(Jmp head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La).
- exact(Ari head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Mf as(pc' & Pc' & F81);rewrite Pc in Pc';injection Pc' as <-.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YdGZ a u(path_mapped _ _ _ _ M Site)Arena F81 Body La).
- exact(Byt head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Wid head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- exact(Sho head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La).
Qed.

 
End QuP.

Module Qahs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Import Q2A QUY QauE QBl Qni.
Import Qjf QV7 Qbe QdC.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.
Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Qsg Q2A.
Import QdN QO3 QQX Qcf.
Import Qma Qeg.
Import Qvk Qpf QT2 QUi.
Import QQ4 QUr QQY Qp2 QzD QAj.
Import Qjp QjL Qq7 Qbh Qeq Qbq.
Import QN4 QpG QsG QoK QAC Q8F QGr Qgb.
Import Qt3 Q06 QOF Qf7 Qjz QjA QK1 QqM QbS QBl Qni QdO Qjg QBm QDE.
Import Q7J QRg Qk5.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.


Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QmC QlM.
Import QbQ Qcf.
Import QhE QoH Qet QBE QHo Qsg QVa.

 
Lemma Ycg6 {F} stmt(s:state 64 F)ev rec:mapped s ->YG ev ->
forall site f args,YcE f=true ->YJ site f args ->YcC stmt s(fun x=>Yik x ev rec)site f args.
Proof.
intros M Fr;set(P:=fun x:state 64 F=>Yik x ev rec).
intros site f args Check Here x body ls rt o z Visit((Ex & Cur & Empty & Sx) & Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key YaOk ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YAd f Check))as K.
exact(Ybw key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YD z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\Ybd z).
{ split;[unfold YD;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w & Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Yge z ev ->Yab z ev ->P z)by(intros St Buf;split;[unfold Ya0;tauto|exact Buf]).
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ apply Finish;[exact(YaK4 x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Ybzc x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Ybv4(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yej x _ ev eq_refl Gx))].
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args body ls rt(proj1 Mx)Enter)as(-> & Width).
apply Finish;[exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Ya7y(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yej x _ ev eq_refl Gx)).
Qed.

 
Theorem YjlN {F} conditional(s t:state 64 F)ev rec r:
mapped s ->YG ev ->Yik s ev rec ->evaluate(jump_body conditional,s)=(r,t) ->YaU r ->Yik t ev rec.
Proof.
intros M Fr Live Run Flow.
set(P:=fun x:state 64 F=>Yik x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(YrU x y ev rec Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:YdX(jump_body conditional)s P(jump_body conditional)).
{ refine(YaHn(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as((Ev & Cur & Empty & St) & Buf).
assert(A:eval x(Yfl(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(Ydy x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(YbyH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YKr _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
assert(Fields:forall i,8<=i<=232 ->Yj y ev i=Yj x ev i)by(intros i Hi;apply Keep;right;rewrite !Off by lia;lia).
split.
* split;[unfold YD in *;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybd in *;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & B8 & B16 & B232 & Rest);exists base,sp,cap,fp,top.
rewrite(Fields 8)by lia;rewrite(Fields 16)by lia;rewrite(Fields 232)by lia;rewrite Gl;tauto.
* apply(Yio x y ev);[rewrite Gl;reflexivity|intros i I;apply Fields;unfold Ymm in I;lia|exact Buf].
+ intros x res y At L E Good;exact(Yr8 q x y ev rec 2 res Old(path_mapped _ _ _ _ M At)Fr L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(YbP 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(YrU x z ev rec Eq L).
+ exact(Yoq(jump_body conditional)s P T YcE(Ycg6(jump_body conditional)s ev rec M Fr)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

 
Theorem Ycqq {F} conditional(s t:state 64 F):
mapped s ->eval s Yan=Some(ValWord(n2w(YED conditional))) ->
evaluate(Yz,s)=(None,t) ->YE4 s ->YE4 t.
Proof.
intros M Fetch Call(ev & rec & Fr & Gap & L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YaiS s t ev rec(n2w(YED conditional))Fetch M Fr Gap L);[|exact Call].
set(en:=YaY s(n2w(YED conditional)));intros z r Run Good.
destruct(Yb10 conditional)as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>Yik x ev rec)r Route Look eq_refl M(fun x y=>YrU x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YjlN conditional(set_locals FEMPTY(dec_clock en))y ev rec o M Fr L Body);
destruct o as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qahs.

Module BBJump.
Import QY.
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
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.


Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.


Import QuP Qahs Qsg.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yftq {F}(start:state 64 F)lower:=
YacK start lower(fun _ op=>w2n op=231 \/w2n op=232) /\
YacK start lower(fun s _=>Ya2b s) /\YacK start lower(fun s _=>YbiA s) /\
YacK start lower(fun s _=>Y6f true s) /\YacK start lower(fun s _=>Ybk3 s) /\
(forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
YqC(dec_clock x)y j ->YbL start y).

Theorem residuals5_of_6 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yftq start lower ->Yftp start lower.
Proof.
intros D start U P(Ext & Ari & Byt & Wid & Sho & Short).
split;[exact Ext|split;[|exact(conj Ari(conj Byt(conj Wid(conj Sho Short))))]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Jm as[E|E];rewrite E in Fetch.
- exact(Ycqq false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(Ycqq true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.

 
End BBJump.

Module QahY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Import QMD QBL QyP Qsg Qj6 Qpp QHr Qr9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.

Import Qj6 Qpp Qa0.
Import QbyS QbJl QPC QHo.
Import Qaa1 QaX Qbd.
Import Qb8N Qeg.
Import QBE QoH.
Import Qet QbQ.
Import Qi6 QdX Qcf Qac Qag QQ QG Qbe Qaf QT QN Qap QZ QY QbF QaE QdS Qbr QaV Qer QeL Qd6 Qca QU Qam QJ Qrd Qahf QbSi QbXa QbSk QbSj Qb2z Qb2y QbXb QbNG QbCE Q4S QGN Qbp QfD QaK QE6 Qafd Qdw Qak Qh9 QaC QcZ Qao QFP.
Import QbD Qbrd Qbq.
Import extra.
Import QQ QG QaV Qag.
Import Qchn Q2A QUY QLs Qcf Qni QgZ.
Import QyP.

Import Qjf QbJl Q1F QoH Qet QBE QHo QajV QBL Qsg Qahf.

 
Lemma YhQo {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r:
mapped s ->YG ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yik s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaU r ->
Yik t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(YL1 u(set_locals(locals s)u)ev rec eq_refl).
exact(Yhaa en u ev rec i j sp v M Fr eq_refl eq_refl Height FitsI FitsJ(YL1 s en ev rec eq_refl Live)Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

 
Theorem YcmD {F} exchange(s t:state 64 F):
mapped s ->eval s Yan=Some(ValWord(n2w(YJL exchange))) ->
evaluate(Yz,s)=(None,t) ->YE4 s ->YE4 t.
Proof.
intros M Fetch Call(ev & rec & Fr & Gap & L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YaiS s t ev rec(n2w(YJL exchange))Fetch M Fr Gap L);[|exact Call].
set(en:=YaY s(n2w(YJL exchange)));intros z r Run Good.
destruct(YaVl exchange)as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>Yik x ev rec)r Route Look eq_refl M(fun x y=>YrU x y ev rec));[|exact Run|exact Good].
intros y o Body Flow.
assert(Pos:forall(x u:state 64 F)a b i j sp r0,mapped x ->YG ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->Yik x ev rec ->evaluate(YaYb a b,x)=(r0,u) ->YaU r0 ->Yik u ev rec)
by(intros x u a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl;exact(YhQo x u ev rec a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl)).
assert(Ck:forall stmt(x u:state 64 F)fuel r0,Yd9(effect_function YcE fuel)stmt=true ->mapped x ->YG ev ->
Yik x ev rec ->evaluate(stmt,x)=(r0,u) ->YaU r0 ->Yik u ev rec)
by(intros stmt x u fuel r0 C Mx Fx Lx E Fw;exact(Yr8 stmt x u ev rec fuel r0 C Mx Fx Lx E Fw)).
assert(St:forall x:state 64 F,Yik x ev rec ->Ya0 x ev rec)by(intros x Bx;exact(proj1 Bx)).
assert(Dt:forall x u:state 64 F,Yx u=Yx x ->memaddrs u=memaddrs x ->Yik x ev rec ->Yik u ev rec)
by(intros x u E _;exact(YrU x u ev rec E)).
assert(Le:Yik(set_locals FEMPTY(dec_clock en))ev rec)by exact(YL1 s _ ev rec eq_refl L).
destruct exchange.
- exact(YctF ev rec(fun x=>Yik x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
- exact(YctG ev rec(fun x=>Yik x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
Qed.
End QahY.

Module BBSwap.
Import QY.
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
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.


Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs Qsg.

Import BBJump QahY QBL.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yftr {F}(start:state 64 F)lower:=
YacK start lower(fun s _=>Ya2b s) /\YacK start lower(fun s _=>YbiA s) /\
YacK start lower(fun s _=>Y6f true s) /\YacK start lower(fun s _=>Ybk3 s) /\
(forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
YqC(dec_clock x)y j ->YbL start y).

Theorem residuals6_of_7 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yftr start lower ->Yftq start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ex La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
- exact(YcmD false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(YcmD true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.

 
End BBSwap.

Module Qaib.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.
Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qsg Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import QI4 QbGs.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import Qvn Q4t Qau Qaj Qdq QiM QpA Q6P QEi QgS Qbh.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QPL QahU Q7J Qa1 QgZ.
Import QsG QpG Qgw QJR Qjf Qd1 Qaf2 Qer QeL QaiD.
Import QHj QcFE Qb9J QaQ7 Qis Qa3 Qmw Qag Qbz.
Import Qbv.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Import Q2A QUY QauE QBl Qcf Qni.
Import QsG QpG Qgw Qp2 Qpf QV7 Qbe QdC.
Import QcXZ Qaw3 Qaj Qau Qb8.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import Qku QRg Qsg Qjf.
Import QI4 QGu QuN Qor.
Import Qyh Qbh QgS Q7J.
Import QQQ QK7.

Import Qahs QahY QoH Qet QBE QHo Q6P.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Ye5k {F}(s t:state 64 F)ev rec:
YG ev ->globals t=globals s ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
Yik s ev rec ->Yik t ev rec.
Proof.
intros Fr G Keep((V & Cur & Empty & Stack) & Buf).
pose proof(YET s t ev Fr Keep)as Fields.
split.
- unfold Ya0,YD,Ybd in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- apply(Yio s t ev);[rewrite G;reflexivity|intros i I;apply Fields;unfold Ymm in I;lia|exact Buf].
Qed.

Lemma YfxJ {F} root(start:state 64 F)ev rec fuel p:
mapped start ->YG ev ->Yd9(effect_function YcE fuel)p=true ->
YdX root start(fun x=>Yik x ev rec)p.
Proof. intros M Fr Ch x r y At L E Fl;exact(Yr8 p x y ev rec fuel r Ch(path_mapped _ _ _ _ M At)Fr L E Fl). Qed.

Lemma YlyO input ctxt s0 k ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YG ev ->
YdX QG.entry_call start(fun x=>Yik x ev rec)(Yh guestFn_op_tload).
Proof.
intros D start Fr;set(P:=fun x=>Yik x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply YaC6;[exact(fun s t=>YrU s t ev rec)| |].
- apply(Ycg6 _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YadS.
+ apply(YfxJ _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+ refine(YcD9 input ctxt s0 k P D(fun x y=>YrU x y ev rec)_ _).
* intros x y(G & H);exact(Ye5k x y ev rec Fr G H).
* intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key & Member & Id);apply bool_decide_spec in Id;subst key.
apply(Ycg6 _ x ev rec Mx Fr site f args);[destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity|exact Here].
Qed.

Lemma YhTX input ctxt s0 k ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YG ev ->
YdX QG.entry_call start(fun x=>Yik x ev rec)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr;set(P:=fun x=>Yik x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply YaC6;[exact(fun s t=>YrU s t ev rec)| |].
- apply(Ycg6 _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YadS.
+ apply(YfxJ _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+ refine(Ychs input ctxt s0 k P D(fun x y=>YrU x y ev rec) (fun x y G H=>Ye5k x y ev rec Fr G H)_).
intros u z r Mu Seen Push Good;refine(Yr8 Yacl u z ev rec 2 r _ Mu Fr Seen Push _);[vm_compute;reflexivity|].
destruct r;exact Good ||contradiction.
Qed.

Theorem Ygs5 input ctxt s0 k s t ev rec(op:word 64)f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
YdX QG.entry_call start(fun x=>Yik x ev rec)body ->
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yik s ev rec ->
evaluate(Yz,s)=(None,t) ->Yik t ev rec.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=YaY s op).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
apply(YaiS s t ev rec op Fetch M Fr Gap Live);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>Yik x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YrU x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside(YL1 s _ ev rec eq_refl Live)Body);destruct o;exact Flow ||contradiction.
Qed.

Theorem YhDJ input ctxt s0 k s z ev rec op r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start dispatcher s ->YYo op=true ->Ya s(strlit "op")op ->
YG ev ->Yik s ev rec ->
evaluate(dispatcher,s)=(r,z) ->Yaf r ->Yik z ev rec.
Proof.
intros D start At Check Arg Fr Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>Yik x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(YrU x y ev rec Eq)).
refine(Ybo4 dispatcher s P T YeaY _ Ms 5 op s z r Check Arg(reached_root _ _)Live Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- exact(Ycg6 dispatcher s ev rec Ms Fr site f args Eff Here).
- exact(Yfkd input ctxt s0 k dispatcher s P D At(fun x y G H=>Ye5k x y ev rec Fr G H)site f args Ws Here).
Qed.

 
Theorem Ydia input ctxt s0 k s t(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(w2w b)) ->
In(w2n b)YauJ ->mapped s ->
evaluate(Yz,s)=(None,t) ->YE4 s ->YE4 t.
Proof.
intros D start Root Fetch Member M Call(ev & rec & Fr & Gap & L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Member as[B|[B|Arith]].
- change(eval s Yan=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
destruct tload_nullary_route as(R & Fn).
exact(Ygs5 input ctxt s0 k s t ev rec _ _ _ D R Fn(YlyO input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- change(eval s Yan=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
destruct calldata_nullary_route as(R & Fn).
exact(Ygs5 input ctxt s0 k s t ev rec _ _ _ D R Fn(YhTX input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- assert(C:YYo(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Reach.
apply(YaiS s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Call].
intros z r Run Good;exact(YhDJ input ctxt s0 k _ z ev rec(w2w b)r D Reach C eq_refl Fr(YL1 s _ ev rec eq_refl L)Run Good).
Qed.
End Qaib.

Module Qu0.
Import QY.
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
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.


Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs Qsg.
Import BBJump QahY QBL.

Import BBSwap Qaib.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yfts {F}(start:state 64 F)lower:=
YacK start lower(fun s _=>YbiA s) /\
YacK start lower(fun s _=>Y6f true s) /\YacK start lower(fun s _=>Ybk3 s) /\
(forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
YqC(dec_clock x)y j ->YbL start y).

Theorem residuals7_of_8 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yfts start lower ->Yftr start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Ar as(pc' & b & Pc' & Fb & Member);rewrite Pc in Pc';injection Pc' as <-.
exact(Ydia input ctxt s0 k a u b D Site Fb Member(path_mapped _ _ _ _ M Site)Body La).
Qed.

 
End Qu0.

Module QaiI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qd1 Qbe Qar Qeg QV7.
Import Qm4 Qav5 QyH.
Import QQy Qrq Qbh Qvf QdX QbXv.
Import Qj6 Qpp QSV Ql3 Qh1 Qgf.
Import QBl QUY QLs Qni Qqr QjF.

Import Qeq QB3 QeN QiY.


Import QagO Qjf Qgw Qia QpG Qp2 Qb8 QUr Qpf QbA QuN Qa1 Qdi Qca QBw QCr QbE.


Import Q8x QbGk Qkf Qahs QoH Qet QBE QHo.

 
Lemma YjR4 {F}(s:state 64 F)ev rec site f args cost p ls rt r z:
Yrh f=Some cost ->mapped s ->YG ev ->YJ site f args ->Yik s ev rec ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
Yik z ev rec.
Proof.
intros Price M Fr Here L Entry Run Good;pose proof Entry as(vs & Args & Look & _).
unfold Yrh in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
exact(Ycg6 site s ev rec M Fr site(strlit "stack_pop")args ltac:(vm_compute;reflexivity)Here s p ls rt r z(reached_root _ _)L Entry Run Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
set(en:=set_locals ls(dec_clock s))in *.
pose proof L as((Ev & _) & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr en z ev v(proj1 M)Ev ltac:(lia)Run)as(G & Words).
assert(Keep:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Words;left;rewrite Yq by lia;lia).
destruct L as((V & Cur & Empty & St) & Buf);split.
+ unfold Ya0,YD,Ybd in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct St as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Keep by lia;now rewrite G.
+ apply(Yio s z ev);[rewrite G;reflexivity|intros i I;apply Keep;unfold Ymm in I;lia|exact Buf].
Qed.

 
Theorem Ye7Q {F}(s t:state 64 F)(b:word 8):
mapped s ->Ytl s b ->eval s Yan=Some(ValWord(w2w b)) ->
evaluate(Yz,s)=(None,t) ->YE4 s ->YE4 t.
Proof.
intros M(ev' & Act & Short)Fetch Run(ev & rec & Fr & Gap & L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
pose proof L as((V & _) & _);unfold YD in Act,V;rewrite V in Act;injection Act as <-.
apply(YaiS s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Run].
intros z r Step Flow.
assert(Calls:forall site(x:state 64 F)f args cost,Yrh f=Some cost ->mapped x ->YG ev ->YJ site f args ->
forall p ls rt r0 y,Yik x ev rec ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r0,y) ->Yaf r0 ->Yik y ev rec)
by(intros site x f args cost Price Mx Fx Here p ls rt r0 y Lx Entry Call Good;exact(YjR4 x ev rec site f args cost p ls rt r0 y Price Mx Fx Here Lx Entry Call Good)).
exact(Yby6 ev rec(fun x=>Yik x ev rec)(fun x H=>proj1 H)(fun x y E=>YrU x y ev rec E)Calls
(YaY s(w2w b))z(w2w b)r Short eq_refl M Fr(YL1 s _ ev rec eq_refl L)Step Flow).
Qed.
End QaiI.

Module Qu2.
Import QY.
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
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.


Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs Qsg.
Import BBJump QahY QBL.
Import BBSwap Qaib.

Import Qu0 QaiI Qy9 Qkf.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yftt {F}(start:state 64 F)lower:=
YacK start lower(fun s _=>YbiA s) /\YacK start lower(fun s _=>Y6f true s) /\
(forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
YqC(dec_clock x)y j ->YbL start y).

Theorem YgUo input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yftt start lower ->Yfts start lower.
Proof.
intros D start U P(Byt & Wid & Short);split;[exact Byt|split;[exact Wid|split;[|exact Short]]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Sf as(pc' & b & Pc' & Fb & (ev' & Act & Cell));rewrite Pc in Pc';injection Pc' as <-.
assert(Sa:Ytl a b)by(exists ev';exact(conj Act Cell)).
exact(Ye7Q a u b(path_mapped _ _ _ _ M Site)Sa Fb Body La).
Qed.

 
End Qu2.

Module Qajt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import Qku QRg Qsg Qjf.
Import QQQ QI4 Qyh QGu QuN Qor.

Import QK7 QSC QMz QbQ.
Import QBw QTM QmK QBq.
Import QOG Qga QbA QcK.

Import QCr QEB QHo QoH.

 
Theorem Ykfb {F} wide(s t:state 64 F)ev rec:
eval s Yan=Some(ValWord(n2w(Y3Q wide))) ->mapped s ->Y7 s ->
Yaw s ev rec ->Yab s ev /\YJA(memory s)ev=true ->
evaluate(Yz,s)=(None,t) ->YE4 s ->YE4 t.
Proof.
intros Fetch M Arena L(Buf & Check)Call(ev' & rec' & Fr & Gap & (St' & _)).
pose proof L as((V & Cur & _) & _);destruct St' as(V' & Cur' & _).
unfold YD in V,V';rewrite V in V';injection V' as <-;rewrite Cur in Cur';injection Cur' as <-.
apply andb_true_iff in Check as(Al & Low).
assert(Aligned:Ydp s ev)by(exists(Y8(memory s)ev 32);split;[apply Ybo|now apply N.eqb_eq]).
assert(Safe:YauD wide s(Y8(memory s)ev 32)(Y8(memory s)ev 64))by(left;now apply N.ltb_lt).
destruct(Yezv wide s ev rec Fr(proj1 L)Buf Aligned Safe)as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct(Ycb5 wide s t ev rec cur gas Fetch M Fr Gap L Buf Arena Len Gas Cap Align Roof Call)as((Lt & _) & Bt).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Lt)|exact Bt]]].
Qed.
End Qajt.

Module Qu3.
Import QY.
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
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.


Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs Qsg.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qy9 Qkf.

Import Qu2 Qajt QCr.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yftj {F}(start:state 64 F)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
YqC(dec_clock x)y j ->YbL start y.

Lemma YdZ6 input ctxt s0 k lower wide:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YacK start lower(fun s _=>Y6f wide s).
Proof.
intros D start U P head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Pw as((pc' & Pc' & Fs) & Fields);rewrite Pc in Pc';injection Pc' as <-.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct Bx as(ev & rec & tail & root & stack & L & _).
exact(Ykfb wide a u ev rec Fs(path_mapped _ _ _ _ M Site)Arena(Yei x a ev rec eq_refl L)(Fields ev(proj1(proj1 L)))Body La).
Qed.

Theorem YgUp input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yftj start lower ->Yftt start lower.
Proof.
intros D start U P Short;split;[exact(YdZ6 input ctxt s0 k lower false D U P)|split;[exact(YdZ6 input ctxt s0 k lower true D U P)|exact Short]].
Qed.

 
End Qu3.

Module Qt7.
Import QY.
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
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.


Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs Qsg.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qy9 Qkf.
Import Qu2 Qajt QCr.

Import Qu3 BBPc.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Ycgb {F}(start:state 64 F)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
YbM(dec_clock x)y j ->YbL start y.
Definition YhHj {F}(start:state 64 F)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y7(dec_clock x) ->YbL start y.
Definition Yftk {F}(start:state 64 F)lower:=Ycgb start lower /\YhHj start lower.

Theorem YgUj input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yftk start lower ->Yftj start lower.
Proof.
intros D start U P(Clean & Disp)head x y j At Past On Run Next Cut Bx W AS.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(Qaa.Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(YbM(dec_clock x)y j))as[Cln|NC];[exact(Clean head x y j At Past On Run Next Cut Bx W Cln)|].
destruct(YajZ _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc & u & Pc & Site & Body & Ey)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(YaQ YI Ybv mid)as(j' & J').
apply(YDe(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Y7L(w2n fp)(globals(Ybj(Ya2(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybj(Ya2(dec_clock x))pc)p s ->
YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Ya11 start s p lower M(Yad _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Ybd4 _ u(w2n fp)lower None(YN _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
destruct(YQv(Ybj(Ya2(dec_clock x))pc)u Body)as(op & Fetch).
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC Pc Site Body Ey Fetch P2 Arena).
Qed.

 
End Qt7.

Module Qajg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import SourceSemantics.
Import Qvn Q4t Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import Qer QeL QaiD.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK Qel Qce Qm3 QAB Qb1.
Import QFU Qdi.
Import QLO QAj.
Import Qkc QbS QhH QHv QJR.
Import Qk7 Qfq QcL Qai Qc6 QbE QG Qau Qa5 Qaj Qcy Qbj.
Import QFV QNL.
Import QMD QBL QyP Qpp QHr Qr9.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI Qaeg QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QT QN QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qer Qap QZ Qab Qox Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Qxl Q8K Qet Qakh.
Import Qab3 QBE QoH Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.
Import QoT Qaet QjI Q7I QafP QaRO QaOz QaNR QaQr Q35 QLI QaiU QhY Qkp.
Import Qxp QRW QBq.
Import QjM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YjXE {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall x z,Yx z=Yx x ->P x ->P z) ->
(forall site f args,YcE f=true ->YJ site f args ->YcC(output_body rev)e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaw u ev rec ->Yab u ev ->Y7 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,YaCH x z ev ->P x ->P z) ->
P e ->Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(output_body rev,e)=(o,y) ->YaU o ->P y /\Yi2 e y ev rec.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\Yi2 e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(YCq e x z ev rec D Bx))).
assert(ObsOut:forall a,YMr ev rec a ->forall i,List.In i YO9 ->Ylg(w2n ev+i)8 a).
{ intros a([(off & L & ->)|Hi] & _)i I;unfold Ylg;cbn in I.
- left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YaCH x z ev ->Q x ->Q z).
{ intros x z K(Px & (Bk & Bf & Ba)).
split;[exact(HK x z K Px)|split;[split;[exact(YbLd x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YeNI x z ev Fr K Bf)|exact(YeNH x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine((Yzp(output_body rev)e Q T _(Yoq _ _ Q T Y8m _ M 5)M Yb5j _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Y8m in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(YcvU x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(YcvU x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YLJ Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(YNE _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YjP _(Yju 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px & (Bk & Bf & Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YeNY _ Mark)as(i & Off & ->).
destruct(YeNZ e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G & W).
apply(KQ x z);[|exact(conj Px(conj Bk(conj Bf Ba)))].
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YO9)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.

Import QBE QoH Qet QBq.

 
Lemma YjYs {F}(start e y:state 64 F)(rev:bool)ev rec o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(output_body rev,e)=(o,y) ->YaU o ->Yi2 e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Be Ae Run Flow.
refine(proj2(YjXE start e y rev ev rec(fun _=>True)o Cs Root M Fr Gap _ _ _ _ Logic.I Se Be Ae Run Flow));repeat intro;exact Logic.I.
Qed.

 
Theorem YdJE input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w(YJ0 rev))) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->evaluate(Yz,s)=(None,t) ->
Ydo s t ev rec /\Yab t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Call;split;[exact(YaXB input ctxt s0 k s t rev ev rec D Root Fetch M Fr Gap Sx Buf Arena Call)|].
set(en:=YaY s(n2w(YJ0 rev))).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YaiS s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct(output_nullary rev)as(cost & R);pose proof(output_code rev)as Fn.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(Ybvs rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>Yik x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YrU x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaU o)by(destruct o;exact Flow ||contradiction).
destruct(YjYs start(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Sx Buf Arena Body Fo)as((Ly & _) & By & _).
exact(conj(proj1 Ly)By).
Qed.
End Qajg.

Module QsN.
Import QY.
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
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.


Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs Qsg.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qy9 Qkf.
Import Qu2 Qajt QCr.
Import Qu3 BBPc.

Import Qt7 Qajg QjI.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma YaNB {F}(start x y u:state 64 F)pc:
YbL start x ->evaluate(YU,dec_clock x)=(None,y) ->y=Yjq(dec_clock x)u pc ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
(forall ev rec,Yaw(Ybj(Ya2(dec_clock x))pc)ev rec ->
Yab(Ybj(Ya2(dec_clock x))pc)ev ->YG ev ->w2n rec+104<=w2n ev ->
Ydo(Ybj(Ya2(dec_clock x))pc)u ev rec /\Yab u ev) ->
YbL start y.
Proof.
intros Bx Run Ey P2 Loc.
pose proof Bx as(ev0 & rec0 & tail & root & stack & L0 & _ & _ & _ & _ & Buf0 & _).
pose proof L0 as((V0 & Cur0 & _) & _ & (e & c & E & C & Fe & Low & G & _)).
pose proof(eq_trans(eq_sym E)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cur0)as Q;injection Q as ->.
destruct(Loc ev0 rec0 L0 Buf0 Fe G)as(Bk & Bu).
apply(Yfti start(dec_clock x)y(Ycgd start x Bx)Run).
- intros ev rec L Fr Gap;pose proof L as((V & Cu & _) & _).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym Cu)Cur0)as Q;injection Q as ->.
subst y;exact Bk.
- intros ev Act;subst y;pose proof Bk as(((Vu & _) & _) & _).
pose proof(eq_trans(eq_sym Act)Vu)as Q;injection Q as ->;exact Bu.
- exact P2.
Qed.

 
Definition YhHk {F}(start:state 64 F)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y7(dec_clock x) ->YbL start y.
Definition Yftl {F}(start:state 64 F)lower:=Ycgb start lower /\YhHk start lower.

Theorem YgUk input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yftl start lower ->Yftk start lower.
Proof.
intros D start U P(Clean & Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
assert(Out:forall rev,w2n op=YJ0 rev ->YbL start y).
{ intros rev E;unfold w2w in Fetch;rewrite E in Fetch.
apply(YaNB start x y u pc Bx Run Ey P2).
intros ev rec L Buf Fr Gap.
exact(YdJE input ctxt s0 k a u rev ev rec D Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap L Buf Arena Body). }
destruct(N.eq_dec(w2n op)243)as[E|N1];[exact(Out false E)|].
destruct(N.eq_dec(w2n op)253)as[E|N2];[exact(Out true E)|].
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena).
Qed.

 
End QsN.

Module Qaju.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import SourceSemantics.
Import Qvn Q4t Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import Qer QeL QaiD.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK Qel Qce Qm3 QAB Qb1.
Import QFU Qdi.
Import QLO QAj.
Import Qkc QbS QhH QHv QJR.
Import Qk7 Qfq QcL Qai Qc6 QbE QG Qau Qa5 Qaj Qcy Qbj.
Import QFV QNL.
Import QMD QBL QyP Qpp QHr Qr9.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI Qaeg QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP.
Import Qab1.

Import Q6W.
Import Qfc QdE Qre Qcl QaQ QiH Qbj Qcy Qay QaH Qa5 Qb1 Qm3 QEw.

Import QmC QaK Qer Qox Qa1 QiT QaC QGF Qbp Qd6.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QcR QbE.
Import QsD.
Import Qdy QOI Qcz Qeh QrO.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj.


Import Qaam.
Import QQB Qab2.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn Qkw.
Import Qaee QjI.
Import Qaes Qaef Qom QaV Qbv.
Import QZS Q8K Qakh.
Import Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 QbF.
Import Qap Qeg QhF Qpl QbQ QdN QaE.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import Qd9 Qa3 Qjb.
Import QoT QnG Qdl Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QhY QaiU.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.

Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import QjM.
Import list.
Import alist.
Import Qasy Qpl QauY QauZ Qau0 QR0.
Import Qon.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Yh9l {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:
Yj7 mark(effect_function YUl 5)body=true ->
panSem.code start=Yi ->reached QG.entry_call start body e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall x z,Yx z=Yx x ->P x ->P z) ->
(forall site f args,YcE f=true ->YJ site f args ->YcC body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaw u ev rec ->Yab u ev ->Y7 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->Yi2 e x ev rec ->evaluate(q,x)=(r,z) ->YaU r ->
globals z=globals x /\YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) ->
(forall x z,globals z=globals x ->YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->
Yab x ev ->Yaw x ev rec ->Yaw z ev rec ->P x ->P z) ->
P e ->Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(body,e)=(o,y) ->YaU o ->P y /\Yi2 e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\Yi2 e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(YCq e x z ev rec D Bx))).
refine((Yzp body e Q T _(Yoq _ _ Q T YUl _ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YUl in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YLJ Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(YNE _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YjP _(Yju 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px & Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G & W).
pose proof Bx as(Bk & Bf & Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:Yi2 e z ev rec)by(apply(Y3v e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.

Import QBE QoH Qet QBq.

Lemma YkqY {F}(start e y:state 64 F)ev rec cur gas o:
panSem.code start=Yi ->reached QG.entry_call start YLB e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yaw e ev rec ->Yab e ev ->Y7 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YLB,e)=(o,y) ->YaU o ->Yi2 e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
refine(proj2(Yh9l start e y YLB YaJF ev rec(fun _=>True)o rdc_copy_checked Cs Root M Fr Gap _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
intros q Mark x r z At Bx Body Fl;exact(YbwT e ev cur gas M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
Qed.

 
Theorem Yc3G input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 62)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec /\Yab t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(Yc3F input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=YaY s(n2w 62)).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YaiS s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct rdc_nullary as(cost & R);pose proof rdc_lookup as Fn.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YLB FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YLB(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>Yik x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YrU x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaU o)by(destruct o;exact Flow ||contradiction).
destruct(YkqY start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly & _) & By & _).
exact(conj(proj1 Ly)By).
Qed.

 
Lemma Yh9u {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop)o:
Yj7 mark(effect_function(Yamu w)5)body=true ->
panSem.code start=Yi ->reached QG.entry_call start body e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall x z,Yx z=Yx x ->P x ->P z) ->
(forall site f args,YcE f=true ->YJ site f args ->YcC body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaw u ev rec ->Yab u ev ->Y7 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->Yi2 e x ev rec ->evaluate(q,x)=(r,z) ->YaU r ->
globals z=globals x /\YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) ->
(forall site args x p ls rt r z,reached body e site x ->YJ site w args ->Yi2 e x ev rec ->
QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
globals z=globals x /\YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) ->
(forall x z,globals z=globals x ->YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->
Yab x ev ->Yaw x ev rec ->Yaw z ev rec ->P x ->P z) ->
P e ->Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(body,e)=(o,y) ->YaU o ->P y /\Yi2 e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\Yi2 e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(YCq e x z ev rec D Bx))).
refine((Yzp body e Q T _(Yoq _ _ Q T(Yamu w)_ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Yamu,YUl in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YLJ Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(YNE _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YjP _(Yju 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+ apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G & W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:Yi2 e z ev rec)by(apply(Y3v e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px & Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G & W).
pose proof Bx as(Bk & Bf & Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:Yi2 e z ev rec)by(apply(Y3v e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.

Lemma YkwY {F}(start e y:state 64 F)ev rec cur gas bs o:
panSem.code start=Yi ->reached QG.entry_call start YFW e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
Yaw e ev rec ->evaluate(YFW,e)=(o,y) ->YaU o ->Yi2 e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Se Run Flow.
refine(proj2(Yh9u start e y YFW(fun _=>false)(strlit "buffer_read")ev rec(fun _=>True)o reader_checked Cs Root M Fr Gap _ _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(Ybw6 e ev cur gas bs M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
Qed.

 
Theorem Ybc0 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(Y0T data)) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec /\Yab t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(Ycjl input ctxt s0 k s t data ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YaiS s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Step Flow.
apply(YbWB s t data _ z r M Fetch Call(fun x y E=>YrU x y ev rec(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaU o)by(destruct o;exact Good ||contradiction).
destruct(YkwY start e y ev rec cur gas(n2w 3)o Cs(Yn _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(Yei s e ev rec MG Sx)Body Fl)as((Ly & _) & By & _).
exact(conj(proj1 Ly)By).
Qed.
End Qaju.

Module Qajv.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import HostMemory.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import lemmas.
Import Qla QaoY QapG QgM QTS QLI Qga.
Import Qd9 Qa3 Qjb.
Import QaDO QaPX QaPW QsD QeV QpD.
Import Qfo QOM.
Import Qb9M QaNo.
Import QbJM.
Import Qon Qbdm QaGW Qb9N Qb9O Qnv.
Import QbV Qbp QdE Qit QaL Qiy QaQ.
Import QjF QcP Qbo QbU.
Import QdO QfF.
Import Qjt QjE QdS.
Import QgR Qbg Qa6 QaV Qhw QeT.
Import Qd6 QeO QaK Qkt QaH Qay Qbr.


Import QHg QHm QGN QJx Qdw QIS.

Import QuB QahS.
Import Qvn Q4t QiM QpA.
Import QaiV QOh QaY Ql4 Qrq Qail QahU.
Import Qer QeL QaiD.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK Qel Qce Qm3 QAB Qb1.
Import QFU Qdi.
Import QLO QAj.
Import Qkc QhH QHv QJR.
Import Qk7 QcL Qc6 QbE Qa5 Qcy Qbj.
Import QFV QNL.
Import QMD QBL QyP Qpp QHr Qr9.
Import Q2A.
Import QiU.
Import QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw.
Import QahI QUt QiY Qj6.
Import QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QajI QEB.
Import Qdt Q35 QJw QmJ QgS Qcf QaX Qa7 QaF.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qbh.
Import QaiN QZ1 Q2B Q3q QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import QZS Qxl Q8K Qet Qakh Q7I.
Import Qab3 QBE QoH Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 QbF.
Import Qap QamZ Qeg QhF QbQ QdN QaE QbA QcK.
Import QoT QnG Qdl Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QhY QaiU.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.

Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import QjM.
Import Qasy Qpl QauY QauZ Qau0 QR0.
Import list.
Import alist.
Import extra.
Import Qru.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YjDV {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start Yu3 e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,Yx z=Yx x ->P x ->P z) ->
(forall site f args,YcE f=true ->YJ site f args ->YcC Yu3 e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaw u ev rec ->Yab u ev ->Y7 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->
Yaw x ev rec ->Yaw z ev rec ->P x ->P z) ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
Yo e hp0 ->w2n hp0<=scratchStart ->
P e ->Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yu3,e)=(o,y) ->YaU o ->P y /\Yi2 e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\Yi2 e x ev rec /\Yo x hp0).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px & Bx & Hx);split;[exact(Same x z D Px)|split;[exact(YCq e x z ev rec D Bx)|unfold Yo in *;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(Yzp Yu3 e Q T _(Yoq _ _ Q T YaPo _ M 5)M YaW2 _ Yu3 mcopy_rule_checked e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba) & Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YaPo,YUl in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(YjI Yu3 e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
* unfold Yo in *;rewrite K by(cbn;tauto);exact Hx.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(YjI Yu3 e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
* unfold Yo in *;rewrite K by(cbn;tauto);exact Hx.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(YjI Yu3 e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
* unfold Yo in *;rewrite K by(cbn;tauto);exact Hx.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YLJ Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(YNE _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YjP _(Yju 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++ destruct A as([(off & L0 & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yo in *;rewrite Kz by(vm_compute;tauto);exact Hx.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Vx(Ybo _ _ _)Body)as(Mf & Gf).
apply(T2 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px & Bx & Hx)Body Fl;apply YcXJ in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(Ydcz x z r Cx Body Fl)as ->.
destruct(YdcA x z hp0 Cx Hx Body)as(Hz & Ko).
assert(Gz:globals z=globals x).
{ apply fmap_eq_flookup;intro key;destruct(decide(key=strlit "heap_ptr"))as[->|Nk];[|exact(Ko key Nk)].
unfold Yo in Hz,Hx;rewrite Hz,Hx;reflexivity. }
pose proof Bx as(Bk & Bf & Ba).
pose proof(proj1(proj2(proj1 Bk)))as(bb & cc & tp & _ & _ & Tp & Tr & _).
assert(Keep:forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a).
{ intros a Prot.
refine(temporary_record_cell x ev rec hp0 tp Mx Fr Gap Tp _ z None a Body Fl(conj(proj1(proj1 Bk))Bf)Prot).
intros q args x' AtQ Mark Here' Stack Spx a' Prot'.
destruct mcopy_scope as(Outside & Closed & RootS).
pose proof(YOv _ _ _ _ _ _ Outside Closed RootS(proj1 M)(Yn _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(Ybo _ _ _)(Ybo _ _ _)L(Ybo _ _ _)
G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:Yi2 e z ev rec)by(apply(Y3v e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.

Import QBE QoH Qet QBq.

Lemma YjD4 {F}(start e y:state 64 F)ev rec cur gas o:
panSem.code start=Yi ->reached QG.entry_call start Yu3 e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yaw e ev rec ->Yab e ev ->Y7 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yu3,e)=(o,y) ->YaU o ->Yi2 e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
pose proof Arena as(hp0 & fp0 & sp0 & (Ptr & _ & _) & (_ & High & _)).
refine(proj2(YjDV start e y ev rec hp0 cur gas(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Lc Gc Gc2 Alc Rfc Ptr High Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.

 
Theorem YcXI input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 94)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yaw s ev rec ->Yab s ev ->Y7 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec /\Yab t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(Ycsp input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=YaY s(n2w 94)).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YaiS s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct mcopy_nullary as(cost & R);pose proof mcopy_lookup as Fn.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_mcopy")[]Yu3 FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Yu3(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>Yik x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YrU x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaU o)by(destruct o;exact Flow ||contradiction).
destruct(YjD4 start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly & _) & By & _).
exact(conj(proj1 Ly)By).
Qed.
End Qajv.

Module Qajw.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import HostMemory.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import lemmas.
Import QamZ Qla Qhw QeT QaoY QapG QgM Que Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import QPx Qd9 Qa3 Qjb QaoZ.
Import QaDO QaNo QaPX QaPW QcL Qbj Qcy QsD Qad Qnv QeV QpD Qaf.
Import QaGW Qbr QdX Qbw Qfo QOM.
Import QqR QT QU.
Import QG0 QaY Qa0 QaP QaF Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU QnG Qbc QnH QcJ.
Import Qee QO4 QaDg QaES ProtectedGlobal Qa2 QA2 Qak QaJ QZ.
Import Qff Qat.
Import QaWA QN.
Import Qrn QAm QDR Qdw Qfk Qam QtR QMr QaL Qae QhD Qdl.
Import Qw3.
Import alignment.
Import Q3z QbY Qw3 Qff.
Import Qfk QbL QqO QEg Qd9.


Import QgM.


Import QbP Qm1.
Import QhS.
Import Qb9M QaNo.
Import QbJM.
Import Qon Qbdm QaGW Qb9N Qb9O Qnv.
Import QbV Qbp QdE Qit QaL Qiy QaQ.
Import QjF QcP Qbo QbU.
Import QdO QfF.
Import Qjt QjE QdS.
Import QgR Qbg Qa6 QaV Qhw QeT.
Import Qd6 QeO QaK Qkt QaH Qay Qbr.


Import QHg QHm QGN QJx Qdw QIS.

Import QuB QahS.
Import Qvn Q4t QiM QpA.
Import QaiV QOh QaY Ql4 Qrq Qail QahU.
Import Qer QeL QaiD.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK Qel Qce Qm3 QAB Qb1.
Import QFU Qdi.
Import QLO QAj.
Import Qkc QhH QHv QJR.
Import Qk7 QcL Qc6 QbE Qa5 Qcy Qbj.
Import QFV QNL.
Import QMD QBL QyP Qpp QHr Qr9.
Import Q2A.
Import QiU.
Import QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw.
Import QahI QUt QiY Qj6.
Import QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QajI QEB.
Import Qdt Q35 QJw QmJ QgS Qcf QaX Qa7 QaF.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qbh.
Import QaiN QZ1 Q2B Q3q QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import QZS Qxl Q8K Qet Qakh Q7I.
Import Qab3 QBE QoH Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 QbF.
Import Qap QamZ Qeg QhF QbQ QdN QaE QbA QcK.
Import QjM QoT QnG Qdl Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QhY QaiU.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.

Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import Qasy Qpl QauY QauZ Qau0 QR0.
Import list.
Import alist.
Import extra.

Import Qru QawO Qaup QbY Qan.
Import QBF QTW Qrs.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Yjl7 {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start YqR e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,Yx z=Yx x ->P x ->P z) ->
(forall site f args,YcE f=true ->YJ site f args ->YcC YqR e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaw u ev rec ->Yab u ev ->Y7 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->
Yaw x ev rec ->Yaw z ev rec ->P x ->P z) ->
Yo e hp0 ->w2n YF<=w2n hp0 ->w2n hp0<=w2n Yy ->
FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YF ->
P e ->Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(YqR,e)=(o,y) ->YaU o ->P y /\Yi2 e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0 & Roof & _);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\Yi2 e x ev rec /\Yo x hp0 /\
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px & Bx & Hx & Sx & Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YCq e x z ev rec D Bx)|]].
unfold Yo in *;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(Yzp YqR e Q T _(Yoq _ _ Q T Y8m _ M 5)M YaB1 _ YqR YdCj e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba) & Hx & Sx & Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Y8m in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(YaB6 x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(YjI YqR e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
* unfold Yo in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YaB6 x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(YjI YqR e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
* unfold Yo in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YLJ Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(YNE _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YjP _(Yju 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YcPS x z args YcX ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++ destruct A as([(off & L0 & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yo in *;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px & Bx & Hx & Sx & Dx)Body Fl;apply YcVl in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Yi2 e y' ev rec)by(apply(Y3v e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yo in *;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YPo YqR e Q(strlit "stack_push")).
{ unfold YPo;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py & (Bk & Bf & Ba) & Hy & Sy & Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YJ(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(YjI YqR e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(Yc25 y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs & _ & L & _);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(Ybw(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YB4 y0 args b ls sh(proj1 My)Enter)as(-> & Width).
pose proof(proj1(proj1 Bk))as(Vy & _ & _ & Sty).
pose proof(Ya7y(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(Yc22(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yo in *;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base & sp & cap & fp & top & B8 & S16 & C232 & Le & (Pos & Le1024) & _).
destruct(YNP(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_ & _ & Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YPo YqR e Q(strlit "pc_add")).
{ unfold YPo;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py & (Bk & Bf & Ba) & Hy & Sy & Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YJ(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YaB6 y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(YjI YqR e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(Yio y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YFB y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yo in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YcVk x z r Q YqR e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.

Import QBE QoH Qet QBq.

Lemma Yjml {F}(start e y:state 64 F)ev rec o:
panSem.code start=Yi ->reached QG.entry_call start YqR e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yaw e ev rec ->Yab e ev ->Y7 e ->Y1h e ->
evaluate(YqR,e)=(o,y) ->YaU o ->Yi2 e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena((Ste & Pde & As & Ap & Sp & Pf) & Fl)Run Flow.
pose proof Arena as(hp0 & fp0 & sp0 & (Ptr & _ & _) & (_ & High & _)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
refine(proj2(Yjl7 start e y ev rec hp0 Yc3 Yc2(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.

 
Theorem YdCe input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 32)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yaw s ev rec ->Yab s ev ->Y7 s ->Y1h s ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec /\Yab t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call.
split;[exact(YbIT input ctxt s0 k s t ev rec D Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call)|].
set(en:=YaY s(n2w 32)).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YaiS s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct Yadk as(cost & R);pose proof Yadj as Fn.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_keccak")[]YqR FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YqR(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>Yik x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YrU x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaU o)by(destruct o;exact Flow ||contradiction).
destruct(Yjml start(set_locals FEMPTY(dec_clock en))y ev rec o Cs Inside M Fr Gap Rlo Sx Buf Arena Rdy Body Fo)as((Ly & _) & By & _).
exact(conj(proj1 Ly)By).
Qed.
End Qajw.

Module BBCopy.
Import QY.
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
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.


Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs Qsg.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qy9 Qkf.
Import Qu2 Qajt.
Import Qu3 BBPc.
Import Qt7 Qajg QjI.

Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QcK QR0.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition YxD(mem:YCi)(ev:word 64):bool:=
(w2n(Y8 mem ev 32)mod 32=?0) && (w2n(Y8 mem ev 64)<=?200000000).
Definition YdU {F}(s:state 64 F):=forall ev,YD s ev ->YxD(memory s)ev=true.

Lemma Yub {F}(s:state 64 F)ev:Yab s ev ->Y7 s ->YxD(memory s)ev=true ->
Yj s ev 32=Word(Y8(memory s)ev 32) /\Yj s ev 64=Word(Y8(memory s)ev 64) /\
w2n(Y8(memory s)ev 64)<=200000000 /\w2n(Y8(memory s)ev 32)mod 32=0 /\w2n(Y8(memory s)ev 32)<=scratchEnd.
Proof.
intros Buf(hp & fp' & sp & (Hp & Fp' & Sp) & (_ & _ & _ & FS & SE & _))C.
unfold Yab in Buf;cbv zeta in Buf;destruct Buf as(fp & Fp & Lo & Len & Fit).
unfold YxD in C;apply andb_true_iff in C as(A & G);apply N.eqb_eq in A;apply N.leb_le in G.
rewrite Fp in Fp';injection Fp' as <-.
split;[apply Ybo|split;[apply Ybo|split;[exact G|split;[exact A|lia]]]].
Qed.

 
Definition YhHl {F}(start:state 64 F)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->~(w2n op=32 /\Y1h(dec_clock x)) ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y7(dec_clock x) ->YbL start y.
Definition Yftm {F}(start:state 64 F)lower:=Ycgb start lower /\YhHl start lower.

Theorem YgUl input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yftm start lower ->Yftl start lower.
Proof.
intros D start U P(Clean & Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Rlo:forall ev rec,Yaw a ev rec ->scratchStart<=w2n rec).
{ intros ev rec L;pose proof L as((V & Cu & _) & _ & (e & c & E & C & _ & Low & _)).
pose proof(eq_trans(eq_sym E)V)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cu)as Q;injection Q as ->;exact Low. }
assert(Lift:(forall ev rec,Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
Ydo a u ev rec /\Yab u ev) ->YbL start y)by exact(YaNB start x y u pc Bx Run Ey P2).
assert(Prep:forall wide,(YdU(dec_clock x)) ->eval a Yan=Some(ValWord(n2w(Y3Q wide)))->Y6f wide(dec_clock x)).
{ intros wide Ready Fs;split;[exists pc;split;[exact Pc|exact Fs]|].
intros ev Act;pose proof Bx as(ev0 & rec0 & _ & _ & _ & L0 & _ & _ & _ & _ & Buf0 & _).
pose proof(eq_trans(eq_sym Act)(proj1(proj1 L0)))as Q;injection Q as ->.
pose proof(Ready ev0 Act)as C;unfold YxD in C;apply andb_true_iff in C as(A & G);apply N.eqb_eq in A;apply N.leb_le in G.
split;[exact Buf0|apply Ydxi;[exists(Y8(memory(dec_clock x))ev0 32);split;[apply Ybo|exact A]|exact G]]. }
destruct AS as(((AML & Pb) & Pw) & Sh).
destruct(classic(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)))as[(Mem & Ready)|NCp].
- unfold w2w in Fetch.
destruct Mem as[E|[E|[E|[E|[E|[E|[]]]]]]];rewrite <-E in Fetch.
+ apply Lift;intros ev rec L Buf Fr Gap;destruct(Yub a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc & Gc & Gc2 & Alc & Rfc).
exact(Ybc0 input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ apply Lift;intros ev rec L Buf Fr Gap;destruct(Yub a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc & Gc & Gc2 & Alc & Rfc).
exact(Ybc0 input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ apply Lift;intros ev rec L Buf Fr Gap;destruct(Yub a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc & Gc & Gc2 & Alc & Rfc).
exact(Yc3G input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ apply Lift;intros ev rec L Buf Fr Gap;destruct(Yub a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc & Gc & Gc2 & Alc & Rfc).
exact(YcXI input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exfalso;destruct Pw as[Cl|NPw];[exact(NC Cl)|exact(NPw(Prep true Ready Fetch))].
+ exfalso;destruct Pb as[Cl|NPb];[exact(NC Cl)|exact(NPb(Prep false Ready Fetch))].
- destruct(classic(w2n op=32 /\Y1h(dec_clock x)))as[(E & Rd)|NK].
+ unfold w2w in Fetch;rewrite E in Fetch.
apply Lift;intros ev rec L Buf Fr Gap.
exact(YdCe input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Rd Body).
+ exact(Disp head x y j At Past On Run Next Cut Bx W pc u op(conj(conj(conj AML Pb)Pw)Sh)NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena).
Qed.

 
End BBCopy.

Module Qafz.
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
Import QN Qap Qcj Qpb QbQ Qcf.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaG Qazm QgW QY QA6 QlT QbA QbW Qad QaA Qar Qaaf.
Lemma YPm {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yez bs pl rows n bo arr tx log builder msg fence first s ->YI3 s bs tx msg.
Proof.
intros(((_ & Cache & Idx) & _) & (child & rec & a & b & _ & _ & _ & _ & (hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _) & (bound & R) & L) & _).
destruct(YSu s hp bound child msg old fresh warm a b _ W Group R L)as(-> & Ta & Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold Yo in H,P;rewrite H in P;injection P as <-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.

Lemma Y8L {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Ybx s msg ->YI3 s bs tx msg ->
YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya0 s child rec ->Yab s child ->Ybf s child msg ->
Yez bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order(Cache & Idx & Aa & Ak)Fr Low Gap St Buf Links.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & Bt & Tf & Fm & _ & _ & _ & _ & _ & _ & W & Group & _).
pose proof Order as(OL & OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].
split;[|exists child,rec;exact(conj Fr(conj Gap(conj St Buf)))].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_ & WordA) & Wa & _);change(Yj s msg 152=Word(Yv a))in WordA.
destruct BindB as((_ & WordB) & Wb & _);change(Yj s msg 160=Word(Yv b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' & Sa & Ta);destruct(Ak hp H)as(b' & Sb & Tb).
assert(a'=a)by(apply(Ya6 s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Ya6 s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:Y8(memory s)msg 152=Yv a)by(change(theWord(Yj s msg 152)=Yv a);now rewrite WordA).
assert(B:Y8(memory s)msg 160=Yv b)by(change(theWord(Yj s msg 160)=Yv b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L & _);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia))
(conj(Y55 s hp a child RA Floor)(Y55 s hp b child RB Floor))))))).
Qed.
End Qafz.

Module QbXQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qaa Qbj Qa1 Qay QaH Qa5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qab Qa1.
Import Parameters.
Import SourceSemantics.
Import QTj Qaj Qc6 QbE.
Import Qbp.
Import QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbj.
Import QdA BBPc QuP Qu3 Qkf Qy9 QahY Qahs Qaib QVa QaiI QK7 Qau Qai QcL.
 
Theorem Yjwh input ctxt s0 k lower head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
(YqC(dec_clock x)y j ->YbL start y) ->
YbL start y.
Proof.
intros D start U P At Past On Run Next Cut Bx W Short.
apply(Yeca input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W);[|exact Short].
intros pc u op a Pc Site Body Ey Fetch NAS NB La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(Ygwo(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- unfold w2w in Fetch;destruct E as[Eq|Eq];rewrite Eq in Fetch.
+ exact(YcmD false a u Ma Fetch Body La).
+ exact(YcmD true a u Ma Fetch Body La).
- unfold w2w in Fetch;destruct Jm as[Eq|Eq];rewrite Eq in Fetch.
+ exact(Ycqq false a u Ma Fetch Body La).
+ exact(Ycqq true a u Ma Fetch Body La).
- destruct Ar as(pc' & b & Pc' & Fb & Member);rewrite Pc in Pc';injection Pc' as <-.
exact(Ydia input ctxt s0 k a u b D Site Fb Member Ma Body La).
- destruct Mf as(pc' & Pc' & F81);rewrite Pc in Pc';injection Pc' as <-.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(YlZ start x Ycc lower M(Yad guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YdGZ a u Ma Arena F81 Body La).
- exact(YdZ6 input ctxt s0 k lower false D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(YdZ6 input ctxt s0 k lower true D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- destruct Sf as(pc' & b & Pc' & Fb & (ev' & Act & Cell));rewrite Pc in Pc';injection Pc' as <-.
assert(Sa:Ytl a b)by(exists ev';exact(conj Act Cell)).
exact(Ye7Q a u b Ma Sa Fb Body La).
Qed.

Lemma Yg6S {F}(s t:state 64 F)j:
YqC s t j ->Yd9I s t j.
Proof.
intros(((([Clean|([Clean|(pc & b & Pc & Fetch & Bad & N86 & N87)] & No)] & _) & _) & _) & _);
try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
assert(Nin:~List.In(w2n b)YauJ).
{ intro I;apply No;exists pc,b;auto. }
unfold YauJ,YbCi in *;cbn[List.In]in Nin|-*;intuition congruence.
Qed.
End QbXQ.

Module QatP.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qp7 Qar Qad.
Import QoU QuV Qaoq Qr3 QJB QaG.
 
Lemma YgRw(prior all:list table_instance):
exists selected,forall r,List.In r selected <->List.In r all /\YfM prior(Yv r).
Proof.
induction all as[|a rest(xs & Spec)].
- exists[];cbn;tauto.
- destruct(classic(YfM prior(Yv a)))as[A|A].
+ exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+ exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] & J);tauto].
Qed.

Definition packet_live {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=
exists prior,YqY s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior /\
YPF lo prior /\
forall hp r,Yo s hp ->Ybb s hp r ->YfM prior(Yv r) ->
Yat(YcJ x parent)r.

Lemma YJ1 {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
exists L,Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L /\
forall r,List.In r L ->Yat(YcJ x parent)r.
Proof.
intros(prior & (rn & all & N & Cap & Dir & T & Rt & O & Ext & Cv) & Floor & Apart).
destruct(YgRw prior all)as(L & Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+ intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
split.
* refine(Ywe s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
* intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+ intros p R;destruct(Cv p R)as(q & J & Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;apply Spec in J as(J & Reg).
destruct Rt as(hp & old & fresh & warm & Lay).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
exact(Apart hp r(proj1 Lay)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Reg).
Qed.
End QatP.

Module Qb95.
Import QcGg.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qp7 Qar Qad.
Import QoU QuV Qaoq Qr3 QJB QaG.
Import QatP Qaq.
Definition Yc0N {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=
exists prior hp r b len c k,
YqY s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior /\
YPF lo prior /\Yo s hp /\Ybb s hp r /\
YfM prior(Yv r) /\YdZS s log address(Yv r) /\
YcJ s parent b len /\
YV r c k /\w2n b<w2n c+k /\w2n c<w2n b+len.

Lemma YeOT {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
YjE s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo \/
Yc0N s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & Live & Floor).
destruct(classic(Yc0N s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo))as[Bad|Safe];[now right|left].
destruct(Ykjw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Live)as(xs & Trim & Spec).
exists xs;split;[exact Trim|split].
{ intros p Hp;exact(Floor p(proj1(proj1(Spec p)Hp))). }
intros hp r Hp Ready Reg b len c k Packet Row.
unfold YS;destruct(N.lt_ge_cases(w2n b)(w2n c+k));[|right;lia].
destruct(N.lt_ge_cases(w2n c)(w2n b+len));[|left;lia].
apply Spec in Reg as(Reg0 & Ref).
exfalso;apply Safe;exists prior,hp,r,b,len,c,k.
refine(conj Live(conj Floor(conj Hp(conj Ready(conj Reg0(conj Ref(conj Packet(conj Row _))))))));split;lia.
Qed.
End Qb95.

Module Qbro.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qaq Qad QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QaG QbW.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qj8 QaD QrK.
Import QalQ QuV QaR Qbm QaNl.
Import QasL Qr3 QatP QoU QaKA QQO Qep QQ QaA Qaoq.
Import QN Qac.
Local Opaque evaluate Yi.
Lemma packet_journal {F}(x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:
packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
YcJ x parent b len ->YEC x tx log b len.
Proof.
intros(prior & Rm & Fl & Clear)Old.
intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & SlotO) & _) & _) & Hist & _).
rewrite Name in N;injection N as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite Slot in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ b len d m Old S).
Qed.

Lemma Yc0X {F}(x ep en:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
evaluate(epilogue_call,x)=(None,ep) ->Yl en=Yl ep ->YHF x en log ->
(forall b len,YcJ en parent b len ->YcJ x parent b len /\
exists owns,YZ x bs tx msg fence first owns /\owns b len) ->
packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros M Tx Ord Low Regs Before After Run Frame Pass Back(prior & Rm & Fl & Clear).
exists prior;split.
- apply(YHZ ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame).
destruct(Y7I x ep(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
+ exact(YHZ x ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+ apply(YHZ w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YHZ x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(Yak2 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
- split;[exact Fl|].
intros hp r Hp Ready Reg b len c k Alloc Seg.
destruct(Back b len Alloc)as(Old & owns & Rt & O).
pose proof Rt as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Lo & Size & Fit).
assert(Sep:YEC x tx log b len).
{ apply(packet_journal x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(YaSg x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(YfM prior)Rm Rt O Sep(fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,Yo x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yo in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit. }
exact(YfeI en log b len _ hp r(proj1(Pass b len _ Lo Size FitAll G))Hp Ready Reg c k Seg).
Qed.
End Qbro.

Module QadS.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdP QT QU QY QOn Qow QcsN QsM Qdd QQ Qbq Qaa Qao Qa3 Q6X Qap QN Qak QcZ Qd9 QcJ QgM QuS Qab Qnf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation body_finish:=(Yh guestFn_finish_child).

Lemma YdO6 {F}(en caller:state 64 F)popped off size:
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->
Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size ->
lreach body_finish en YrJ caller ->
Ya caller(strlit "out_start")off /\Ya caller(strlit "out_size")size.
Proof.
intros Current Off Size At;cbn[Yh guestFn_finish_child body]in At.
Ltac next_output_binding At v Read :=
let Path:=fresh "Path" in destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Path & _)|(v & Read & Path)];
[discriminate Path|clear At;rename Path into At].
next_output_binding At rec ReadRec.
change(FLOOKUP(globals en)(strlit "cur_cont")=Some rec)in ReadRec;rewrite Current in ReadRec;injection ReadRec as <-.
do 7(let v:=fresh "field" in let H:=fresh "read" in next_output_binding At v H;clear H).
next_output_binding At offset ReadOffset.
lazymatch type of ReadOffset with eval ?st _=Some _=>
assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st popped 72 off offset R Off ReadOffset)as ->;clear R end.
next_output_binding At count ReadSize.
lazymatch type of ReadSize with eval ?st _=Some _=>
assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st popped 80 size count R Size ReadSize)as ->;clear R end.
lazymatch type of At with lreach ?tail ?st _ _=>
split;unfold Ya;
[rewrite(YiQ(strlit "out_start")tail st _ _ eq_refl At)
|rewrite(YiQ(strlit "out_size")tail st _ _ eq_refl At)];
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end.
Qed.

Theorem Ykte {F}(en caller:state 64 F)popped off size parent rec:
mapped caller ->YG parent ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->
Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size ->
lreach body_finish en YrJ caller ->
(size=n2w 0 \/(YYD parent rec caller /\YdS(w2n rec)(globals caller) /\
forall len,Yj caller parent 32=panSem.Word len ->w2n off+w2n size<=w2n len)) ->
output_window caller rec.
Proof.
intros M Parent Current Off Size At Fit.
destruct(YdO6 en caller popped off size Current Off Size At)as(O & Z).
exists size;split;[exact Z|];destruct Fit as[Zero|(Comp & Order & Req)];[now left|right].
destruct Comp as((mem & len & cap & fp & Mem & Len & Cap & Fp & Upper & Used & _) & _ & Ev & _).
destruct Order as(fp' & sp & Fp' & _ & Ceiling & Floor);rewrite Fp in Fp';injection Fp' as <-.
specialize(Req len Len);exists mem,off;split;[|split;[exact O|]].
- exact(YeC caller parent 24 mem Ev(Yca caller parent 24 M Parent ltac:(lia)eq_refl)Mem).
- pose proof(w2n_lt fp)as Word;rewrite wadd by lia;lia.
Qed.

Theorem YlU1 {F}(en caller:state 64 F)q f args popped off size rec:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->
Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size ->
(forall s,lreach body_finish en YrJ s ->
size=n2w 0 \/exists parent,YG parent /\YYD parent rec s /\YdS(w2n rec)(globals s) /\
forall len,Yj s parent 32=panSem.Word len ->w2n off+w2n size<=w2n len) ->
lreach body_finish en q caller ->YJ q f args ->bulk_f f=true ->Yfx9 caller f args rec.
Proof.
intros M Current Off Size Windows At Here Bulk;destruct(YeeV f Bulk)as[->| ->].
{ exfalso;pose proof(Yfo _ _ _ _ _ _ At Here)as I;vm_compute in I;exact I. }
destruct(YiLF _ _ _ _ At Here)as(s & Scope & Copy).
apply(Yh2F s caller q _ args rec(YcV _ _ _ _(proj1 M)Scope));try assumption.
destruct(Windows s Scope)as[Zero|(parent & Record & Rest)].
- destruct(YdO6 en s popped off size Current Off Size Scope)as(_ & Z).
exists size;split;[exact Z|now left].
- exact(Ykte en s popped off size parent rec(path_mapped _ _ _ _ M(Yac _ _ _ _ Scope))
Record Current Off Size Scope(or_intror Rest)).
Qed.
End QadS.

Module QYc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QOn QP1 Qow QuS QU QoZ QaE QZ Qap Qbq QY Qa3 QadS QJ QQ QT QN Qao Qaa Qab QbA QcK QcZ Qqk QwA Qah ProtectedGlobal Qce.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YdUy {F}(en u:state 64 F)q args rec parent:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
memory en rec=panSem.Word parent ->YG parent ->
let base:=Y8(memory en)parent 24 in
let off:=Y8(memory en)rec 72 in
let size:=Y8(memory en)rec 80 in
(0<w2n size ->scratchStart<=w2n base /\ w2n base+w2n off<dimword 64) ->
(forall ds arm s len,lreach(Yh guestFn_finish_child)en YdO ds ->
memory ds=memory en ->YD ds parent ->
(arm=Yji \/ arm=YkE) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)en YrJ s ->
eval s(Ykx 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->
Yj s parent 24=Yj ds parent 24) ->
lreach(Yh guestFn_finish_child)en q u ->YJ q(strlit "memcpy")args ->
Ycm0 u args.
Proof.
intros M Cur Parent Fr base off size Fits Keep Site Here d src n Av.
destruct(Yetv en u q args Site Here)
as(ds & arm & s & Dispatch & Mem & Active & Which & Run & Scope & Copy).
assert(Word:Yj en rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(YdO6 en s rec off size Cur(Ybo _ _ _) (Ybo _ _ _)Scope)as(Off & Size).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Scope))as Ms.
destruct(Yeh2 s u q args size(proj1 Ms)Size Copy Here d src n Av)as(len & Len & Min & Pos & Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:YD s parent).
{ assert(K:keeps_key(strlit "ev")Yme arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(arm,ds)
(YcV _ _ _ _(proj1 M)Dispatch)K None s Run);exact Ev. }
assert(Cell:Yj s parent 24=panSem.Word base).
{ rewrite Same;unfold Yj;rewrite Mem;apply(Ybo en parent 24). }
pose proof(YeC s parent 24 base Es(Yca s parent 24 Ms Fr ltac:(lia)eq_refl)Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low & Fit).
rewrite <-(n2w_w2n off)at 1;rewrite(Yq base(w2n off)Fit);lia.
Qed.

Import QaL QIK QbQ.
Lemma YheA {F}(en:state 64 F)parent rec:
holds(suspended_output parent rec)(memory en) ->Yab en parent ->
0<w2n(Y8(memory en)rec 80) ->
scratchStart<=w2n(Y8(memory en)parent 24) /\
w2n(Y8(memory en)parent 24)+w2n(Y8(memory en)rec 72)<dimword 64.
Proof.
intros(_ & _ & Requested)(fp & Fp & Low & Len & Limit)Pos;split;[exact Low|].
destruct Requested as[Z|Fit];[rewrite Z in Pos;change(0<0)in Pos;lia|pose proof(w2n_lt fp);lia].
Qed.
End QYc.

Module QcYZ.
Import QmL.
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
Import QOn Qa3 QDK Qow Qjq QY QN QT Qoj QU.
Open Scope N_scope.
Import QS7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcW QOg Qac Qld.
Lemma Ygo2 {F}(e ds:state 64 F)rec parent previous kind msg:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yiq e rec parent previous kind msg ->kind<>n2w 2 ->
lreach(Yh guestFn_finish_child)e YdO ds ->
Yl ds=Yl(Ye2 e parent previous).
Proof.
intros Cur(Par & Prev & Tag & _)Other R.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(Yar8 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yar8 _ _ _ _ _ Rr);vm_compute;reflexivity].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
lazymatch type of Ev2 with eval ?sn _=Some ?a =>
assert(T:a=ValWord kind)by(apply(YDy sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
assert(P0:Yj e rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Par).
lazymatch type of Ev1 with eval ?sn _=Some ?a =>
assert(Tp:a=ValWord parent)by(apply(YDy sn rec 0 parent a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact P0|exact Ev1])end.
subst v1 v2.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
set(entry:=sn)in *;
assert(W:Ya entry(strlit "kind")kind /\Ya entry(strlit "parent")parent /\Ya entry(strlit "rec")rec)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity);
destruct W as(K & Pp & Re);
assert(NK:~Ya entry(strlit "kind")(n2w 2))by(unfold Ya in K|-*;rewrite K;intro Eq;apply Other;now injection Eq);
pose proof(YawZ entry mid NK Create)as Eq;subst mid end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pp in SetEv;
destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as <-|discriminate].
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?expr]=>destruct(eval st expr)as[val|]eqn:Read in SetRec end;[|discriminate].
pose proof(YDy _ rec 8 previous val Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as <-|discriminate].
reflexivity.
Qed.
End QcYZ.

Module QcGt.
Import QmL.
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
Import QOn Qa3 QDK Qow Qjq QY QN QT Qoj QU.
Open Scope N_scope.
Import QS7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yiwh {F}(e ds:state 64 F)rec kind:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->
lreach(Yh guestFn_finish_child)e YdO ds ->
FLOOKUP(locals ds)(strlit "kind")=Some(ValWord kind).
Proof.
intros Cur Tag R.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(Yar8 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yar8 _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(YXH _ _ _ _ SetRec)as(_ & Lrec);destruct(YXH _ _ _ _ SetEv)as(_ & Lev).
rewrite Lrec,Lev,(Ylc(strlit "kind")Yco eq_refl _ _ None Create Logic.I).
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
lazymatch type of Ev2 with eval ?sn _=Some ?a =>
assert(T:a=ValWord kind)by(apply(YDy sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(f_equal(@Some _)T).
Qed.
Lemma YdHB {F}(e:state 64 F)rec kind:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->kind<>n2w 2 ->
~(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true).
Proof.
intros Cur Tag Other(ds & w & R & Test & B).
cbn[eval]in Test;rewrite(Yiwh e ds rec kind Cur Tag R)in Test.
assert(Z:asm.word_cmp asm.Equal kind(n2w 2)=false)by(cbn[asm.word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
change(Some(ValWord(if asm.word_cmp asm.Equal kind(n2w 2)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite Z in Test;injection Test as <-;discriminate B.
Qed.
End QcGt.

Module Q1S.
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
Import QOn QwM QRb QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqo Qqc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YifC:=match YdO with Seq(If _ c _)_=>c|_=>panLang.Skip end.
Definition Yiit:=match YifC with Dec _ _ _(If _ _ b)=>b|_=>panLang.Skip end.
Definition Ybdp:=match Yiit with Seq _(Seq r _)=>r|_=>panLang.Skip end.


Example creation_set_retdata_shape:Ybdp=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Proof. reflexivity. Qed.

Definition YfKH {F}(x u:state 64 F):=
(exists a b c,evaluate(Yht,x)=(None,a) /\evaluate(YS6,a)=(None,b) /\
evaluate(Yo2,b)=(None,c) /\evaluate(Yn7,c)=(None,u)) \/
(exists a y args body ls rt val z,evaluate(Yc0,x)=(None,a) /\evaluate(Ybdp,a)=(None,y) /\
QJ.entry_call y(strlit "address_to_u256")args body ls rt /\
evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) /\u=set_var(strlit "av")val(set_locals(locals y)z)).

Lemma Ydvq {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
exists sn mid ds v,lreach(Yh guestFn_finish_child)e Yco sn /\Yl sn=Yl e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Yco,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e YdO ds /\memory ds=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
YfKH(set_var(strlit "empty")v ds)u.
Proof.
intros R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Ybd7 e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.
destruct(YXH _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(YXH _ _ _ _ SetEv)as(Mev & Lev).
destruct(Yaf4 _ _ _ _ SetRec)as(_ & Krec).
destruct(Yaf4 _ _ _ _ SetEv)as(_ & Kev).
pose proof(Ylc(strlit "parent")Yco eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
lazymatch type of P with lreach _ _ _ ?d=>
assert(Front:lreach(Yh guestFn_finish_child)e Yco sn /\Yl sn=Yl e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Yco,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e YdO d /\memory d=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8);
adv Pb Rb Here;
lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;
refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]
end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Ya0G _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Ya0H e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold YfKH.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(b & Eb & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|[Rx|(c & Ec & Pa3 & Ra3)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> & _)|[Rx|(x & Ex & Pa4 & Ra4)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_ & ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(y & Ey & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|(body & ls & rt & val & z & En & Run & _ & Pa3 & Ra3)];[notsite Here|].
destruct(call_leaf _ _ _ _ _ _ Ra3 Logic.I)as(_ & ->).
exists a,y;eexists;exists body,ls,rt,val,z;split;[exact Ea|split;[exact Ey|split;[exact En|split;[exact Run|reflexivity]]]].
Qed.

Import QoF Qcv QbP.
 
Definition YfnM:=fold_left YaJG(map strlit["bswap64";"u256_from_be";"address_to_u256"])no_reads.
Lemma YhxI {F}:@read_env F YfnM.
Proof. exact(YoB YaJG(@read_env F)(@Ya7O F)_ _ YgZ). Qed.
Lemma YcG2 {F}(y z:state 64 F)args body ls rt val:code y=Yi ->
QJ.entry_call y(strlit "address_to_u256")args body ls rt ->
evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->memory z=memory y /\globals z=globals y.
Proof.
intros C(vs & _ & Look & _)Run;rewrite C in Look.
assert(A:YfnM(strlit "address_to_u256")=true)by(vm_compute;reflexivity).
pose proof(YhxI _ A vs body ls rt Look(set_locals ls(dec_clock y))z _ C Run)as D.
exact(conj(f_equal fst D)(f_equal snd D)).
Qed.

 
Lemma YdpR {F}(a y:state 64 F)(parent ew:word 64):
code a=Yi ->YD a parent ->YG parent ->FLOOKUP(globals a)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(Ybdp,a)=(None,y) ->Yaky a y parent /\YV7 a y.
Proof.
intros C Ev Fr Emp E.
assert(K:YV7 a y).
{ intros k I;refine(Yao k Yc2a _(Ybdp,a)C _ None y E).
- exact(proj1(forallb_forall _ _)(proj1 YeSo)k I).
- revert k I;apply(forallb_forall(fun k=>keeps_key k Yc2a Ybdp));vm_compute;reflexivity. }
split;[|exact K].
rewrite creation_set_retdata_shape in E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals a)(strlit "empty"))as[ve|]in Args;try discriminate Args.
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros w Hw;change(memory z w=memory a w).
lazymatch type of Run with evaluate(_,?en)=_=>exact(Yk8v en z parent ew rv C Ev eq_refl Emp Fr Run w Hw)end.
Qed.

 
Definition YicX:=Eval vm_compute in call_closure 5000[] (Qcr.callees Yco).
Definition YfIM f:=existsb(fun g=>bool_decide(g=f))YicX.
Lemma Ya3o {F}(sn mid:state 64 F)r:code sn=Yi ->evaluate(Yco,sn)=(r,mid) ->
FLOOKUP(globals mid)(strlit "evm_empty")=FLOOKUP(globals sn)(strlit "evm_empty").
Proof.
intros C E;refine(Yao _ YfIM _(Yco,sn)C _ r mid E);vm_compute;reflexivity.
Qed.

 





 





Theorem Yih1 {F}(e u:state 64 F)q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Yco sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\exists hp,Yo mid hp /\w2n hp<=scratchStart) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
YD u parent /\Yge u parent /\YbBo u parent.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Ydvq e u q args Site Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Room & hp & Hp & Hpl).
set(x:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YD x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yge x parent)
by(apply(Ya7i mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:Yqx x parent prev)by exact(YaKq mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Ya3o sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yo x hp)by(unfold Yo;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & y & cargs & body & ls & rt & val & z & Ea & Ey & En & Run & ->)].
- assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YbYT x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W & K).
destruct(YcwL x u parent Px W K)as(Pu & Wu).
exact(conj(YHb _ _ _ K Evx)(conj Pu Wu)).
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Yc0 _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YP _ _ _ _ Ea Mx)as Ma.
destruct(YdpR a y parent ew(proj1 Ma)(YHb _ _ _ Ka Evx)Fr(YaO0 _ _ _ Ka Empx)Ey)as(Wy & Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(YcG2 y z cargs body ls rt val Cy En Run)as(Mz & Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:Yaky x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YbSR _ _ _ _(YbBl _ _ _ Pa)Wy a0 H0). }
assert(K:YV7 x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YanD _ _ _ Ka Ky k I). }
destruct(YcwL x w parent Px W K)as(Pu & Wu).
exact(conj(YHb _ _ _ K Evx)(conj Pu Wu)).
Qed.

Theorem YetI {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->Yge e parent ->
Yqx e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Yco sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\exists hp,Yo mid hp /\w2n hp<=scratchStart) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
YD u parent /\Yge u parent /\YbBo u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(YjG0 e u q args rec parent prev hp ew M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
exact(Yih1 e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Q1S.

Module QadF.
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
Import QOn QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS Qqk QwA Qm5 QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet.
Import QS7 QaY QwM QmL Qac.

Import QRb Q1S Qyl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Ygpg {F}(e ds:state 64 F)(q:prog 64)(u:state 64 F):=
(exists a b c,evaluate(Yht,ds)=(None,a) /\evaluate(YS6,a)=(None,b) /\
evaluate(Yo2,b)=(None,c) /\u=c /\q=Yn7) \/
(exists a,evaluate(Yc0,ds)=(None,a) /\lreach(Yh guestFn_finish_child)e YtA a /\u=a /\q=Yn7).

Lemma YcQt {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "set_retdata")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(Yh guestFn_finish_child)e YdO ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
Ygpg e ds q u.
Proof.
intros R Here.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(YXH _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(YXH _ _ _ _ SetEv)as(Mev & Lev).
pose proof(Ylc(strlit "kind")Yco eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(YcBI sn mid gwz Test Message Create)as Same end.
destruct(Yaf4 _ _ _ _ SetRec)as(_ & Krec).
destruct(Yaf4 _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Ya0G _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Ya0H e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Ygpg.
+ left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(b & Eb & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|[Rx|(c & Ec & Pa3 & Ra3)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> & _)|[Rx|(x & Ex & Pa4 & Ra4)]];[notsite Here| |exfalso;pose proof(Yfo _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
+ right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(x & Ex & Pa2 & Ra2)]];[notsite Here| |exfalso;pose proof(Yfo _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
exists a;split;[exact Ea|split;[exact Pa1|split;[reflexivity|rewrite Eq;reflexivity]]].
Qed.

 
Definition YfKU {F}(x:state 64 F)(q:prog 64)(u:state 64 F):=
(exists a b c,evaluate(Yht,x)=(None,a) /\evaluate(YS6,a)=(None,b) /\
evaluate(Yo2,b)=(None,c) /\u=c /\q=Yn7) \/
(exists a,evaluate(Yc0,x)=(None,a) /\u=a /\q=Ybdp).

Lemma Ydvs {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "set_retdata")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
exists sn mid ds v,lreach(Yh guestFn_finish_child)e Yco sn /\Yl sn=Yl e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Yco,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e YdO ds /\memory ds=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
YfKU(set_var(strlit "empty")v ds)q u.
Proof.
intros R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Ybd7 e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.
destruct(YXH _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(YXH _ _ _ _ SetEv)as(Mev & Lev).
destruct(Yaf4 _ _ _ _ SetRec)as(_ & Krec).
destruct(Yaf4 _ _ _ _ SetEv)as(_ & Kev).
pose proof(Ylc(strlit "parent")Yco eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
lazymatch type of P with lreach _ _ _ ?d=>
assert(Front:lreach(Yh guestFn_finish_child)e Yco sn /\Yl sn=Yl e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Yco,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e YdO d /\memory d=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8);
adv Pb Rb Here;
lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;
refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]
end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Ya0G _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Ya0H e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold YfKU.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(b & Eb & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|[Rx|(c & Ec & Pa3 & Ra3)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> & _)|[Rx|(x & Ex & Pa4 & Ra4)]];[notsite Here| |exfalso;pose proof(Yfo _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(y & Ey & Pa2 & Ra2)]];[notsite Here| |exfalso;pose proof(Yfo _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
exists a;split;[exact Ea|split;[reflexivity|rewrite Eq;reflexivity]].
Qed.
End QadF.

Module Qcs4.
Import QYc QS7 QP1.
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
Import QN Qap QQ QaL Qcj Qpb Qm4 QbQ Qtj Qvk Qas QabO QY QT Q9E QOg QcW QKc QeX Qf7 QTV Qcf Qni QdO QbM.
Import QcYZ QcGt QmL Qa3 QRb QwM QdX QaE Qao Qm5 QgW Qab QU QA6 Qd6.
Import Qad Qow Qqk QadF QBk QacK QR5 Qom QaV Qb9w QJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YhIb {F}(head s:state 64 F)child rec parent previous kind message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Ya0 s child rec ->Yiq s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->YSJ s parent ->YG parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->Yab s parent ->holds(suspended_output parent rec)(memory s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ycn s bs tx msg fence first[(parent,previous)] ->Ycp s parent previous ->
YHP s parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 s parent fence ->
(forall q t args,lreach(Yh guestFn_finish_child)s q t ->YJ q(strlit "memcpy")args ->
Ycm0 t args) /\
(forall q t args,lreach(Yh guestFn_finish_child)s q t ->YJ q(strlit "stack_push")args ->
YD t parent /\Yge t parent /\YbBo t parent) /\
(forall q t args body ls rt r z,lreach(Yh guestFn_finish_child)s q t ->YJ q(strlit "set_retdata")args ->
QJ.entry_call t(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock t))=(r,z) ->
Yaf r ->handled_child_return(set_locals ls(dec_clock t))body r).
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor.
pose proof Stack as(Ev & Cur & (ew & Empty) & PS).
pose proof Link as(Par & _ & Tag & _).
assert(Word:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Par).
assert(Placed:Yge s parent).
{ destruct PS as(b & sp & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S & T & H & I & J).
destruct Saved as(b' & sp' & cap' & A & B & D & E & F1 & F2 & F3).
exists b',sp',cap',fp,top;repeat split;try tauto;lia. }
assert(Room:Yqx s parent previous)by(left;exact(proj1 SO)).
destruct(proj1(proj1 Gs))as(hp & _ & _ & _ & Hp & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
assert(R:YG child /\Ypb s child).
{ destruct Joint as(_ & (ev & rc & a & b & Fc & _ & _ & (V & _) & (h & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _) & (bound & Rows) & L) & _).
unfold YD in V,Ev;rewrite Ev in V;injection V as <-.
destruct(YSu s h bound child msg old fresh warm a b _ W Group Rows L)as(_ & TA & TB).
split;[exact Fc|right;exists h,a,b;split;[unfold YeH in *;tauto|change(w2n h<=scratchStart)in Hi;exact(N.le_trans _ _ _ Hi(proj1 Fc))]]. }
pose proof(YiwM s child parent M Ev(proj1 R)Fr ltac:(lia)(proj2 R))as Roll.
assert(Merge:forall ds a,lreach(Yh guestFn_finish_child)s YdO ds ->memory ds=memory s ->
YD ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals s)k) ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart).
{ intros u v Ds Mem Act Keys0 Run.
pose proof(Ygo2 s u rec parent previous kind message Cur Link Kind Ds)as Frame.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Ch:Ya u(strlit "child")child)by(unfold Ya;rewrite(YRP s u Ds);exact Ev).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Ds))as Mu.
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
assert(Cu:Ycn u bs tx msg fence first[(parent,previous)]).
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
destruct(Yafc head u v child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Run)as(Gv & _ & Fields).
destruct(proj1(proj1 Gv))as(h & _ & _ & _ & Ptr & _ & Hi & _).
split;[exact Fields|exists h;exact(conj Ptr Hi)].
}
split.
{ intros q t args Reach Here.
refine(YdUy s t q args rec parent M Cur Par Fr(YheA s parent rec SO Buf)_ Reach Here).
intros ds arm u len D Mem Evd Which Run Scope Size Pos RoomSize.
exact(YkZa s rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge
ds arm u len parent rec D Mem Evd Which Run Scope Size Pos Cur RoomSize). }
split.
- intros q t args Reach Here.
refine(match YjGZ s t q args rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge Reach Here with
|or_introl Bad=>False_rect _(YdHB s rec kind Cur Tag Kind Bad)
|or_intror Good=>Good end).
- intros q t args body ls rt r z Reach Here Enter Run Flow.
destruct(YcQt s t q args Reach Here)as[Bad|(ds & Ds & Mem & Act & Keys & Prefix)].
{ exact(False_rect _(YdHB s rec kind Cur Tag Kind Bad)). }
pose proof(Act rec parent Cur Word)as Ed.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Ds))as Md.
assert(Keep:YD t parent /\parent_fields ds t parent).
{ destruct Prefix as[(a & b & c & Ea & Eb & Ec & -> & _)|(a & Ea & _ & -> & _)].
- assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
pose proof(YP _ _ _ _ Ea Md)as Ma.
pose proof(pre_keys Yht _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)as Ka.
pose proof(pre_keys Ynh _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(YHb _ _ _ Ka Ed)as Ae.
exact(conj(YHb _ _ _ Kc Ae)(Ydu6 _ _ _ _(Roll ds a Ds Mem Ed Keys Ea)
(Yba5 a c parent None(proj1 Ma)Ae Fr Acc))).
- exact(conj(YHb _ _ _(pre_keys Yc0 _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)Ed)
(proj1(Merge ds a Ds Mem Ed Keys Ea))). }
destruct Keep as(Et & Ft).
assert(Zero:Yj t parent 216=panSem.Word(n2w 0)).
{ rewrite(Ft 216 ltac:(cbn;tauto));unfold Yj;rewrite Mem;exact(proj1 SO). }
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Reach))as Mt.
destruct(Yb9g t args body ls rt(proj1 Mt)Enter)as(p & nv & _ & -> & Ln).
set(en:=set_locals ls(dec_clock t))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP _(Yju 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 Mt)Run). }
destruct(N.eq_dec(w2n nv)0)as[Z|NZ].
+ assert(nv=n2w 0)by(rewrite <-(n2w_w2n nv),Z;reflexivity);subst nv.
eapply clear_retdata_case;[exact Et|exact Fr|exact Ln].
+ eapply grow_retdata_case with(ev:=parent)(len:=nv)(cap:=n2w 0);[exact Et|exact Fr|exact Ln| |change(0<w2n nv);lia].
exact(YQ0 en parent 216 _ Mt Fr Et ltac:(cbn;tauto)Zero).
Qed.
End Qcs4.

Module Q6u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QZe QPa QbV QbU Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.
Import QcFg Q9Q Qn9 QahF QbfM QUq QtW Qh7 QbD Qd7 QbF QgR QeV.
Import alignment.

Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybr F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Local Abbreviation step:=(Yas4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).


Theorem YkDC(call z:state 64 F)ev len cap rv:
mapped call ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YD call ev ->YG ev ->
Ya call(strlit "n")len ->eval call(Ya7(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->evaluate(Yh guestFn_set_retdata,call)=(Some(panSem.Return rv),z) ->
reg call ->exists dst,Yj z ev 144=Word dst /\Yj z ev 216=Word len /\
Ya8F bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns z dst(w2n len) /\
reg z /\(forall a,watch a ->memory z a=memory call a).
Proof.
intros M Owned Room Before Ev Fr Arg Cap Grow Run Reg.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Ypy ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Ya8L call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct(YcnE call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)
as(Keys & Bounds & Destination & Used & Capacity & W).
set(top:=Y7P hp len)in *.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity|
unfold top,Y7P,Yaa;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|
now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
exists hp;split;[exact Destination|split;[exact Capacity|split]].
- refine(YiSl call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top(w2n len)
M Reg Owned Frame ltac:(lia)_ _);now rewrite Keys,FLOOKUP_UPDATE.
- split;[refine(YgJ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE|].
intros a A;apply Keep;pose proof(Fits _ _ Owned);pose proof(Before a A);lia.
Qed.

Definition Yb8D(call:state 64 F)ev:=
Yj call ev 216=Word(n2w 0) \/exists dst cap,Yj call ev 144=Word dst /\Yj call ev 216=Word cap /\
Ya8F bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).

Lemma YdQ0(call:state 64 F)ev(len cap:word 64):
mapped call ->YD call ev ->YG ev ->Yb8D call ev ->
eval call(Ya7(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->
exists dst,eval call(Ya7(strlit "ev")144)=Some(ValWord dst) /\
Ya8F bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).
Proof.
clear watch;intros M Ev Fr[Zero|(dst & saved & D & C & A)]Read NZ Fits.
- rewrite(QR5.YQ0 call ev 216 _ M Fr Ev ltac:(cbn;auto)Zero)in Read.
injection Read as <-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia.
- rewrite(QR5.YQ0 call ev 216 _ M Fr Ev ltac:(cbn;auto)C)in Read.
injection Read as <-;exists dst;split;[exact(QR5.YQ0 call ev 144 _ M Fr Ev ltac:(cbn;auto)D)|exact A].
Qed.




Theorem YdQ2(x z:state 64 F)args body ls rt r ev:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YD x ev ->YG ev ->Ybd x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(forall len cap,Ya call(strlit "n")len ->eval call(Ya7(strlit "ev")216)=Some(ValWord cap) ->
len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ya7(strlit "ev")144)=Some(ValWord dst) /\
Ya8F bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->
evaluate(body,call)=(r,z) ->Yaf r ->step call z.
Proof.
intros M Owned Room Before Ev Fr(empty & Empty)Enter call Reuse Run Flow.
pose proof(YCH x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Ym9(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QtW.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val & N & Shape).
destruct(Ye4 val Shape)as(len & ->).
destruct(YcG x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv & ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Ypy ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(decide(len=n2w 0))as[->|Nonzero].
- destruct(Y48 call z ev empty rv Arg Ev Empty Run)as(G & W).
refine(Ya9f _ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Owned Room Before _ Run).
split;[intros;now rewrite G|intros a Low;exact(W a(Away a Low))].
- destruct(YBw call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap & Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst & Dst & Area).
exact(YkSn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
call z ev dst cap len rv M Room Before Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run). }
intros Reg;destruct(YkDC call z ev len cap rv M Owned Room Before Ev Fr Arg Cap Grow Run Reg)
as(dst & _ & _ & _ & Result);exact Result.
Qed.
End Retdata.
End Q6u.

Module Qaqx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QOE QcU Qic QaR QQ QG Qad QJ Qac QU Qbo QaV QT QN Qae.
Open Scope N_scope.


Import QaoO QalS Ql4 Qmt Qbr.
Theorem YgQJ {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns(watch:word 64->Prop)n r:
let reg:=fun st=>Ybr st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Ya s(strlit "n")n ->w2n n<=65536 ->
(forall en fin hp ret,reached YCF s(Yh guestFn_set_code)en ->
Ya en(strlit "code")hp ->Ya en(strlit "code_len")n ->
w2n hp+w2n n<=w2n Yy ->Yo s hp ->Yck2 s en hp ->reg en ->
evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->
reg fin /\forall a,watch a ->memory fin a=memory en a) ->
evaluate(YCF,s)=(r,t) ->YaU r ->reg s ->
reg t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YbW1 s t err(proj1 M)Run). }
2:{ exfalso;refine(YcNs _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(YgDj s t hp n ret M Ptr Max Narg Small Run)as(en & fin & v & At & Code & Len & Range & Heap & A & I & Exec & Last & Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr
(YgJ s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec)as(Rt & W).
split;[exact(YfV fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End Qaqx.

Module QaoP.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Import Q21.
Import Qag.
Import Quv.
Theorem Ye1u {F}(s t:state 64 F)child ret:
Ya s(strlit "child")child ->evaluate(Yh guestFn_create_finish,s)=(Some(panSem.Return ret),t) ->
exists n(x u:state 64 F),Yj s child 128=panSem.Word n /\FLOOKUP(locals x)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\w2n n<=65536 /\Ya x(strlit "n")n /\code x=code s /\memaddrs x=memaddrs s /\Yx x=Yx s /\Yx u=Yx t /\reached(Yh guestFn_create_finish)s YbWS x /\evaluate(YbWS,x)=(Some(panSem.Return ret),u).
Proof.
intros Kid Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(codeval & z & ReadCode & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nval & u & Read & Checks & ->).
lazymatch type of Checks with evaluate(Seq ?p ?q,?st)=_=>pose proof(Yhzv p q st u ret eq_refl Checks)as Later;set(x:=st)in Later end.
assert(Reached:reached(Yh guestFn_create_finish)s YbWS x).
{ pose proof(reached_root(Yh guestFn_create_finish)s)as P.
destruct(Yacx _ _ _ _ _ _ _ _ _ P Run)as(v & end1 & V1 & P1 & E1 & _);rewrite ReadCode in V1;injection V1 as <-;rewrite Body in E1;injection E1 as <-.
destruct(Yacx _ _ _ _ _ _ _ _ _ P1 Body)as(v & end2 & V2 & P2 & E2 & _);rewrite Read in V2;injection V2 as <-.
lazymatch type of Checks with evaluate(Seq ?a ?b,?st)=_=>pose proof(YaQC a b st u ret eq_refl Checks)as G;
pose proof(reached_child _ _ _ _ _ _ P2(seq_right_run a b st st G))as P3 end.
lazymatch type of Later with evaluate(Seq ?a ?b,x)=_=>pose proof(YaQC a b x u ret eq_refl Later)as G2;
exact(reached_child _ _ _ _ _ _ P3(seq_right_run a b x x G2))end. }
assert(V:FLOOKUP(locals x)(strlit "n")=Some nval)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Later;cbn[evaluate_body]in Later;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Later.
cbn[evaluate_body eval]in Later;rewrite V in Later;destruct nval as[[n]| | ];try discriminate Later.
cbn[ValWord word_cmp]in Later;rewrite word_lo_w2n in Later;change(w2n(n2w 65536:word 64))with 65536 in Later.
destruct(N.ltb_spec 65536(w2n n))as[Large|Small].
- cbn iota in Later;rewrite(evaluate_eqn(Raise _ _))in Later;cbn[evaluate_body eval]in Later;destruct(FLOOKUP _ _)in Later;try destruct(_ && _)%bool in Later;discriminate Later.
- exists n,x,u;split.
2:{ split;[unfold x;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|]. split;[exact Small|split;[exact V|repeat split;try reflexivity;try exact Reached]].
cbn iota in Later;rewrite(evaluate_eqn panLang.Skip)in Later;exact Later. }
lazymatch type of Read with eval ?st _=_=>assert(K:Ya st(strlit "child")child)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid);
exact(Ym5 _ _ _ _(QU.Ybc st _ _(n2w 128)K)Read)end.
Qed.
End QaoP.

Module Qbh9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE QZ Qap Qae Qbo Qad QJ QQ QG QN QT Qbw QAV Qqv QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YgDn {F}(x t:state 64 F)f args body ls rt r frame hp:
let call:=set_locals ls(dec_clock x)in
mapped x ->YD x frame ->YG frame ->Yps f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->
Yo call hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
table_heap_frame call t hp hp /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals call)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals call)(strlit "bal_idx_accts").
Proof.
intros call M Active Fr Fee Enter Run Ptr A Cap.
pose proof(YaUW x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YgH body call a(proj1 M)(YSz x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- constructor;[exact Ptr|exact Top|exact A|exact(conj(N.le_refl _)Cap)|apply G|apply G|exact D|exact B|exact Low];cbn;auto.
- split;apply G;unfold dispatch_names;cbn;intuition congruence.
Qed.
End Qbh9.

Module Qa8o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QaGv QaE Qap QZ QFo QcU QaR Qbo Qad QJ Qaf Qab Qaa QQ QG QT QN QbL QtS Qd7 Qam QaV Qel Qa2 Qah ProtectedGlobal Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbEW f:=f=strlit "refill_frame_state_gas" \/f=strlit "frame_halt".

Theorem YekV {F}(s t:state 64 F)f args p ls rt child r: mapped s ->YbEW f ->
QJ.entry_call s f args p ls rt ->YG child ->YD s child ->
let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->Yaf r ->
forall h,Yo en h ->w2n h<=w2n Yy ->alignment.aligned 3 h ->
table_heap_frame en t h h /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts").
Proof.
intros M Names Enter Fr Ev en Run Flow h Ptr Max Al.
destruct(YcG s t f args p ls rt r(proj1 M)
ltac:(destruct Names as[->| ->];vm_compute;reflexivity)Enter Run Flow)as[v ->].
assert(Check:YcmQ p=true /\forall a,w2n a+8<=w2n h ->memory t a=memory en a).
{ destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai s(strlit "refill_frame_state_gas")vs[]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
split;[vm_compute;reflexivity|intros a Low].
destruct(YBw en child 64 M Fr Ev ltac:(lia)eq_refl)as(left & L).
destruct(YBw en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill & S).
apply(Ycyn en t child left spill v Ev L S Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yy)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia].
- assert(Fn:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(err & _ & Err & ->).
split;[vm_compute;reflexivity|intros a Low].
destruct(YBw en child 64 M Fr Ev ltac:(lia)eq_refl)as(left & L).
destruct(YBw en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent & S).
apply(Ycon en t child spent left err v Ev Err S L Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yy)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia]. }
destruct Check as(G & Words);unfold YcmQ in G;rewrite forallb_forall in G.
assert(Globals:forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals en)k).
{ intros k K;exact(YbD k _(Ybw k 4)p(G k K)en t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[constructor|split];try assumption;try(apply Globals;cbn;tauto).
- unfold Yo;rewrite Globals by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Max).
Qed.
End Qa8o.

Module Qbwy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qhj Qav Qam QdH QaK5 QaB QcE QU QQ QaJ QaF QZ Qaa QaE Qit Q4i Qre Qfc QdE.
Open Scope N_scope.
Import Parameters.
Import Qac Qag QJ Qbv Qd1 Qbr QaV.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
 
Lemma Ye5d(Q:state 64 F->Prop)f args tag key h:tag=strlit "EvmErr" ->
(forall s body ls rt r z,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->
P s ->Q s ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->P z) ->
YdX root start P h ->forall s r t,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->
P s ->Q s ->evaluate(panLang.Call(Some(None,Some(tag,(key,h))))f args,s)=(r,t) ->YaU r ->P t.
Proof.
intros Tg Fn Hp s r t At Live Tag E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B I)as Before;injection E as <- <-;match goal with |-P ?z=>exact(same u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply reached_child;[exact At|exact(handler_run None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(same u z eq_refl Before)end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B Flow)as Before.
match goal with |-P ?z=>exact(same u z eq_refl Before)end.
Qed.
End Handled.
End Qbwy.

Module QajW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qa8o QcQ QJ Qaf QT QN Qc5 Qa2 QhJ Q4i QaE Qak QaF QQ QG Qaa Qab Qbo Qad Qap Qae QaGv Qbr QaV QZ QbK Qro QdH ProtectedGlobal QU.
Open Scope N_scope.

Definition YaNx:=match Yiv with
|Seq(If _(Dec _ _ _(Seq _(Dec _ _ _(Seq(panLang.Call(Some(None,Some(_,(_,h))))_ _)_))))_)_=>h
|_=>panLang.Skip end.

Definition YbFx:=map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt"].
Definition YenR:=check_name(strlit "ev")(check_name(strlit "ev")(YEu(strlit "ev"))(strlit "ceil32"))(strlit "words_of").
Example deposit_keeps_ev:forallb(fun f=>call_global_check(strlit "ev")(enabled YenR)(Ym9 f))YbFx=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbBN {F}(s t:state 64 F)f args p ls rt child r:code s=Yi ->
List.In f YbFx ->QJ.entry_call s f args p ls rt ->YD s child ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->YD t child.
Proof.
intros C Member Enter Active Run;pose proof deposit_keeps_ev as Check;rewrite forallb_forall in Check.
pose proof(YCH s f args p ls rt C Enter)as Eq.
unfold YD;rewrite(YbD _ _(@Ybcu F _ _ _(@Ybcu F _ _ _(Yms _)))p ltac:(rewrite Eq;apply Check;exact Member)
(set_locals ls(dec_clock s))t r C Run);exact Active.
Qed.

Definition YclW:=panLang.Store(Yfl(strlit "ev")120)(Var Global(strlit "evm_empty")).
Definition YcGd:=panLang.Store(Yfl(strlit "ev")128)(Const(n2w 0)).
Definition YsS f args:prog 64:=panLang.Call(Some(None,None))f args.
Example deposit_handler_shape:YaNx=
Seq(YsS(strlit "state_restore")[Var Local(strlit "snapshot")])
(Seq(YsS(strlit "refill_frame_state_gas")[])(Seq(YsS(strlit "frame_halt")[Var Local(strlit "err")])
(Seq YclW YcGd))).
Proof. reflexivity. Qed.

Local Opaque evaluate Yi.
Lemma YeRB {F}(s t:state 64 F)q frame h r:mapped s ->YD s frame ->YG frame ->
Yhq s(strlit "evm_empty") ->Yo s h ->alignment.aligned 3 h ->w2n h<=w2n Yy ->
(q=YclW \/q=YcGd) ->evaluate(q,s)=(r,t) ->YaU r ->
table_heap_frame s t h h /\globals t=globals s.
Proof.
intros M Child Fr(empty & Empty)Hp Al Max Kind E Flow.
assert(Norm:r=None).
{ destruct r as[res|];[|reflexivity];destruct res;cbn in Flow;try contradiction;
destruct Kind as[->| ->];unfold YclW,YcGd in E;rewrite evaluate_eqn in E;
cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E. }
subst r;assert(Store:exists off val w,off<=200 /\q=panLang.Store(Yfl(strlit "ev")off)val /\eval s val=Some(ValWord w)).
{ destruct Kind as[->| ->];[exists 120, (Var Global(strlit "evm_empty")),empty|exists 128,(Const(n2w 0)),(n2w 0)];repeat split;try lia;assumption. }
destruct Store as(off & val & w & Bound & -> & Read).
destruct(Y6N s t _ _ E)as(_ & G & _);split;[|exact G].
destruct(YbE s t _ _ _ _(Ydy s _ frame off Child)Read E)as(_ & _ & Keep).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);constructor;try assumption.
- unfold Yo;now rewrite G.
- exact(conj(N.le_refl _)Max).
- now rewrite G.
- now rewrite G.
- intros a A;apply Keep;apply(heap_away_child frame a Fr);[change(w2n Yy)with scratchStart in Max;lia|exact Bound].
Qed.

Import QMe Qbv Q69 Qd1 Qag Qac Qao QCx.
Definition YCa:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",YaNx))))
(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")].

Import Qbwy.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s /\YD s child.
Hypotheses(M:mapped start)(Fr:YG child)(Empty:Yhq start(strlit "evm_empty")).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,Yo s h /\alignment.aligned 3 h /\w2n h<=w2n Yy.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->
YJ q f args ->forall s p ls rt r z,reached root start q s ->P s ->YD s child ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->
Yaf r ->P z.

Lemma YfOf q f args:List.In f YbFx ->YJ q f args ->
forall s p ls rt r z,reached root start q s ->live s ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->live z.
Proof.
intros Member Here s p ls rt r z At(Ps & Act)Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(YbBN s z f args p ls rt child r(proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:YbEW f).
{ unfold YbEW;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h & Hp & Al & Max).
destruct(YekV s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H & A & I).
exact(transfer(set_locals ls(dec_clock s))z h Ms H A I(same s(set_locals ls(dec_clock s))eq_refl Ps)).
Qed.
Lemma YenW f args:f<>strlit "create_finish" ->List.In f YbFx ->YdX root start live(YsS f args).
Proof.
intros NotFinish Member;refine(YZN root start live(fun _=>false)(fun g=>bool_decide(g=f))_ M _ _ _ _).
- intros s t Ms E D B(Ps & A);split;[exact(move s t Ms E D B Ps)|unfold YD;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(YfOf q f es Member Here s p ls rt r z At Live ltac:(contradiction)Enter E Flow).
- cbn[YsS YeM local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma YfOp q:(q=YclW \/q=YcGd) ->YdX root start live q.
Proof.
intros Kind s r t At(Ps & Ev)E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h & H & A & Max).
destruct(YeRB s t q child h r Ms Ev Fr(Yqg _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm & G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|now rewrite G|exact Ps]|unfold YD;now rewrite G].
Qed.
Theorem Yj94:forall s r t,reached root start YCa s ->live s ->Ya s(strlit "msg")message ->
evaluate(YCa,s)=(r,t) ->YaU r ->live t.
Proof.
assert(SameLive:forall s t,Yl t=Yl s ->live s ->live t).
{ intros s t E(Ps & A);split;[exact(same s t E Ps)|].
change(YD(Yl t)child);rewrite E;exact A. }
unfold YCa;apply(Ye5d root start live SameLive(fun s=>Ya s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(YfOf YCa(strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl)s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply YadS.
+ apply YenW;[discriminate|cbn;tauto].
+ apply YenW;[discriminate|cbn;tauto].
+ apply YenW;[discriminate|cbn;tauto].
+ apply YfOp;now left.
+ apply YfOp;now right.
Qed.
End Catch.
End QajW.

Module QbjI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import QOw QAU Qjq QRN Qbg Qbl.
Import QbV QOU Qbw ProtectedGlobal Qa2 Qak.
Definition Yck4:=List.map strlit["charge_state_gas";"charge_gas";"add_sat"].
Definition Yirg:list N:=[64;72;184;192].
Example deposit_helpers_checked:
forallb(Ya2v(Ydv Yck4)Yirg)Yck4=true /\
forallb(preserves_key(strlit "ev")4)Yck4=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbjI.

Module QbXR.
Import QaoP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE QZ Qap Qae Qbo Qad QJ QQ QG QN QT Qbw QAV Qqv QFo.
Import Qbh9 QajW QOE QMe Qbv Qag Qbe QaV QbjI Qab Qaa QbV Qbr QOU ProtectedGlobal QhJ Qa2 Qc5.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import Qbs Qwe Quv QaJ QaX Qbtv Qbg Q8c QU Qaf Qat Qav QqR Qoj.
Import extra.
Local Opaque evaluate Yi.
Section Return.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YG child.
Hypothesis Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp /\aligned 3 hp /\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Local Lemma YgzJ(s t:state 64 F)f args:mapped s ->YD s child ->Yps f=true ->
evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->P s ->P t /\YD t child.
Proof.
intros M A Fee Run Ps;destruct(YcW s t None f args Run)as(b & ls & rt & v & z & Enter & E & Last & _).
set(en:=set_locals ls(dec_clock s))in *;destruct(Heap s Ps)as(h & Ptr & Al & Max).
destruct(YgDn s z f args b ls rt _ child h M A Fr Fee Enter E Ptr Al Max)as(H & Ac & Ix).
pose proof(Transfer en z h M H Ac Ix(Move s en M eq_refl eq_refl eq_refl Ps))as Pz.
split.
- apply(Move z t(YP _ _ _ _ E M));[exact(f_equal(@Yx F)Last)|exact(f_equal(@memaddrs _ _)Last)|exact(f_equal(@be _ _)Last)|exact Pz].
- destruct Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
assert(Member:Ydv Yck4 f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold YD;rewrite(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Last:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals z)(strlit "ev")).
rewrite(Yyb _ _(proj2 deposit_helpers_checked)f Member vs b ls rt L en z _(proj1 M)E);exact A.
Qed.

Theorem Ye1O(s t:state 64 F)ret:mapped s ->YD s child ->P s ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists n c last,reached body s YCF c /\Ya c(strlit "n")n /\w2n n<=65536 /\
FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\YD c child /\P c /\evaluate(YCF,c)=(Some(panSem.Return ret),last) /\
(P last ->P t).
Proof.
intros M A Ps Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v0 & z0 & Read0 & _).
destruct(YfC5 s 120 v0 Read0)as(kid & Kid).
destruct(Ye1u s t kid ret Kid Run)as(n & x & u & _ & Message & Size & Nx & Cx & Dx & Same & End & Site & Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Move s x M Same Dx(Qbg.reached_byte_order _ _ _ _ Site)Ps)as Px.
unfold YbWS in Tail;cbn[Yh guestFn_create_finish panLang.body]in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & p & ls & rt & val & z & last & Args & Look & _ & Words & At & Fees & ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(YbCj(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _(proj1 Mx)Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D & _ & B & _).
assert(Pa:P a)by(exact(Move x a Mx Read D B Px)).
assert(Aa:YD a child)by(unfold YD;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydl q rest a _ _(YlT q eq_refl)Fees)as(b & Reg & Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydl q rest b _ _(YlT q eq_refl)Fees')as(c & Bank & Install)end.
pose proof(YgzJ a b(strlit "charge_gas")_ Ma Aa eq_refl Reg Pa)as(Pb & Ab).
pose proof(YgzJ b c(strlit "charge_state_gas")_(YP _ _ _ _ Reg Ma)Ab eq_refl Bank Pb)as(Pc & Ac).
assert(Visit:reached body s YCF c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:Ya c(strlit "n")n).
{ unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ylc(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ylc(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ylc(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ylc(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj McSlot(conj Ac(conj Pc(conj Install _))))))).
intro Pl;destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Dl & _ & Bl & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
apply(Move last t(YP _ _ _ _ Install Mc));[exact(eq_sym End)| | |exact Pl].
- rewrite Dt,Dl;exact(eq_sym(proj2 Mc)) || (rewrite(proj2 Mc),(proj2 M);reflexivity).
- rewrite Bt,Bl;exact(eq_sym(Qbg.reached_byte_order _ _ _ _ Visit)).
Qed.
End Return.
End QbXR.

Module Qan3.
Import Qbw QAV QY QZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE QZ Qap Qae Qbo Qad QJ QQ QG QN QT Qbw QAV Qqv QFo.
Import Qbh9 QajW QOE QMe Qbv Qag Qbe QaV QbjI Qab Qaa QbV Qbr QOU ProtectedGlobal QhJ Qa2 Qc5.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import QalS QU Qd1 Qao.
Import extra.
Local Opaque evaluate Yi.
Definition YaCI(child a:word 64):=forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w.
Lemma YZP child:YG child ->YaCI child(child+n2w 112)%w.
Proof.
intros Fr off[<-|[<-|[<-|[<-|[]]]]];intro Eql;apply(f_equal w2n)in Eql;
destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top;
rewrite !Yq in Eql by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YG child.
Hypothesis Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp /\aligned 3 hp /\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Let live(x:state 64 F):=P x /\YD x child.
Local Lemma lift x y:mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->live x ->live y.
Proof. intros M H D B(Px & Ev);split;[exact(Move x y M H D B Px)|unfold YD;now rewrite(f_equal snd H:globals y=globals x)]. Qed.
Local Definition before_deposit p:=YeM(arithmetic_read_only(arithmetic_reader 5))Yps p.
Lemma YgDq(TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->
(forall a,YaCI child a ->memory y a=memory x a) ->P x ->P y)p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaU r ->live z.
Proof.
intros Check x r z M L E Fl.
refine(YZN p x live _ _ p M lift _ _ Check x r z(reached_root _ _)L E Fl).
- intros q Test s res t At Ps Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(lift s t Ms(Ydf _(YbP 5)q Test s t res(proj1 Ms)Run)D B Ps).
- intros q f args Fee Here s b ls rt res t At(Ps & Ev)Enter Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
set(en:=set_locals ls(dec_clock s))in *;destruct(Heap s Ps)as(h & Ptr & Al & Max).
destruct(YgDn s t f args b ls rt res child h Ms Ev Fr Fee Enter Run Ptr Al Max)as(H & A & I).
assert(Cells:forall a,(forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w) ->memory t a=memory en a).
{ intros a Away;exact(YgH b en a(proj1 Ms)
(YSz s _ _ _ _ _ child a(proj1 Ms)Ev Away Fee Enter)
(_,_) (reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 Ms)Enter)res t Run). }
split;[exact(TransferMessage en t h Ms H A I Cells(Move s en Ms eq_refl eq_refl eq_refl Ps))|].
destruct Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
assert(Member:Ydv Yck4 f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold YD;rewrite(Yyb _ _(proj2 deposit_helpers_checked)f Member vs b ls rt Look en t res(proj1 Ms)Run);exact Ev.
Qed.
Lemma Yj97(TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->
Yj y child 112=Yj x child 112 ->P x ->P y)p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaU r ->live z.
Proof.
refine(YgDq _ p);intros x y hp M H A I Cells;apply(TransferMessage x y hp M H A I).
exact(Cells _(YZP child Fr)).
Qed.
Lemma YgDp p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaU r ->live z.
Proof. apply(Yj97(fun x y hp M H A I _=>Transfer x y hp M H A I)). Qed.
Local Definition caught(p:prog 64):=forall(s t:state 64 F)err,mapped s ->live s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->P t.
Local Lemma caught_decl k sh e q:caught q ->caught(Dec k sh e q).
Proof.
intros Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Run in E;injection E as -> <-.
eapply(Move u);[exact(YP _ _ _ _ Run M)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err M(lift s en M eq_refl eq_refl eq_refl L)Run).
Qed.
Local Lemma caught_seq p q:before_deposit p=true ->caught q ->caught(Seq p q).
Proof.
intros Check Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[res|]u]eqn:Run.
- injection E as -> <-;exact(proj1(YgDp p Check s _ u M L Run eq_refl)).
- exact(Next u t err(YP _ _ _ _ Run M)(YgDp p Check s None u M L Run I)E).
Qed.
Local Lemma caught_read k sh f args q:@Y8A F f ->caught q ->caught(DecCall k sh f args q).
Proof.
intros Read Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Cl;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:B.
rewrite(proj1 M)in Look;pose proof(Read _ _ _ _ Look(set_locals ls(dec_clock s))z o(proj1 M)B)as Same.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Bt & _).
assert(Keep:forall u:state 64 F,Yx u=Yx z ->memaddrs u=memaddrs z ->be u=be z ->live u).
{ intros u H U V;exact(lift s u M(eq_trans H Same)(eq_trans U D)(eq_trans V Bt)L). }
destruct o as[[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool eqn:C in E;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Q in E;injection E as -> <-.
assert(Me:mapped en)by exact(YP _ _ _ _ B M).
eapply(Move u);[exact(YP _ _ _ _ Q Me)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err Me(Keep en eq_refl eq_refl eq_refl)Q).
- injection E as -> -> <-;apply(proj1(Keep(empty_locals z)eq_refl eq_refl eq_refl)).
Qed.
Theorem YcKU:caught body.
Proof.
apply caught_decl,caught_decl,caught_seq;[reflexivity|].
apply caught_seq;[reflexivity|].
apply caught_read;[exact(YbP 5(strlit "words_of")eq_refl)|].
apply caught_seq;[reflexivity|];apply caught_seq;[reflexivity|].
intros s t err M L E;exfalso;exact(YbW1 s t err(proj1 M)E).
Qed.
End Caught.
End Qan3.

Module Qaa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE QOE Qaqx QbXR Qan3 QU QcU QaR QQ QG Qad QJ Qag Qaa QaW Qaf Qao Qbo QaV QT QN Qap Qae QaoO Qab.
Open Scope N_scope.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YehF:=forall site x fin hp len v,
reached(Yh guestFn_create_finish)entry YCF site ->
reached YCF site(Yh guestFn_set_code)x ->
Yo site hp ->Yck2 site x hp ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->lower<=clock fin ->
reg x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->
reg fin /\forall a,watch a ->memory fin a=memory x a.

Theorem YgQH(last:state 64 F)child r:
mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YD entry child ->YG child ->
(forall v,r=Some(panSem.Return v) ->YehF) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->
Yaf r ->lower<=clock last ->reg entry ->reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Owned Room Before Active ChildPlaced Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(P0:P entry)by(exact(conj Init(fun _ _=>eq_refl))).
assert(Heap:forall s,P s ->exists h,Yo s h /\alignment.aligned 3 h /\w2n h<=w2n Yy).
{ intros s((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R & W);split;[exact(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Ye1O P child ChildPlaced Move Heap Transfer entry last ret M Active P0 Run)
as(len & site & done_ & Path & Narg & Small & _ & _ & At & Exec & Close).
apply Close.
destruct(YgQJ site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _
(path_mapped _ _ _ _ M Path)Owned Room Before Narg Small
ltac:(intros x fin hp v Step Code Len Range Ptr Addr Rx Ex;
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Path Step))as T;
rewrite Run,Ex in T;cbn[snd]in T;
exact(Publish ret eq_refl site x fin hp len v Path Step Ptr Addr Code Len Small Range ltac:(lia)Rx Ex))
Exec I(proj1 At))as(R & W).
exact(conj R(fun a K=>eq_trans(W a K)(proj2 At a K))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YcKU P child ChildPlaced Move Heap Transfer entry last err M(conj P0 Active)Run).
Qed.
End Registration.
End Qaa2.

Module Q63.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAo QU QQ QG QT QN Qah Qa2 QOC Qov.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbf9 QbSF QakC QcU QaR Q4M Q6q QaL Qjo Qar QbW QdL Qaq QgW Qcj Qc4 Qeb QdJ Qad QJ Qay QaH Qap QY Qh5 QbM Qae.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YflA:=
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
exists child h account storage,Ya call(strlit "child")child /\YG child /\
YeH call h child account storage /\Ybf call child msg /\
let write:=fun a=>YCM account a \/YCM storage a in
Yh8 watch write /\
(forall hp parts records zones,YcF call hp dir parts records zones ->
forall b len,Yea call hp dir parts records zones b len ->
forall a,YA b len a ->~write a) /\
(forall hp ix,Yo call hp ->
FLOOKUP(globals call)(Yae false)=Some(ValWord(Yv ix)) ->Yay call hp ix ->
forall b len,YV ix b len ->forall a,YA b len a ->~write a).
Theorem YkCF z rv:
mapped call ->YflA ->evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->
reg call ->reg z /\forall a,watch a ->memory z a=memory call a.
Proof.
intros M(Bs & Tx & Msg & ch & h & ac & sk & Ch & Fr & Access & Links & Watch & Directory & Index)Run(Tables & Catalog).
destruct(YaQ YI(Yh guestFn_rollback_child_access)call)as(k & Work).
destruct(YagV call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)
as(_ & Post & _ & Write & hp & old & fresh & Layout & Cold).
split;[split;[exact Post|]|intros a W;apply Write;exact(Watch a W)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Yh5Q call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp old fresh[ac;sk]
M Catalog Layout Cold _ Dom Byte _ _).
- intro key;refine(YbD key _(Ybw key 12)_ _ call z _(proj1 M)Run);vm_compute;reflexivity.
- intros ps rs zs D b len Piece a C;apply Write;exact(Directory hp ps rs zs D b len Piece a C).
- intros ix Name Ready b len S a C;apply Write;exact(Index hp ix(proj1 Layout)Name Ready b len S a C).
Qed.
End Rollback.
End Q63.

Module QBc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql5 Qak Qao QN QT QeL QOL Q69 Qh8 Qbv Qd1 Qbe Qag Qac QaV Qbr QG QQ QJ.
Import QMn Qis Qqw Qa3 Qbg Qab Qaa Qaf.
Import Parameters.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import list.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.

Import Q8J QBT Qln QbU Ql5 Qia QpG QbF QMn Qis Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.

 
Definition parent_watch(parent prev a:word 64):=YMr parent prev a \/exists i,List.In i[8;24;32;40;232;112] /\a=(parent+n2w i)%w.
Definition YKk {F}(fin z:state 64 F)parent prev:=(forall a,parent_watch parent prev a ->memory z a=memory fin a) /\Ybd z.








 
End QBc.

Module QaaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J QBT Qln QbU Ql5 Qia QbF QMn Qis Qa3.

Import QPa QRa QBc Qdc QpG Qnx Qeq.
Open Scope N_scope.

Definition Yhoz:list N:=[8;24;32;40;232;112].
Definition Yfsc(o c:N):bool:=forallb(fun w=>(w+8<=?o) ||(o+8*c<=?w))Yhoz.

 
Fixpoint ev_stores_avoid(se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid se a && ev_stores_avoid se b
|While _ b=>ev_stores_avoid se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid(srem key se)b
|Store dst value=>match Yi5 dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?280) && Yfsc(w2n offset)count
|None=>false
end
end
|_=>true
end.

Local Lemma YiDG {F} p(s:state 64 F)q u se:
ev_stores_avoid se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YDD _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YEb(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YEb(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y6G se s _ key Shape);intros x Apart.
rewrite YgK by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YDD se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma YiDt {F} root(start s:state 64 F)se p:
ev_stores_avoid se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YiDG a u b t se' Ok Exact Edge).
Qed.

Theorem Yjsw {F} root(start s:state 64 F)se dst value offset v:
ev_stores_avoid se root=true ->sok se start ->
lreach root start(Store dst value)s ->
Yi5 dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=280 /\forall i,List.In i Yhoz ->i+8<=w2n offset \/w2n offset+8*LENGTH(flatten v)<=i.
Proof.
intros Check Shape At Offset Value.
destruct(YiDt root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Yaik se' s value v count Exact Value Size).
apply andb_true_iff in Test as(Fit & Av);split;[apply N.leb_le;exact Fit|].
intros i I;unfold Yfsc in Av;pose proof(proj1(forallb_forall _ _)Av i I)as Ai.
apply orb_true_iff in Ai as[A|A];apply N.leb_le in A;[left|right];exact A.
Qed.


Lemma YeuY(ev:word 64)k i ws:YG ev ->k+8*N.of_nat(length ws)<=280 ->i<280 ->
(i+8<=k \/k+8*N.of_nat(length ws)<=i) ->misses_words(ev+n2w i)%w(ev+n2w k)%w ws.
Proof.
intros R;destruct(YsU ev R)as(Hi & Lo);revert k;induction ws as[|w ws IH];intros k Fit Small Out;[exact Logic.I|].
cbn[misses_words length]in *;split.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq;
try(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;lia.
Qed.

Local Opaque evaluate Yi.
Example helpers_watch_checked:forallb(fun f=>
Yeu f && Yme f && ev_stores_avoid(params f)(Ym9 f) &&
checked_frame_control YaBf(arithmetic_reader 5)(Ym9 f) &&
globals_check(strlit "evm_empty")(routine_keeps_global(strlit "evm_empty")3)(Ym9 f))YajA=true.
Proof. vm_compute;reflexivity. Qed.


Lemma Yfin(child prev parent a:word 64):
YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->parent_watch parent prev a ->w2n child+280<=w2n a.
Proof.
intros(Lp & Hp & _)Gc Gp W;change(w2n parent+280<=2965299200)in Hp.
destruct W as[([(off & L & ->)|Hi] & _)|(i & I & ->)].
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);lia.
Qed.

 
Theorem YfYj {F}(fin x z:state 64 F)f args body ls rt r cur child parent prev:
Ydv YajA f=true ->mapped x ->YD x cur ->(cur=child \/cur=parent) ->
YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->
YKk fin x parent prev ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YKk fin z parent prev.
Proof.
intros Pick M Ev Which FrC FrP Gc Gp(W & Em)Enter Run Flow.
apply existsb_exists in Pick as(g & In & Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_watch_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet & Active) & Avoid) & Checked) & EmptyK).
pose proof(YCH x f args body ls rt(proj1 M)Enter)as Name;rewrite <-Name in Avoid,Checked,EmptyK.
destruct(YcG x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv & ->).
set(en:=set_locals ls(dec_clock x))in *.
split.
- intros a A;rewrite <-(W a A);change(memory z a=memory en a).
set(P:=fun u:state 64 F=>memory u a=memory en a).
refine(Y0R body en P(proj1 M)YaBf(arithmetic_reader 5)_ _ body Checked en z _(lr0 _ _)Run Logic.I eq_refl).
+ intros q u name actual p locals sh At Here Read(vs & Args & Look & Tick)t v Body Word.
pose proof(YcV body en q u(proj1 M)At)as Cu;rewrite Cu in Look.
pose proof(YbP 5 name Read vs p locals sh Look(set_locals locals(dec_clock u))t _ Cu Body)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Word).
+ intros q Good u t o At E End Word;destruct q;cbn[YaBf]in Good;try discriminate Good.
destruct(Yi5 e)as[k|]eqn:Off in Good;[|discriminate Good].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & mem & Dst & Val & Write & ->)];[exact Word|].
refine(eq_trans _ Word);refine(YBi _ _ _ _ _ _ _ Write).
pose proof(proj1 active_writer_table)as Closed.
pose proof(Yzm _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
pose proof(proj2(Yam _ _ Closed body en _ _(proj1 M)Keep(Yac _ _ _ _ At)))as G.
rewrite(YafR u e k cur dst Off(eq_trans G Ev)Dst).
destruct(Yjsw body en u(params f)e e0 k val Avoid(QtW.entry_sok x f args body ls rt(proj1 M)Enter)At Off Val)as(Fit & Av).
rewrite LENGTH_length in Fit,Av.
destruct Which as[-> | ->].
* apply(Ybe1 child a(w2n k)(flatten val)FrC Fit);right;exact(Yfin child prev parent a FrP Gc Gp A).
* destruct A as[Obs|(i & I & ->)].
-- apply(Ybe1 parent a(w2n k)(flatten val)FrP Fit);exact(Y8i parent prev a Gp(proj1 Obs)).
-- apply(YeuY parent(w2n k)i(flatten val)FrP Fit);[destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia|exact(Av i I)].
- pose proof(globals_check_sound(strlit "evm_empty")_(Yvk(strlit "evm_empty")3)body EmptyK en z _(proj1 M)Run)as Ge.
destruct Em as(w & Ew);exists w;rewrite Ge;exact Ew.
Qed.
End QaaT.

Module Qacr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Qln QbU Ql5 Qia QbF QMn Qis Qa3.
Import QRa Qdc QpG Qnx Qeq.
Import Qao.

Import QaaT QQv QBc QPa QvJ QBT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YiLu {F}(fin x z:state 64 F)f args body ls rt r parent prev:
YaA7 f=true ->mapped x ->YKk fin x parent prev ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YKk fin z parent prev.
Proof.
intros R M(W & Em)Enter Run Flow.
assert(Release:exists key,Yb8J f key /\key<>strlit "evm_empty" /\Yeu f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[intro E;injection E as E;discriminate E|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[intro E;injection E as E;discriminate E|reflexivity]]. }
destruct Release as(key & Decl & Away & Quiet).
destruct(YcG x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv & ->).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Decl Look)as(mark & -> & Arg & ->).
destruct(Yc5e key(set_locals ls(dec_clock x))z mark rv Arg Run)as(G & Mem).
split.
- intros a A;rewrite Mem;exact(W a A).
- destruct Em as(w & Ew);exists w;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=strlit "evm_empty"))as[E|_];[contradiction|exact Ew].
Qed.

 
Definition finish_rest f:=finish_allow f=true /\Ydv YajA f<>true /\YaA7 f<>true /\f<>strlit "frame_exception".
End Qacr.

Module Qacs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV.

Import Qln QrQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Definition YcZr(ev a:word 64):=forall k,144<=k ->k+8<=232 ->a<>(ev+n2w k)%w.

Lemma Yavv {F} k ve(s t:state 64 F)r(ev a:word 64):evaluate(panLang.Store(Yfl(strlit "ev")k)ve,s)=(r,t) ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->144<=k ->k+8<=232 ->
YG ev ->YcZr ev a ->
(r=Some Error \/r=None) /\memory t a=memory s a /\locals t=locals s /\globals t=globals s /\code t=code s.
Proof.
intros E Ev Vw K1 K2 Fr Ha;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> & dst & v & m & D & V & M & ->)];
[split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(Ydy s _ ev k Ev)in D;injection D as <-.
destruct(Vw v V)as(w & ->).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
refine(YBi _ _ _ _ _ _ _ M);cbn;split;[exact(Ha k K1 K2)|exact Logic.I].
Qed.

 
Theorem Yk8u {F}(s t:state 64 F)(ev rec nv rd cp hp ew:word 64)ret:code s=Yi ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord nv) ->w2n nv+40<dimword 64 ->
Yj s ev 144=panSem.Word rd ->Yj s ev 216=panSem.Word cp ->(w2n cp=0 \/w2n rd+w2n cp<=w2n rec) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->scratchStart<=w2n rec ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YG ev ->w2n rec+104<=w2n ev ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,w2n rec<=w2n a ->YcZr ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Nfit R144 R216 Old Hp Hpl Fl Emp Fr B E a Up Ha.
pose proof(w2n_lt rec)as Rlt.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YKd _ _ _ _ _ E)as[E1|(m & E1 & E2)].
-  
apply YaoU in E1.
destruct(YKd _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(Yavv 144 _ _ _ _ _ a Es Ev(YalI _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yavv 144 _ _ _ _ _ a Es Ev(YalI _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YKd _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(Yavv 152 _ _ _ _ _ a Es2 Ev1(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yavv 152 _ _ _ _ _ a Es2 Ev1(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YKd _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(Yavv 216 _ _ _ _ _ a Es3 Ev2(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yavv 216 _ _ _ _ _ a Es3 Ev2(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(YaoR _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- destruct(Yano _ _ _ _ E1)as(g1 & G1 & [(_ & Ex)|(Z1 & ->)]).
{ exfalso;destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(YaoR _ _ _ _ Ex3)as(_ & N);exact(N eq_refl). }
assert(Nz:w2n nv<>0).
{ intro Z0;assert(Nv:nv=n2w 0)by(rewrite <-(n2w_w2n nv),Z0;reflexivity);subst nv.
cbn[eval]in G1;rewrite Ln in G1;cbn in G1;injection G1 as G1;subst g1;vm_compute in Z1;discriminate Z1. }
destruct(returned_decl _ _ _ _ _ _ _ E2)as(cv & u1 & Ecv & E3 & ->).
pose proof(ev_load _ ev 216 _ cp Ev Ecv R216)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(dv & u2 & Edv & E4 & ->).
assert(Ev1:FLOOKUP(globals(set_var(strlit "cap")(ValWord cp)s))(strlit "ev")=Some(ValWord ev))by exact Ev.
pose proof(ev_load _ ev 144 _ rd Ev1 Edv R144)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "dst")(ValWord rd)(set_var(strlit "cap")(ValWord cp)s))in E4.
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nv))by(unfold x2;rewrite !Ysw by discriminate;exact Ln).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cp))by(unfold x2;rewrite Ysw by discriminate;exact(Yni _ _ _)).
assert(Ld2:FLOOKUP(locals x2)(strlit "dst")=Some(ValWord rd))by exact(Yni _ _ _).
assert(Ev2:FLOOKUP(globals x2)(strlit "ev")=Some(ValWord ev))by exact Ev.
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaB in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:memory w a=memory s a /\code w=Yi /\FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nv) /\exists d,FLOOKUP(locals w)(strlit "dst")=Some(ValWord d) /\w2n d+w2n nv<=w2n rec).
{ destruct(Yano _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);rewrite(cmp_eval _ _ _ _ cp nv Lc2 Ln2)in G2;injection G2 as G2.
- destruct(seq_none _ _ _ _ Et)as(m1 & Eac & Est).
destruct(YaLZ _ _ _ _ _ Eac)as(ba & lsa & rta & va & za & Ena & Eba & ->).
assert(Ar:extra.OPT_MMAP(eval x2)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some[ValWord(nv+n2w 8)%w]).
{ cbn[extra.OPT_MMAP eval];rewrite Ln2;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
destruct(Yauw x2 za _ ba lsa rta(nv+n2w 8)%w va C2 Ena Ar(ex_intro _ hp(conj Hp2 Hpl))Eba)as(pp & -> & Bd).
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(YpR x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(YdK en za(nv+n2w 8)%w(ValWord pp)(C2:code en=Yi)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & _ & _ & _ & _ & Mza & Gza)end.
rewrite wadd in Bd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8 in Bd.
set(m1:=set_var(strlit "dst")(ValWord pp)(set_locals(locals x2)za))in Est.
assert(Lm1:FLOOKUP(locals m1)(strlit "n")=Some(ValWord nv))by(unfold m1;rewrite Ysw by discriminate;exact Ln2).
assert(Ldm:FLOOKUP(locals m1)(strlit "dst")=Some(ValWord pp))by exact(Yni _ _ _).
assert(Evm:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(unfold m1;cbn[globals set_var set_locals];rewrite Gza;exact Ev2).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Est)as(m2 & Es1 & Es2).
destruct(Yavv 144 _ _ _ _ _ a Es1 Evm(YaSA _ _ _ Ldm)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & L2 & G2' & C2').
assert(Evm2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2';exact Evm).
destruct(Yavv 216 _ _ _ _ _ a Es2 Evm2(YaSA _ _ _ ltac:(rewrite L2;exact Lm1))ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & L3 & G3 & C3).
split;[rewrite M3,M2,Mm1;reflexivity|].
split;[rewrite C3,C2';exact Cm1|].
split;[rewrite G3;exact Evm2|].
split;[rewrite L3,L2;exact Lm1|].
exists pp;split;[rewrite L3,L2;exact Ldm|change scratchStart with 2952790016 in *;lia].
- pose proof(YbWj asm.Lower cp nv g2 G2 Z2)as Fq;cbn[asm.word_cmp]in Fq.
assert(Le:w2n nv<=w2n cp).
{ destruct(N.le_gt_cases(w2n nv)(w2n cp))as[L|Lt];[exact L|apply(proj2(WORD_LO cp nv))in Lt;rewrite Lt in Fq;discriminate Fq]. }
split;[reflexivity|split;[exact C2|split;[exact Ev2|split;[exact Ln2|exists rd;split;[exact Ld2|lia]]]]]. }
destruct Inv as(Mw & Cw & Evw & Lnw & d & Ldw & Bdw).
eapply YaB in E6;[|vm_compute;reflexivity];destruct E6 as(w2 & Em & E7).
destruct(call_none _ _ _ _ Em)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Av:YaaK w[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
cbn[eval]in A1,A3;rewrite Ldw in A1;rewrite Lnw in A3;injection A1 as <-;injection A3 as <-.
rewrite Dw in *;split;[lia|split;[lia|right;lia]]. }
pose proof(YdFV w zm _ bm lsm rtm _ a Cw Enm Av Ebm)as Mz.
set(w2:=set_locals(locals w)zm)in E7.
assert(Pk:preserves_key(strlit "ev")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
assert(Evw2:FLOOKUP(globals w2)(strlit "ev")=Some(ValWord ev)).
{ unfold w2;cbn[globals set_locals].
pose proof Enm as(vsm & _ & Lkm & _);rewrite Cw in Lkm.
rewrite(Ybw(strlit "ev")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock w))zm _ Cw Ebm);exact Evw. }
assert(Lnw2:FLOOKUP(locals w2)(strlit "n")=Some(ValWord nv))by(unfold w2;cbn[locals set_locals];exact Lnw).
destruct(YKd _ _ _ _ _ E7)as[Es|(m4 & Es & Er)];
[destruct(Yavv 152 _ _ _ _ _ a Es Evw2(YaSA _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yavv 152 _ _ _ _ _ a Es Evw2(YaSA _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M4 & _).
destruct(YaoR _ _ _ _ Er)as(Mt & _);rewrite Mt,M4;unfold w2;cbn[memory set_locals];rewrite Mz;exact Mw.
Qed.

 
Theorem YdF6 {F}(x z:state 64 F)args p ls rt o(ev rec d src n:word 64):code x=Yi ->
entry_call x(strlit "memcpy")args p ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n n+32<dimword 64 ->w2n d+w2n n<=dimword 64 ->
evaluate(p,set_locals ls(dec_clock x))=(o,z) ->forall a,w2n d+w2n n<=w2n a ->memory z a=memory x a.
Proof.
intros C En A Nb Db Run a Up.
assert(Av:YaaK x args a).
{ intros d' src' n' A';rewrite A in A';injection A' as <- <- <-;split;[exact Nb|split;[exact Db|right;lia]]. }
exact(YgH p(set_locals ls(dec_clock x))a C(YaPp x args p ls rt a C En Av)(p,set_locals ls(dec_clock x))(reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _ C En)o z Run).
Qed.
End Qacs.

Module QabP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QbD QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC.
Import Q4s.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J Qln QbU Ql5 Qia QbF QMn Qis Qa3.
Import QRa Qdc QpG Qnx Qeq.
Import Qao.
Import QaaT QQv QPa QvJ QBT.

Import Qacr QBc Qjt Qgb Qd6 QdS QG7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Example push_empty_checked:globals_check(strlit "evm_empty")(routine_keeps_global(strlit "evm_empty")6)(Yh guestFn_stack_push)=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma Yli2 {F}(fin x z:state 64 F)args body ls rt r cur base sp cap parent prev:
mapped x ->YG cur ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord cur) ->
Yj x cur 8=panSem.Word base ->Yj x cur 16=panSem.Word sp ->Yj x cur 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n sp+32<dimword 64 ->
(forall a,parent_watch parent prev a ->Ylg(w2n base+32*w2n sp)32 a /\a<>(cur+n2w 16)%w) ->
YKk fin x parent prev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YKk fin z parent prev.
Proof.
intros M Fr Ev Base Sp Cap Room Lim Fit Sep(W & Em)Enter Run Flow.
destruct(YB4 x args body ls rt(proj1 M)Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(globals_check_sound _ _(Yvk _ 6)_ push_empty_checked en z _(proj1 M)Run)as Ge.
assert(Ez:Ybd z)by(destruct Em as(w & Ew);exists w;rewrite Ge;exact Ew).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- split;[|exact Ez];intros a A;destruct(Sep a A)as(O & N16);rewrite <-(W a A).
exact(YWG en z cur base cap sp rv M Fr Ev Base Sp Cap Room Lim Fit Width Run a O N16).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YNP en z cur sp cap exn M Fr Ev Sp Cap ltac:(lia)Lim Run)as(_ & _ & Eq).
split;[|exact Ez];intros a A;rewrite <-(W a A);now rewrite(f_equal fst Eq:memory z=memory en).
Qed.
End QabP.

Module QDF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV.
Import Qln QrQ.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qat Qa0 Qik Qdl QbD QjK Qd9 QdP Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla QhF.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QkV Qbt QGT Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC Qgb QjE Qjt.
Import Q4s.
Import QbL Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QdO QaD Qj8 ProtectedGlobal Qas Qbe QaI.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ QeV Qax Qdc Qcr.
Import Qa3 Q44 Q79 Qow Qjq QaP Q43 QyI.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J QbU Ql5 Qia QbF QMn Qis Qa3.
Import QRa Qdc QpG Qnx Qeq.
Import Qao.
Import QaaT QQv QPa QvJ QBT.
Import Qacr Qjt Qgb Qd6 QdS QG7.
Import QT QN QU QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 QaP Qa0 QaJ.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Qln Qrr Q6X.

Import Qacs QBc QUq QacK QabP Qj6 Qom.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Example retdata_empty_checked:preserves_key(strlit "evm_empty")12(strlit "set_retdata")=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YaSG(parent prev a:word 64):YG parent ->w2n prev+104<=w2n parent ->parent_watch parent prev a ->
w2n prev<=w2n a /\YcZr parent a.
Proof.
intros(Lp & Hp & _)Gp W;change(w2n parent+280<=2965299200)in Hp.
destruct W as[([(off & L & ->)|Hi] & _)|(i & I & ->)].
- assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[lia|intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Po,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- split;[lia|intros k K1 K2 E;subst a;rewrite Yq in Hi by(change(dimword 64)with 18446744073709551616;lia);lia].
- assert(Pi:w2n(parent+n2w i)%w=w2n parent+i)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);reflexivity).
split;[rewrite Pi;lia|intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Pi,Yq in E by(change(dimword 64)with 18446744073709551616;lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia].
Qed.

 
Lemma YgVr {F}(fin x z:state 64 F)args body ls rt r parent prev rd cp hp:
mapped x ->YG parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord parent) ->
Yj x parent 144=panSem.Word rd ->Yj x parent 216=panSem.Word cp ->(w2n cp=0 \/w2n rd+w2n cp<=w2n prev) ->
FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->
YKk fin x parent prev ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YKk fin z parent prev.
Proof.
intros M Fr Gp Low Ev R144 R216 Old Hp Hpl(W & (ew & Emp))Enter Run Flow.
pose proof Enter as(vs & _ & Lk & _);rewrite(proj1 M)in Lk.
pose proof(Ybw(strlit "evm_empty")12(strlit "set_retdata")retdata_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(Yb9g x args body ls rt(proj1 M)Enter)as(p & nv & _ & -> & Ln).
set(en:=set_locals ls(dec_clock x))in *.
assert(Ez:Ybd z)by(exists ew;rewrite Ge;exact Emp).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- pose proof(Ya8L en z nv rv M Ln Run)as Lb.
assert(He:heapEnd<=4611686018427387904)by(apply N.leb_le;vm_compute;reflexivity).
assert(Nfit:w2n nv+40<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split;[|exact Ez];intros a A;rewrite <-(W a A).
destruct(YaSG parent prev a Fr Gp A)as(Up & Off).
exact(Yk8u en z parent prev nv rd cp hp ew rv(proj1 M)Ev Ln Nfit R144 R216 Old Hp Hpl Low Emp Fr Gp Run a Up Off).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP _(Yju 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QDF.

Module QoJ.
Import QcB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QFR QA3 Qji QMl QdC QJ Qaf Qaa Qaw Qaj Qau Qbj Qa1 Qcy QbE QiV Qjy Qcz QoX Qky Qep QmV Qup Qoq Qdy QbH QbG QlA Qkc Qok Qac QQ Qab QN QT QaZ Qce QjZ QaQ QaN QCC QY QU Qak QaE Qa5 Qag Qah QEy.
Import alignment.
Import Qah7 Qjm Qap QbA QZ QbF Qae QJq QZz QfO QbK Qu9 QjD QoE Qcl QjZ QMl QkD Qm3.
Import QzZ Qku Qcf Qb8 Qp2 QcW Qky.
Import lemmas.
Import QdX QxF QuE QyZ Qbh QbS QcK.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut Qb3 QqD QpK Qdn Qb6.


Import QiG.
Import QoZ.


Import QhP QhD QhI Qf2.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH Qpu Qgb Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qbq Qa8 Qbl QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QiX QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import Qku QyZ QbQ.
Import QcW QXi Qkw QO4 QEU.
Import QgB.
Import QaC.
Import Q0x Qmc QSA.

Import Q2M QaS.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QNq Q3c Q1i QbF QbP Qb1 QXC QXk Qdd ProtectedGlobal Qa2 Qac.
Import QIe QJm QwF.
Import QXZ Qyr.
Import ffi.
Import QBa QvX.
Import Qrd QwK Qca Qay QaC.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel.
Import Qcc QQ QHG.
Import QJ5 QAA QwQ QdW QeO.
Import Qs9 Qq1.
Import Qcl Qav Qeh Qbl Qaf QG.
Import Qaj.
Import Qce Qbv Qao.
Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import QaF QcW Qhz Qb1 QbF QbK Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QCq Qyr QwF QZf QbA.
Import Q3C Q1j QXO QLw QSA QBm QxN QKd QfB Qad.
Import QqM Q1k Qjz.

Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qma Qeg.
Import Qvk Qpf QT2 QUi.
Import QQ4 QUr QQY Qp2 QzD QAj.
Import QsG Qjp QjL QbS Qq7 Qbh Qeq.
Import QAB Qkc Qbj.
Import QnQ Qia Qgw QpG.
Import QT QN QU Qbp QdE Qit Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import list.
Import alist.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV.
Import Qln QrQ.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qat Qa0 Qik Qdl QbD QjK Qd9 QdP Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla QhF.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QkV Qbt QGT Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC Qgb QjE Qjt.
Import Q4s.
Import QbL Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QdO QaD Qj8 ProtectedGlobal Qas Qbe QaI.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ QeV Qax Qdc Qcr.
Import Qa3 Q44 Q79 Qow Qjq QaP Q43 QyI.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J QbU Ql5 Qia QbF QMn Qis Qa3.
Import QRa Qdc QpG Qnx Qeq.
Import Qao.
Import QaaT QQv QPa QvJ QBT.
Import Qacr Qjt Qgb Qd6 QdS QG7.
Import QT QN QU QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 QaP Qa0 QaJ.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Qln Qrr Q6X.
Import Qacs QBc QUq QacK QabP Qj6 Qom.
Import QXP QdA Qb8 Qp2 QDF Qdd Qcf QuE QxF.
Open Scope N_scope.

 
Lemma Yc1j {F}(s:state 64 F)root stack child rec tail:
nested_frames root stack((child,rec)::tail) ->spill_chain s child rec((child,rec)::tail) ->
parked_banks(memory s)tail=true ->Yj s rec 16<>Word(n2w 0) ->
exists parent prev kind msg rest,tail=(parent,prev)::rest /\Yiq s rec parent prev kind msg /\ kind<>n2w 0 /\
YG child /\w2n rec+104<=w2n child /\
w2n child+280<=w2n prev /\YG parent /\w2n prev+104<=w2n parent /\YaJa(memory s)parent prev rest=true.
Proof.
intros N Chain Park K;inversion Chain as[ev0 rec0 Z|ev0 rec0 parent prev kind msg tail0 Nk Link Up];subst;[contradiction|].
destruct(spill_head s parent prev tail Up)as(rest & ->).
inversion N as[|root0 stack0 parent0 prev0 tail2 child0 rec1 Np Fc Gap Ord];subst.
destruct(YjLI root stack0 parent prev rest Np)as(Fp & Op).
apply andb_true_iff in Park as[P _];exists parent,prev,kind,msg,rest;auto 12.
Qed.

Theorem Yal7 {F}(x:state 64 F)child rec tail root stack fp:
Yaw x child rec ->nested_frames root stack((child,rec)::tail) ->spill_chain x child rec((child,rec)::tail) ->
parked_banks(memory x)tail=true ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
parked_buffers(memory x)fp((child,rec)::tail)=true ->Yj x rec 16<>Word(n2w 0) ->
exists parent prev rest(base sp cap:word 64),tail=(parent,prev)::rest /\
(forall a,parent_watch parent prev a ->YdS(w2n a)(globals x)) /\
FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
memory x rec=Word parent /\Yj x rec 8=panSem.Word prev /\Yj x rec 0=panSem.Word parent /\
YG child /\YG parent /\w2n child+280<=w2n prev /\w2n prev+104<=w2n parent /\scratchStart<=w2n prev /\
Yge x parent /\
Yj x parent 8=panSem.Word base /\Yj x parent 16=panSem.Word sp /\Yj x parent 232=panSem.Word cap /\
w2n sp<w2n cap /\w2n cap<=1024 /\w2n base+32*w2n cap<=w2n parent /\(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) /\
Yab x parent /\w2n fp<=w2n prev /\scratchStart<=w2n rec /\w2n rec+104<=scratchEnd.
Proof.
intros((Act & Cur & Emp & Pl) & Bank & Rec)N Chain Park Fm Buf K.
destruct(Yc1j x root stack child rec tail N Chain Park K)
as(parent & prev & kind & msg & rest & -> & Link & Nk & Fc & Ord & Gap & Fp & Gp & Pk).
assert(Le:w2n child<=w2n parent)by lia.
pose proof(proj1(Ycvg x x child parent prev rest Pl Le Pk(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof Pk as Pk';unfold YaJa in Pk';apply Bool.andb_true_iff in Pk' as[PkS _].
destruct(proj1(Ya99 x parent prev rest)PkS)as[(base & sp & cap & B & S & C & _ & Stop & End)Fit].
unfold Yh3,Ybh in Fit;rewrite S,C in Fit.
pose proof(YdLc x fp child rec parent prev rest Fm Buf)as PB.
destruct Pl as(b0 & s0 & c0 & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & F0 & Lo & Fo & Hi).
rewrite Fm in F0;injection F0 as <-.
destruct Rec as(ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi1 & _).
assert(E1:rec1=rec)by(rewrite Cur in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
pose proof Fc as(FcL & FcH & _).
exists parent,prev,rest,base,sp,cap;split;[reflexivity|].
split.
{ intros a A;pose proof(proj1(YaSG parent prev a Fp Gp A))as Up.
exists fp,top;split;[exact Fm|split;[exact T|lia]]. }
split;[exact Act|split;[exact Cur|]].
split;[exact(proj1 Link)|split;[exact(proj1(proj2 Link))|split;[unfold Yj;rewrite(proj1 WORD_ADD_0);exact(proj1 Link)|]]].
split;[exact Fc|].
split;[exact Fp|split;[exact Gap|split;[exact Gp|split;[lia|]]]].
split;[exact PlP|split;[exact B|split;[exact S|split;[exact C|]]]].
split;[lia|split;[lia|split;[exact Stop|split;[exact End|]]]].
split;[exact PB|split;[lia|split;[exact Rlo|lia]]].
Qed.
End QoJ.

Module QadG.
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


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.

Import QRb Q1S QwM Qqo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YjGY {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->Yge e parent ->
Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
YD u parent /\Yj u parent 16=Yj e parent 16.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(YcQr e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yge ds parent)
by(apply(Ya7i e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yj ds parent 144=panSem.Word rd)by(unfold Yj;rewrite Mem;exact R144).
assert(R216d:Yj ds parent 216=panSem.Word cp)by(unfold Yj;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YesH ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W & K).
split;[exact(YHb _ _ _ K Evds)|unfold Yj;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity].
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(Ye1C ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
split;[exact(YHb _ _ _ K Evds)|unfold Yj;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity].
Qed.

Theorem YihZ {F}(e u:state 64 F)q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Yco sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
YD u parent /\Yj u parent 16=Yj e parent 16.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Ydvq e u q args Site Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Room & (hp & Hp & Hpl) & Hmid).
set(x:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YD x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yge x parent)
by(apply(Ya7i mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:Yqx x parent prev)by exact(YaKq mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Ya3o sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yo x hp)by(unfold Yo;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & y & cargs & body & ls & rt & val & z & Ea & Ey & En & Run & ->)].
- assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YbYT x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W & K).
split;[exact(YHb _ _ _ K Evx)|unfold Yj;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Yc0 _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YP _ _ _ _ Ea Mx)as Ma.
destruct(YdpR a y parent ew(proj1 Ma)(YHb _ _ _ Ka Evx)Fr(YaO0 _ _ _ Ka Empx)Ey)as(Wy & Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(YcG2 y z cargs body ls rt val Cy En Run)as(Mz & Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:Yaky x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YbSR _ _ _ _(YbBl _ _ _ Pa)Wy a0 H0). }
assert(K:YV7 x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YanD _ _ _ Ka Ky k I). }
split;[exact(YHb _ _ _ K Evx)|unfold Yj;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid].
Qed.

Theorem YeUz {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->Yge e parent ->
Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Yco sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
YD u parent /\Yj u parent 16=Yj e parent 16.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(YjGY e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;
exact(YihZ e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End QadG.

Module Qae5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QbD QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC.
Import Q4s.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J Qln QbU Ql5 Qia QbF QMn Qis Qa3.
Import QRa Qdc QpG Qnx Qeq.
Import Qao.
Import QaaT QQv QPa QvJ QBT.
Import Qacr Qjt Qgb Qd6 QG7.

Import QabP QBc QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YkkY {F}(fin x z:state 64 F)args body ls rt r parent prev base sp cap:
mapped x ->YG parent ->w2n prev+104<=w2n parent ->
Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
YD x parent ->Yj x parent 16=Yj fin parent 16 ->
YKk fin x parent prev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YKk fin z parent prev.
Proof.
intros M Fr Gp B0 S0 C0 Room Lim Below Side Act H16 Wk Enter Run Flow.
pose proof Fr as(Lp & Hp & _);change(w2n parent+280<=2965299200)in Hp.
assert(Cell:forall i,List.In i[8;24;32;40;232;112] ->Yj x parent i=Yj fin parent i).
{ intros i I;unfold Yj;exact(proj1 Wk _(or_intror(ex_intro _ i(conj I eq_refl)))). }
assert(Bx:Yj x parent 8=panSem.Word base)by(rewrite(Cell 8)by(cbn;tauto);exact B0).
assert(Cx:Yj x parent 232=panSem.Word cap)by(rewrite(Cell 232)by(cbn;tauto);exact C0).
assert(Sx:Yj x parent 16=panSem.Word sp)by(rewrite H16;exact S0).
refine(Yli2 fin x z args body ls rt r parent base sp cap parent prev M Fr Act Bx Sx Cx Room Lim _ _ Wk Enter Run Flow).
- change(dimword 64)with 18446744073709551616;lia.
- intros a A.
assert(P16:w2n(parent+n2w 16)%w=w2n parent+16)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct A as[([(off & L & ->)|Hi] & _)|(i & I & ->)].
+ assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[unfold Ylg;rewrite Po;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite Po,P16 in E;lia].
+ split;[unfold Ylg;right;lia|intro E;subst a;rewrite P16 in Hi;lia].
+ assert(Pi:w2n(parent+n2w i)%w=w2n parent+i)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);reflexivity).
split;[unfold Ylg;rewrite Pi;right;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite Pi,P16 in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia].
Qed.
End Qae5.

Module Qaev.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV.
Import Qln QrQ.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qat Qa0 Qik Qdl QbD QjK Qd9 QdP Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla QhF.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QkV Qbt QGT Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC Qgb QjE Qjt.
Import Q4s.
Import QbL Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QdO QaD Qj8 ProtectedGlobal Qas Qbe QaI.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ QeV Qax Qdc Qcr.
Import Qa3 Q44 Q79 Qow Qjq QaP Q43 QyI.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J Qia QbF QMn Qis.
Import QRa QpG Qeq.
Import Qao.
Import QaaT QQv QPa QvJ QBT.
Import Qacr Qjt Qgb Qd6 QdS QG7.
Import QT QN QU QoZ QY QaF Qav Qap QaE QaY QQ Qay QaH QfZ Qkr Qa2 QaP QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.

Import QDF Qacs QBc Qzo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YdF4 {F}(x:state 64 F)args p ls rt:code x=Yi ->
QJ.entry_call x(strlit "memcpy")args p ls rt ->exists d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n].
Proof.
intros C(vs & Args & Look & _);rewrite C in Look.
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite D in Look;destruct(_ && _)%bool eqn:A in Look;[|discriminate Look].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|p1 v1 ps1 vs1 E1 T1];subst.
inversion T1 as[|p2 v2 ps2 vs2 E2 T2];subst.
inversion T2 as[|p3 v3 ps3 vs3 E3 T3];subst.
inversion T3;subst.
destruct(Ya0a v1(eq_sym E1))as(d & ->);destruct(Ya0a v2(eq_sym E2))as(src & ->);destruct(Ya0a v3(eq_sym E3))as(n & ->).
exists d,src,n;exact Args.
Qed.

Example memcpy_empty_checked:preserves_key(strlit "evm_empty")12(strlit "memcpy")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YjEs {F}(fin x z:state 64 F)args body ls rt r parent prev:
mapped x ->YG parent ->w2n prev+104<=w2n parent ->
(forall d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n d+w2n n<=w2n prev /\w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64) ->
YKk fin x parent prev ->QJ.entry_call x(strlit "memcpy")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YKk fin z parent prev.
Proof.
intros M Fr Gp Site(W & (ew & Emp))Enter Run Flow.
pose proof Enter as(vs & _ & Lk & _);rewrite(proj1 M)in Lk.
pose proof(Ybw(strlit "evm_empty")12(strlit "memcpy")memcpy_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(YdF4 x args body ls rt(proj1 M)Enter)as(d & src & n & Av).
destruct(Site d src n Av)as(B & Nb & Db).
split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite <-(W a A).
apply(YdF6 x z args body ls rt r prev prev d src n(proj1 M)Enter Av Nb Db Run a).
pose proof(proj1(YaSG parent prev a Fr Gp A))as Up;lia.
Qed.
End Qaev.

Module Qaew.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QOn QP1 Qow QuS QU QoZ QaE QZ Qap Qbq QY Qa3 QadS QJ QQ QT QN Qao Qaa Qab QbA QcK QcZ Qqk QwA Qah ProtectedGlobal Qce.
Import QaL.

Import QYc QIK QbQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Ydvg {F}(en u:state 64 F)q args(rec parent prev fp:word 64):
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
memory en rec=panSem.Word parent ->YG parent ->
let base:=Y8(memory en)parent 24 in
let off:=Y8(memory en)rec 72 in
let size:=Y8(memory en)rec 80 in
(0<w2n size ->scratchStart<=w2n base /\ w2n base+w2n off<dimword 64) ->
holds(suspended_output parent rec)(memory en) ->Yab en parent ->
FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->w2n prev+104<=w2n parent ->
(forall ds arm s len,lreach(Yh guestFn_finish_child)en YdO ds ->
memory ds=memory en ->YD ds parent ->
(arm=Yji \/ arm=YkE) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)en YrJ s ->
eval s(Ykx 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->
Yj s parent 24=Yj ds parent 24) ->
lreach(Yh guestFn_finish_child)en q u ->YJ q(strlit "memcpy")args ->
forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n d+w2n n<=w2n prev /\w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64.
Proof.
intros M Cur Parent Fr base off size Fits Sus Buf Fpe FpP Gp Keep Site Here d src n Av.
destruct(Yetv en u q args Site Here)
as(ds & arm & s & Dispatch & Mem & Active & Which & Run & Scope & Copy).
assert(Word:Yj en rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(YdO6 en s rec off size Cur(Ybo _ _ _) (Ybo _ _ _)Scope)as(Off & Size).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Scope))as Ms.
destruct(Yeh2 s u q args size(proj1 Ms)Size Copy Here d src n Av)as(len & Len & Min & Pos & Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:YD s parent).
{ assert(K:keeps_key(strlit "ev")Yme arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(arm,ds)
(YcV _ _ _ _(proj1 M)Dispatch)K None s Run);exact Ev. }
assert(Cell:Yj s parent 24=panSem.Word base).
{ rewrite Same;unfold Yj;rewrite Mem;apply(Ybo en parent 24). }
pose proof(YeC s parent 24 base Es(Yca s parent 24 Ms Fr ltac:(lia)eq_refl)Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low & Fit).
destruct Sus as(_ & _ & [Z|Win]);[exfalso;unfold size in Sz;rewrite Z in Sz;cbn in Sz;lia|].
unfold Yab in Buf;cbv zeta in Buf;destruct Buf as(fp' & Fp' & Lo & Lc & Bc).
rewrite Fpe in Fp';injection Fp' as <-.
assert(Dw:w2n(base+off)%w=w2n base+w2n off)by(rewrite <-(n2w_w2n off)at 1;rewrite(Yq base(w2n off)Fit);reflexivity).
change(w2n(Y8(memory en)rec 72)+w2n(Y8(memory en)rec 80)<=w2n(Y8(memory en)parent 32))in Win.
assert(Nl:w2n n<=w2n size)by(rewrite Min;apply N.le_min_l).
pose proof(w2n_lt fp)as Fl;pose proof(w2n_lt prev)as Pl.
rewrite Dw;change(dimword 64)with 18446744073709551616 in *.
unfold base,off,size in *.
pose proof Fr as(_ & Hp & _);change(w2n parent+280<=2965299200)in Hp.
repeat split;lia.
Qed.
End Qaew.

Module QaeN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbA QaY Qav QcJ Qow Qm5 QuS Qqk QwA Qyl QBk Qaij Qaqi QKb QTh Q8r QUq Qln Qcf Qet QYE QYk Qar Qcd Qjo QoZ.
Import QT7 QahF QR5.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import list.
Import alist.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV.
Import Qln QrQ.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qat Qa0 Qik Qdl QbD QjK Qd9 QdP Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla QhF.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QkV Qbt QGT Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC Qgb QjE Qjt.
Import Q4s.
Import QbL Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QdO QaD Qj8 ProtectedGlobal Qas Qbe QaI.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ QeV Qax Qdc Qcr.
Import Qa3 Q44 Q79 Qow Qjq QaP Q43 QyI.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J QbU Ql5 Qia QbF QMn Qis Qa3.
Import QRa Qdc QpG Qnx Qeq.
Import Qao.
Import QaaT QQv QPa QvJ QBT.
Import Qacr Qjt Qgb Qd6 QdS QG7.
Import QT QN QU QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 QaP Qa0 QaJ.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Qln Qrr Q6X.
Import Qacs QUq QacK QabP Qj6 Qom.

Import QwM QDF QBc QcK Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YcmM {F}(ds a c:state 64 F)(parent prev hp ew:word 64):
mapped ds ->YD ds parent ->YG parent ->Yqx ds parent prev ->
Yo ds hp ->FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent ->evaluate(Ynh,a)=(None,c) ->
mapped c /\YD c parent /\Yqx c parent prev /\Yo c hp /\FLOOKUP(globals c)(strlit "evm_empty")=Some(ValWord ew).
Proof.
intros M Ev Fr Room Hp Emp Roll Pa Acc.
pose proof(YP _ _ _ _ Roll M)as Ma;pose proof(YP _ _ _ _ Acc Ma)as Mc.
pose proof(pre_keys Yht _ _ _(proj1 M)ltac:(cbn;tauto)Roll)as Ka.
pose proof(pre_keys Ynh _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(Yba5 a c parent None(proj1 Ma)(YHb _ _ _ Ka Ev)Fr Acc)as Pc.
pose proof(Ydu6 _ _ _ _ Pa Pc)as Pac.
split;[exact Mc|split;[exact(YHb _ _ _(YanD _ _ _ Ka Kc)Ev)|split;[exact(YbOM _ _ _ _ Pac Room)|split]]].
- unfold Yo;rewrite(Yavy Ynh _ _ _(proj1 Ma)(or_intror eq_refl)Acc),(Yavy Yht _ _ _(proj1 M)(or_introl eq_refl)Roll);exact Hp.
- exact(YaO0 _ _ _(YanD _ _ _ Ka Kc)Emp).
Qed.

 
Lemma Ye1a {F}(fin x z:state 64 F)args body ls rt r parent prev hp:
mapped x ->YG parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord parent) ->Yqx x parent prev ->
Yo x hp ->w2n hp<=scratchStart ->
YKk fin x parent prev ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YKk fin z parent prev.
Proof.
intros M Fr Gp Low Ev Room Hp Hpl Wk Enter Run Flow.
destruct Room as[Z|(rd & cp & A & B & C)].
- exact(YgVr fin x z args body ls rt r parent prev(Y8(memory x)parent 144)(n2w 0)hp M Fr Gp Low Ev(Ybo _ _ _)Z(or_introl eq_refl)Hp Hpl Wk Enter Run Flow).
- exact(YgVr fin x z args body ls rt r parent prev rd cp hp M Fr Gp Low Ev A B(or_intror C)Hp Hpl Wk Enter Run Flow).
Qed.
End QaeN.

Module Qaex.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV.
Import Qln QrQ.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qat Qa0 Qik Qdl QbD QjK Qd9 QdP Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla QhF.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QkV Qbt QGT Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC Qgb QjE Qjt.
Import Q4s.
Import QbL Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QdO QaD Qj8 ProtectedGlobal Qas Qbe QaI.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ QeV Qax Qdc Qcr.
Import Qa3 Q44 Q79 Qow Qjq QaP Q43 QyI.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J QbU Ql5 Qia QbF QMn Qis Qa3.
Import QRa Qdc QpG Qnx Qeq.
Import Qao.
Import QQv QPa QvJ QBT.
Import Qacr Qjt Qgb Qd6 QdS QG7.
Import QT QN QU QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 QaP Qa0 QaJ.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Qln Qrr Q6X.
Import QUq QabP Qj6.

Import QDF Qacs QaaT QBc QacK Qom.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yk8w {F}(s t:state 64 F)(ev ew:word 64)ret:code s=Yi ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YG ev ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,YcZr ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Emp Fr E a Ha.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YKd _ _ _ _ _ E)as[E1|(m & E1 & E2)].
- apply YaoU in E1.
destruct(YKd _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(Yavv 144 _ _ _ _ _ a Es Ev(YalI _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yavv 144 _ _ _ _ _ a Es Ev(YalI _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YKd _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(Yavv 152 _ _ _ _ _ a Es2 Ev1(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yavv 152 _ _ _ _ _ a Es2 Ev1(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YKd _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(Yavv 216 _ _ _ _ _ a Es3 Ev2(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yavv 216 _ _ _ _ _ a Es3 Ev2(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(YaoR _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- exfalso;destruct(Yano _ _ _ _ E1)as(g1 & G1 & [(_ & Ex)|(Z & _)]).
+ destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(YaoR _ _ _ _ Ex3)as(_ & N);exact(N eq_refl).
+ cbn[eval]in G1;rewrite Ln in G1;vm_compute in G1;injection G1 as <-;vm_compute in Z;discriminate Z.
Qed.

 
Lemma YgVs {F}(fin x z:state 64 F)body ls rt r cur child parent prev:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord cur) ->(cur=child \/cur=parent) ->
YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->
YKk fin x parent prev ->
QJ.entry_call x(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YKk fin z parent prev.
Proof.
intros M Ev Which FrC FrP Gc Gp(W & (ew & Emp))Enter Run Flow.
pose proof Enter as(vs & _ & Lk & _);rewrite(proj1 M)in Lk.
pose proof(Ybw(strlit "evm_empty")12(strlit "set_retdata")retdata_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(Yb9g x _ body ls rt(proj1 M)Enter)as(p & nv & Am & -> & Ln).
assert(Nv:nv=n2w 0).
{ cbn in Am;destruct(FLOOKUP(locals x)(strlit "empty"))as[h|];cbn in Am;[injection Am as _ Nv;exact(eq_sym Nv)|discriminate Am]. }
subst nv;set(en:=set_locals ls(dec_clock x))in *.
assert(Ez:Ybd z)by(exists ew;rewrite Ge;exact Emp).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exact Ez];intros a A;rewrite <-(W a A).
assert(Off:YcZr cur a).
{ destruct Which as[-> | ->].
- pose proof(Yfin child prev parent a FrP Gc Gp A)as Hi.
pose proof FrC as(Lc & Hc & _);change(w2n child+280<=2965299200)in Hc.
intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(YaSG parent prev a FrP Gp A)). }
assert(Frc:YG cur)by(destruct Which as[-> | ->];assumption).
exact(Yk8w en z cur ew rv(proj1 M)Ev Ln Emp Frc Run a Off).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP _(Yju 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End Qaex.

Module QacM.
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
Import QOn QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS QwA Qm5 QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet.
Import QS7 QaY QwM QmL Qac.


Import QadF QRb Q1S Qyl Qqk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YbrE {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "rollback_child_access")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(Yh guestFn_finish_child)e YdO ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
u=ds /\q=Yht.
Proof.
intros R Here.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(YXH _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(YXH _ _ _ _ SetEv)as(Mev & Lev).
pose proof(Ylc(strlit "kind")Yco eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(YcBI sn mid gwz Test Message Create)as Same end.
destruct(Yaf4 _ _ _ _ SetRec)as(_ & Krec).
destruct(Yaf4 _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Ya0G _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Ya0H e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
+ destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->);split;[reflexivity|rewrite Eq;reflexivity].
+ destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.

Lemma YbY5 {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "rollback_child_access")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
exists sn mid ds v,lreach(Yh guestFn_finish_child)e Yco sn /\Yl sn=Yl e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Yco,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e YdO ds /\memory ds=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
u=set_var(strlit "empty")v ds /\q=Yht.
Proof.
intros R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Ybd7 e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.
destruct(YXH _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(YXH _ _ _ _ SetEv)as(Mev & Lev).
destruct(Yaf4 _ _ _ _ SetRec)as(_ & Krec).
destruct(Yaf4 _ _ _ _ SetEv)as(_ & Kev).
pose proof(Ylc(strlit "parent")Yco eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
lazymatch type of P with lreach _ _ _ ?d=>
assert(Front:lreach(Yh guestFn_finish_child)e Yco sn /\Yl sn=Yl e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Yco,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e YdO d /\memory d=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8);
adv Pb Rb Here;
lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;
refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]
end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Ya0G _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Ya0H e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->);split;[reflexivity|rewrite Eq;reflexivity].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
End QacM.

Module QaeO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV.
Import Qln QrQ.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qat Qa0 Qik Qdl QbD QjK Qd9 QdP Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla QhF.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QkV Qbt QGT Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC Qgb QjE Qjt.
Import Q4s.
Import QbL Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QdO QaD Qj8 ProtectedGlobal Qas Qbe QaI.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ QeV Qax Qdc Qcr.
Import Qa3 Q44 Q79 Qow Qjq QaP Q43 QyI.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E Qd7.
Import Q9T Q7a.
Import Q8J QbU Ql5 Qia QMn Qis.
Import QRa Qdc QpG Qnx Qeq.

Import QPa QvJ QBT.
Import Qacr Qjt Qgb QdS QG7.
Import Qam Qee Qbc QfZ.
Import Q9c Qn9 Qk9 QG9 QcZ QsO.
Import Q7k Qzz QacY QyE.
Import Qabd.

Import Qln Qrr Q6X.
Import QUq QabP Qj6.
Import QDF Qacs QacK.
Import QOn QwM QRb QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS QwA Qm5 Qyl QBk Qao Qd6 QbF Qoj Qaa QcJ Qet.
Import QS7 QgW Q9y QC3 QTh QKb.
Import Qr1 QuB.
Import QG Qab Qbtv Qa0 Q4V Qa5i QbFW QbNo QWX.
Import Qad Qfi QaY Q9h.
Import QbR4 Qcd QeE QbR5 QbNr Qjo Qar Qbf Qe0 QaZz QmG.
Import Qb2a QzM QaG Qaq Qa4 Qc9 QcV QAR.
Import Qcf QdX.
Import Qac QfX Qgn.
Import QmM Qex.
Import QMS.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Import Qagc QaIe Qbjk QbkY Qapk.
Import QLr QbfA QaAL Qavi.
Import QayJ.
Import QayK QbkZ.
Import Q80 QbWN QatI.
Import Qb19 Qbeb QoZ QbA QdG.
Import Qcr3.
Import QcEU Qa2 Qah Qqk.
Import Qnr.
Import Qm4 Ql3 QaE.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Import Qaw Qae.
Import Qdw.
Import QqB Qjm QVC.
Import QeO.

Import Qaex QaaT QBc QmL Q6q Qaij QAo QbL Qom QaL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Example rollback_empty_checked:preserves_key(strlit "evm_empty")12(strlit "rollback_child_access")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YgYe {F}(fin x z:state 64 F)args body ls rt r child parent prev:
mapped x ->YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->
extra.OPT_MMAP(eval x)args=Some[ValWord child] ->Ypb x child ->
YKk fin x parent prev ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YKk fin z parent prev.
Proof.
intros M FrC FrP Gc Gp Args Ready(W & (ew & Emp))Enter Run Flow.
pose proof Enter as(vs & A0 & Lk & _);rewrite(proj1 M)in Lk.
pose proof(Ybw(strlit "evm_empty")12(strlit "rollback_child_access")rollback_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & ->).
rewrite A0 in Args;injection Args as Hm;subst m.
set(en:=set_locals ls(dec_clock x))in *.
assert(Ch:Ya en(strlit "child")child)by exact Lm.
pose proof(Y6w x en child eq_refl eq_refl eq_refl Ready)as Ready'.
pose proof(proj1(proj2 FrC))as HiC;change(w2n child+280<=2965299200)in HiC.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite <-(W a A).
pose proof(Yfin child prev parent a FrP Gc Gp A)as Hi.
destruct Ready' as[(A1 & A2)|(hp & ac & st & (Ac & St & A20 & S52 & AR & SR & Away & _) & Floor)].
+ destruct(YddJ en z child rv M Ch A1 A2 Run)as(_ & Mem);exact(Mem a).
+ destruct(YaQ YI(Yh guestFn_rollback_child_access)en)as(k & Wk).
destruct(Ycwl en z child hp ac st rv k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)
Ac St A20 S52 AR SR Away Run Wk)as(_ & _ & _ & Wr).
apply Wr;intros[I|I].
* pose proof(Yay8 en hp ac AR a I);lia.
* pose proof(Yay8 en hp st SR a I);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP _(Yju 4)(Yh guestFn_rollback_child_access)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QaeO.

Module Qabj.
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
Import QOn QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS QwA QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet.
Import QS7 QaY QwM QmL Qac.


Import Qm5 QadF QRb Q1S Qyl Qqk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YaHe {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "incorporate_child_on_success")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(Yh guestFn_finish_child)e YdO ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
u=ds /\q=Yc0.
Proof.
intros R Here.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(YXH _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(YXH _ _ _ _ SetEv)as(Mev & Lev).
pose proof(Ylc(strlit "kind")Yco eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(YcBI sn mid gwz Test Message Create)as Same end.
destruct(Yaf4 _ _ _ _ SetRec)as(_ & Krec).
destruct(Yaf4 _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Ya0G _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Ya0H e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
+ destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
+ destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->);split;[reflexivity|rewrite Eq;reflexivity].
Qed.

Lemma YaNT {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "incorporate_child_on_success")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
exists sn mid ds v,lreach(Yh guestFn_finish_child)e Yco sn /\Yl sn=Yl e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Yco,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e YdO ds /\memory ds=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
u=set_var(strlit "empty")v ds /\q=Yc0.
Proof.
intros R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Ybd7 e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.
destruct(YXH _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(YXH _ _ _ _ SetEv)as(Mev & Lev).
destruct(Yaf4 _ _ _ _ SetRec)as(_ & Krec).
destruct(Yaf4 _ _ _ _ SetEv)as(_ & Kev).
pose proof(Ylc(strlit "parent")Yco eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
lazymatch type of P with lreach _ _ _ ?d=>
assert(Front:lreach(Yh guestFn_finish_child)e Yco sn /\Yl sn=Yl e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Yco,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e YdO d /\memory d=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8);
adv Pb Rb Here;
lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;
refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]
end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Ya0G _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Ya0H e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->);split;[reflexivity|rewrite Eq;reflexivity].
Qed.
End Qabj.

Module QaoF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev QfL.
Import Qbd Qam QWI QKr Qbe Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc Ql2 QPs QxW QeE.
Import Qg6.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Import QaZQ QdN Qbf QdO.
Import Qbo Qm4 QaE.
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Import Q8r Qae.
Import QKd Qaf4 QfB QLD Qqq.
Import QxN Qbb8 Qkr Qbv Qdf Qbr QCx Qag QaV QtS Qj6 Qpp QbmP Qah Qce ProtectedGlobal Qaa.
Import Qak Qay QXO Q9B QoZ QjT Qa0R Q15 Q21 QaB Qav Qnr.
Import QbJD QIe Qyr Qxo.
Import SourceSemantics Parameters.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY.
Import QcZ Qbh QgS QaF.
Import QbRA QbRB QJ Qaa.
Import Qap QZ Qdr QaL Qbjo QKb.
Import Qbrl QchV.
Import Qnr Qab QyE Qbq QaSl QbmP ProtectedGlobal Qah Qce QaE QAo Qqk Qm5 QbF.
Import Qad Qae Q9B QxN.
Import QXO.

Import QP2 QbaU QaiR.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition union_site:=match Ywg with panLang.Seq _(panLang.Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:
evaluate(panLang.Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.

 
Theorem YgxN {F}(start s t:state 64 F)parent hp rv(P:footprint):
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->
(forall a,P a ->a<>(parent+n2w 96)%w) ->Yuh start P ->
reached Yc0 start YSV s ->Yiy s parent P ->
evaluate(YSV,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Hi Band Pub Away Union At Own Run.
destruct(Yacx _ _ _ _ _ _ _ _ _ At Run)as(v1 & u1 & _ & A1 & B1 & Mt).
destruct(Yacx _ _ _ _ _ _ _ _ _ A1 B1)as(v2 & u2 & _ & A2 & B2 & M1).
destruct(Yacx _ _ _ _ _ _ _ _ _ A2 B2)as(v3 & u3 & _ & A3 & B3 & M2).
destruct(Yacx _ _ _ _ _ _ _ _ _ A3 B3)as(v4 & u4 & _ & A4 & B4 & M3).
lazymatch type of B4 with evaluate(_,?st)=_ =>set(entry:=st)in * end.
change(evaluate(Seq Yrt Ywg,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Yc0 start(Seq Yrt Ywg)entry)in A4.
destruct(Ydl Yrt Ywg _ _ _ ltac:(intros a b v E;exact(YfQ Yrt eq_refl a b _ E))B4)as(mid & Loop & Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
destruct(YbOx start entry mid parent hp P M Fr Ev Hp Hi Band Pub ALoop Own Loop)as(_ & Keep).
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcM _ _ _ _ _ _ Tail)as(b & Store & Next).
assert(Check:keeps_key(strlit "ev")Yme Yc0=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(Ya0E _ _ _ _ _ _(Ydy mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaB union_site(panLang.Return(panLang.Const(n2w 0)))_ _ _ eq_refl Next)as(z & Call & End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply YoG in End;subst u4.
destruct(YaQ YI union_site b)as(j & W).
destruct(YBG _ _ _ _ _ Call W)as(vs & fn & ls & sh & val & fin & k & Args & Look & Body & _ & -> & _).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with panLang.Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YN _ _(proj1 M)_ _ AU)Enter)as(-> & dst & src & D & S).
set(en:=set_locals ls(dec_clock b))in *.
assert(AUbody:reached Yc0 start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Words:forall a,P a ->memory fin a=memory en a).
{ destruct(Union en dst src AUbody D S)as[Empty|[Sets|[(ceiling & Record & Small & Region)|(okeys & onodes & oord & ocap & size & stride & Ready & Inside)]]].
- rewrite(YfTj en fin src val S Empty Body);auto.
- exact(Yfgz en fin dst val P(path_mapped _ _ _ _ M AUbody)D Sets Body).
- exact(Yg8z en fin src dst ceiling val P(path_mapped _ _ _ _ M AUbody)Record Small S D Region Body).
- intros a Pa;destruct(Inside a Pa)as(High & Ap).
destruct(YenC en fin dst okeys onodes oord ocap size stride val(path_mapped _ _ _ _ M AUbody)D Ready Body)as(_ & _ & Keep').
exact(Keep' a High Ap). }
intros a Read;rewrite Mt,M1,M2,M3;change(memory fin a=memory s a);rewrite(Words a Read);change(memory b a=memory s a);rewrite Cell by exact(Away a Read);exact(Keep a Read).
Qed.

Theorem YcCX {F}(s en z:state 64 F)parent child hp rv(P:footprint):
mapped s ->reached Yc0 s(Yh guestFn_incorporate_child_on_success)en ->
YG parent ->w2n child+280<=w2n parent ->YD s parent ->YD en parent ->Ya en(strlit "child")child ->
Yo s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->YzZ parent a /\a<>(parent+n2w 96)%w) ->
Yiy en parent P ->Yuh s P ->
evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory en a.
Proof.
intros M Visit Fr Gap Ev Evc Ch Hp Hi Band Pub Away Own Union Call.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:Yali parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yfb0 en z parent child rv(proj1 Me)Evc Ch Sep)as(u & last & Cut & Back & Cu & Credit & At & Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Yca en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(YbxB en u parent P Fr Prefix Own)as Owned.
pose proof(YgxN s u last parent hp rv P M Fr Ev Hp Hi Band Pub(fun a I=>proj2(Away a I))Union(Yn _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
intros a A;rewrite Back,(Keep a A),(Prefix a(proj1(Away a A)));reflexivity.
Qed.
End QaoF.

Module Qabk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev QfL.
Import Qbd Qam QWI QKr Qbe Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc Ql2 QPs QxW QeE.
Import Qg6.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Import QaZQ QdN Qbf QdO.
Import Qbo Qm4 QaE.
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Import Q8r Qae.
Import QKd Qaf4 QfB QLD Qqq.
Import QxN Qbb8 Qkr Qbv Qdf Qbr QCx Qag QaV QtS Qj6 Qpp QbmP Qah Qce ProtectedGlobal Qaa.
Import Qak Qay QXO Q9B QoZ QjT Qa0R Q15 Q21 QaB Qav Qnr.
Import QbJD QIe Qyr Qxo.
Import SourceSemantics Parameters.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qb6.
Import Qfb.
Import QaJ.
Import QiG.
Import QoZ.

Import Qhz.

Import Qbh QgS QaF.
Import QbRA QbRB.
Import Qdr Qbjo QKb.
Import Qbrl QchV.
Import Qnr QyE QaSl QbmP Qce QAo Qqk Qm5.
Import Q9B QxN.
Import QXO.
Import QP2 QbaU QaiR.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import list.
Import alist.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV.
Import Qln QrQ.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import panSem.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qat Qa0 Qik Qdl QbD QjK Qd9 QdP Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla QhF.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QkV Qbt QGT Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC Qgb QjE Qjt.
Import Q4s.
Import QbL Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QdO QaD Qj8 ProtectedGlobal Qas Qbe QaI.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ QeV Qax Qdc Qcr.
Import Qa3 Q44 Q79 Qow Qjq QaP Q43 QyI.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E Qd7.
Import Q9T Q7a.
Import Q8J QbU Ql5 Qia QMn Qis.
Import QRa Qdc QpG Qnx Qeq.

Import QPa QvJ QBT.
Import Qacr Qjt Qgb QdS QG7.
Import Qam Qee Qbc QfZ.
Import Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qzz QacY QyE.
Import Qabd.

Import Qln Qrr Q6X.
Import QUq QabP Qj6.
Import Qacs QacK.
Import QOn QwM QRb QQv Qa3 QCz Qd9 QDK QdP Qjq QuS QwA Qyl QBk Qao Qd6 QbF Qoj Qaa QcJ Qet.
Import QS7 QgW Q9y QC3 QTh.
Import Qr1 QuB.
Import QG Qab Qbtv Qa0 Q4V Qa5i QbFW QbNo QWX.
Import Qad Qfi QaY Q9h.
Import QbR4 Qcd QeE QbR5 QbNr Qjo Qar Qbf Qe0 QaZz QmG.
Import Qb2a QzM QaG Qaq Qa4 Qc9 QcV QAR.
Import Qcf QdX.
Import Qac QfX Qgn.
Import QmM Qex.
Import QMS.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl Qb3 Qa5 Qay QaH.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Import Qagc QaIe Qbjk QbkY Qapk.
Import QLr QbfA QaAL Qavi.
Import QayJ.
Import QayK QbkZ.
Import Q80 QbWN QatI.
Import Qb19 Qbeb QoZ QbA QdG.
Import Qcr3.
Import QcEU Qa2 Qah Qqk.
Import Qnr.
Import Qm4 Ql3 QaE.
Import QT QN QU QaX Qak Qat Qav QbD QdQ Qdr QgZ QcE Qbp.
Import Qrm.
Import QnN.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qa7.
Import QAz QeT Qvj.
Import MessageFields QaC.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Import Qae.
Import Qdw.
Import QqB Qjm QVC.
Import QeO.
Import Qaex QmL Q6q Qaij QAo QaL.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import Qap.
Import QcW.
Import Qow QcZ.

Import QaoF QaeO QDF QBc QaaT QKb Qm5 QxN QP2 QbL Qom.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yym(parent prev a:word 64):=parent_watch parent prev a \/a=(parent+n2w 88)%w.

Lemma YezA(parent prev a:word 64):YG parent ->w2n prev+104<=w2n parent ->Yym parent prev a ->
YzZ parent a /\a<>(parent+n2w 96)%w.
Proof.
intros(Lp & Hp & _)Gp W;change(w2n parent+280<=2965299200)in Hp.
assert(Pj:forall j,j<=280 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct W as[[([(off & L & ->)|Hi] & _)|(i & I & ->)]| ->].
- assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite Po in E;
[rewrite Pj in E by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia|rewrite Pj in E by lia;lia].
- split;[intros j J E|intro E];subst a;[rewrite Pj in Hi by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia|rewrite Pj in Hi by lia;lia].
- split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite !Pj in E by(try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);
try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia.
- split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite !Pj in E by(try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);lia);
try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);lia.
Qed.

Example incorp_empty_checked:preserves_key(strlit "evm_empty")12(strlit "incorporate_child_on_success")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma Yf8O {F}(fin x z:state 64 F)args body ls rt r child parent prev hp:
mapped x ->YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
YD x parent ->Yo x hp ->w2n hp<=w2n Yy ->extra.OPT_MMAP(eval x)args=Some[ValWord child] ->
reached Yc0 x(Yh guestFn_incorporate_child_on_success)(set_locals ls(dec_clock x)) ->
Yiy(set_locals ls(dec_clock x))parent(Yym parent prev) ->Yuh x(Yym parent prev) ->
YKk fin x parent prev ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YKk fin z parent prev.
Proof.
intros M FrC FrP Gc Gp Low Act Hp Hl Args Reach Own Union(W & (ew & Emp))Enter Run Flow.
pose proof Enter as(vs & A0 & Lk & _);rewrite(proj1 M)in Lk.
pose proof(Ybw(strlit "evm_empty")12(strlit "incorporate_child_on_success")incorp_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & ->).
rewrite A0 in Args;injection Args as Hm;subst m.
set(en:=set_locals ls(dec_clock x))in *.
assert(Ch:Ya en(strlit "child")child)by exact Lm.
pose proof FrP as(Lp & _ & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite <-(W a A).
refine(YcCX x en z parent child hp rv(Yym parent prev)M Reach FrP ltac:(lia)Act Act Ch Hp Hl _(or_intror eq_refl)
(fun b B=>YezA parent prev b FrP Gp B)Own Union Run a(or_introl A)).
intros b[B| ->];right;[pose proof(proj1(YaSG parent prev b FrP Gp B));lia|].
rewrite Yq by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in *;change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP _(Yju 8)(Yh guestFn_incorporate_child_on_success)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End Qabk.

Module Qae6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql5 Qak Qao QN QT QeL QOL Q69 Qh8 Qbv Qd1 Qbe Qag Qac QaV Qbr QG QQ QJ.
Import Qqw Qbg Qab Qaa Qaf.

Import Qro Q8J QMn QmL QxC Qis Qa3.
Open Scope N_scope.

 
Definition Ya97 f:=finish_allow f && negb(bool_decide(f=strlit "state_restore")) && negb(bool_decide(f=strlit "create_finish")).
Definition Yfb7 p:=Ycm2 YaRh p && negb(YZD(strlit "create_finish")p).
Example suffix_checked:YeM Yfb7(YDL Ya97)YKA=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section SuffixEffects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yl y=Yl x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->
Yha root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
ProofBatch0063.Qis.YvX root start P h ->ProofBatch0063.Qis.YvX root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before;injection E as <- <-;match goal with |-P ?z=>exact(framed u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply lrs;[exact At|exact(l_handler None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(framed u z eq_refl Before)end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with |-P ?z=>exact(framed u z eq_refl Before)end.
Qed.

Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0063.Qis.YvX root start P(Assign Global k e).
Hypothesis store:forall de dv,YaoS(panLang.Store de dv)=true ->ProofBatch0063.Qis.YvX root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,Ya97 f=true ->YJ site f args ->Yha root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0063.Qis.YvX root start P p) ->
YeM leaf(YDL Ya97)q=true ->ProofBatch0063.Qis.YvX root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Ms.
refine(YEG q s P leaf(YDL Ya97)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(Yqt _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(Yqt _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M(Yac _ _ _ _ Path)))as C.
destruct En as(vs & _ & Lookup & _);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D & _ & B & _).
exact(transfer x t(YbP 5 f Read vs body ls rt Lookup(set_locals ls(dec_clock x))t o C R)D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.Qis.YvX root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(Ydf _(YbP 5)p Read x z r(proj1(path_mapped _ _ _ _ M(Yac _ _ _ _ At)))E).
Qed.
Theorem Yfb8:ProofBatch0063.Qis.YvX root start P YKA.
Proof.
refine(checked_finish_phrase Yfb7 _ _ suffix_checked).
intros p Pass;unfold Yfb7 in Pass;apply andb_true_iff in Pass as(Test & NC).
destruct(YetL YaRh p Test)as[B|[(k & e & -> & K)|[(e & ->)|(tag & key & h & f & args & -> & Tg & -> & H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;
match goal with |-P ?z=>exact(framed x z eq_refl L)end.
- exfalso;cbn[YZD]in NC;rewrite bd_true in NC by reflexivity;discriminate NC.
Qed.
End SuffixEffects.
End Qae6.

Module Q7L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import QOw QAU Qjq QRN Qbg Qbl.
Import QbV QOU Qbw ProtectedGlobal Qa2 Qak.
Import Q8c QbjI QOE QalS Qbe Qaf.
Section Deposit.
Context {F:Type}(start:state 64 F)(child:word 64)(out:result 64).
Let root:=Yh guestFn_create_finish.
Hypothesis M:mapped start.
Hypothesis Fr:YG child.










End Deposit.
End Q7L.

Module QafA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panLang.
Import Ast.
Import QN QT QU Qad Qae QbA Qap QZ QgW Qdl Qbc Qar Qaq Qcd QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbf QaR QaDA QnA Qge QaD Qa4 Qld.
Import QaEG QQ QJ Qaf Qab Qac QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QaG QRu Qe0.
Import QaXS QaO8 QGZ Qr3 QbW Qx2.
Import QcsL QG Qbwu.
Import Qbdd Qbs Qaa Qbnb QcsM QHF QaLe.
Import Qav QbN Qoj Qei.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[Ya5B off;key;value]).
End QafA.

Module Qnu.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import QdV QaA Qbb Qas QY QT QU QlY QZ Qarm Qg6 QaI QQ Qgr QfY Qac Qapo QaG Qaq Qar QaO Qad QaT Qcd.

Import QS6 QXX.
Open Scope N_scope.

Definition YeR {F}(s:state 64 F)base off bytes key:=
exists hp row,Yo s hp /\Yaj s base off(Yv row) /\
YaM s hp row /\Yas row=bytes /\YHW hp row key.

Lemma Ynf {F}(s t:state 64 F)base off bytes key:
Yl t=Yl s ->YeR s base off bytes key ->
YeR t base off bytes key.
Proof.
intros Frame(hp & row & Ptr & (Domain & Slot) & Ready & Size & Query).
exists hp,row;split.
- change(Yo(Yl t)hp);rewrite Frame;exact Ptr.
- split.
+ split.
* change(memaddrs(Yl t)(base+n2w off)%w);rewrite Frame;exact Domain.
* change(Yj(Yl t)base off=Word(Yv row));rewrite Frame;exact Slot.
+ exact(conj(YhL s t hp row Frame Ready)
(conj Size Query)).
Qed.

Section RuntimeMark.
Context {F}(s t en fin:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)
(msg fence first:word 64)(owner:message_table_owner)(spec:record_table)
(record_bytes bytes:N)(key:word 64)(ret:panSem.v 64).
Local Abbreviation R:=(fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation base:=(owner_record owner bs tx msg).
Local Abbreviation Query:=(fun st=>YeR st base(record_offset spec)bytes key).

Lemma YgW0:
List.In spec(owner_rows owner) ->
YR bs pl rows n bo arr tx log builder fence first base record_bytes ->
record_offset spec+8<=record_bytes ->
mapped s ->R s ->Query s ->Yl en=Yl s ->Yl t=Yl fin ->
(forall tab,Yaj s base(record_offset spec)tab ->Ya en(strlit "t")tab) ->
Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
R t /\Query t.
Proof.
intros Member Own FieldFit Map Tables Key Entry Exit T K V Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
assert(EnMap:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Ynf s en base(record_offset spec)bytes key Entry Key)
as(h & item & Heap & Slot & Ready & Width & Pos).
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
unfold Yo in PtrE,Heap;rewrite PtrE in Heap;injection Heap as <-.
assert(Tab:Ya en(strlit "t")(Yv item)).
{ apply T;change(Yaj(Yl s)base(record_offset spec)(Yv item)).
rewrite <-Entry;exact Slot. }
destruct(Yc7E en fin bs pl rows n bo arr tx log builder msg fence first owner spec item hp key
(n2w 1)ret(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)
Member(proj2 Slot)Ready PtrE Al Limit Pos EnMap Tab K V Run)
as(stop & target & Next & Span & Repeat & Address & Size & Done & TablesF & Keep).
split;[exact(Ycd fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit TablesF)|].
apply(Ynf fin t base(record_offset spec)bytes key Exit).
exists stop,target;split;[exact Next|split;[split|exact(conj Done(conj(eq_trans Size Width)Repeat))]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- rewrite Address;unfold Yj;rewrite(Keep base record_bytes _ Own);[exact(proj2 Slot)|].
unfold YA.
destruct(Bounds base record_bytes Own)as(_ & _ & End).
rewrite Yq by(pose proof(w2n_lt hp);lia).
lia.
Qed.
End RuntimeMark.

Theorem YaDQ {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first spec name bytes key:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
List.In spec tx_rows ->record_offset spec+8<=72 ->
mapped s ->R s ->YeR s tx(record_offset spec)bytes key ->
Ya s(strlit name)key ->evaluate(YdR(record_offset spec)name,s)=(None,t) ->
R t /\YeR t tx(record_offset spec)bytes key.
Proof.
intros R Member FieldFit Map Tables Key Addr Run.
destruct(Key)as(hp & row & Ptr & Slot & Ready & Size & Query).
pose proof Tables as(h & old & fresh & warm & H & Al & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & Rest).
destruct(YkP s t(record_offset spec)name tx(Yv row)key
(proj1 Map)Ts Slot Addr Run)as(en & fin & ret & T & K & V & Entry & Body & Exit).
refine(YgW0 s t en fin bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec 72 bytes key ret Member _ FieldFit Map Tables _ Entry Exit _ K V Body).
- left;right;split;reflexivity.
- exists hp,row;exact(conj Ptr(conj Slot(conj Ready(conj Size Query)))).
- intros tab Other;change(Yaj s tx(record_offset spec)tab)in Other.
pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-;exact T.
Qed.

Theorem Ya8M {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first key ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->YeR s bs 72 20 key ->
Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t /\YeR t bs 72 20 key.
Proof.
intros R Map Tables Query Addr Run.
destruct(Query)as(hp & row & Ptr & Slot & Ready & Size & Key).
pose proof Tables as(h & old & fresh & warm & H & Al & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Rest).
destruct(Yoj s t bs(Yv row)ret(proj1 Map)Bs Slot Run)
as(en & fin & value & target & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Member:List.In YaC(block_rows++[YaC]))
by(apply in_or_app;right;left;reflexivity).
refine(YgW0 s t en fin bs pl rows n bo arr tx log builder msg fence first
block_fields YaC 80 20 key value Member _ ltac:(vm_compute;discriminate)
Map Tables _ Entry Exit _ K V Body).
- left;left;left;split;reflexivity.
- exists hp,row;exact(conj Ptr(conj Slot(conj Ready(conj Size Key)))).
- intros tab Other;change(Yaj s bs 72 tab)in Other.
pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-;exact T.
Qed.
Lemma YhBg {F}(s:state 64 F)base off bytes key hp item:
Yo s hp ->Yaj s base off(Yv item) ->YaM s hp item ->Yas item=bytes ->
alignment.aligned 3 key ->bytes<=24 ->w2n key+24<=w2n hp ->
Yat(fun b len=>b=key /\len=24)item ->YeR s base off bytes key.
Proof.
intros Ptr Slot Row Size Align Width Room Apart.
exists hp,item;refine(conj Ptr(conj Slot(conj Row(conj Size _)))).
exact(YazE hp item key 3 Align ltac:(rewrite Size;exact Width)Room Apart).
Qed.
End Qnu.

Module QaDS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QdV QaB Qcp QT QU QQ Qn5 QKg Qab QfY QJ Qac QaG QN QaO Qae QaT QaA Qbf Qa0.
Import Qnu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QaR QbA.
Section OptionalRows.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:builder_region.
Variables msg fence first child:word 64.
Local Abbreviation RT:=(fun s:state 64 F=>Yak s bs pl rows n bo arr tx log builder msg fence first).
Definition Yasf(s:state 64 F):=RT s /\Ybf s child msg /\YBQ s child.
Lemma YbKU(s t:state 64 F):Yl t=Yl s ->Yasf s ->Yasf t.
Proof.
intros Frame(R & Links & Rows);split;[exact(Ycd s t _ _ _ _ _ _ _ _ _ _ _ _ Frame R)|split].
- exact(Ym7 s t _ _(f_equal(@memory _ _)Frame)Links).
- exact(YSe s t child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)Rows).
Qed.
Lemma YjSW(s:state 64 F):Yasf s ->YeF7 s child /\YBQ s child.
Proof.
intros(R & Links & Warm);split;[|exact Warm]. unfold YeF7;exists bs,tx,msg,fence,first,(YR bs pl rows n bo arr tx log builder fence first).
exact(conj R Links).
Qed.
Definition YdIM(s:state 64 F)key:=account_key_phase true s tx key \/YeR s tx 8 20 key.
Lemma YguA phase(s t:state 64 F)key:
YG child ->mapped s ->Yasf s ->(account_key_phase phase s tx key \/YeR s tx 8 20 key) ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->Yasf t /\(phase=true ->account_key_phase false t tx key \/YeR t tx 8 20 key).
Proof.
intros Fr M(R & Links & floor & a & b & Room & Warm)Phase Key Mark.
assert(Step:RT t /\(phase=true ->account_key_phase false t tx key \/YeR t tx 8 20 key)).
{ destruct Phase as[Old|Resident].
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Old M Key Mark)as(Rt & Next);split;[exact Rt|intro E;left;exact(Next E)].
- destruct(YaDQ s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" 20 key(or_introl eq_refl)ltac:(vm_compute;discriminate)M R Resident Key Mark)as(Rt & Post).
split;[exact Rt|intro;right;exact Post]. }
destruct Step as(Rt & Next).
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first child floor a b R Warm(proj1 Links)(proj2 Links))as(h & H & Al & Fit & At).
set(row:=Build_record_table 8 20 24 32).
pose proof(Ybl5 s t bs pl rows n bo arr tx log builder msg fence first h child a b row key "addr" M R H Fr At(proj1 Links)(proj2 Links)(or_introl eq_refl)Key Mark)as W.
pose proof(YccT s t bs pl rows n bo arr tx log builder msg fence first row "addr" key child R(or_introl eq_refl)M Key Mark Fr Links)as L.
split;[split;[exact Rt|split;[exact L|exists h,a,b;auto]]|exact Next].
Qed.
Theorem Ygus(Q:state 64 F->Prop)(s t:state 64 F)key rv:
(forall u v,Yl v=Yl u ->Q u ->Q v) ->
(forall u v,mapped u ->Yasf u ->Ya u(strlit "addr")key ->evaluate(YdR 8 "addr",u)=(None,v) ->Q u ->Q v) ->
Q s ->YG child ->mapped s ->Yasf s ->YdIM s key ->Ya s(strlit "addr")key ->
(forall en last v,reached(Yh guestFn_get_account_optional)s block_lookup_tail en ->
Q en ->Ya en(strlit "addr")key ->Yasf en ->
evaluate(block_lookup_tail,en)=(Some(panSem.Return v),last) ->Yasf last) ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->Yasf t.
Proof.
intros FrameQ MarkQ Qs Fr M Tables Phase Key Block Run.
pose proof(reached_root(Yh guestFn_get_account_optional)s)as At.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")optional_tail s t rv eq_refl Run)as(u & Mark & Tail).
destruct(YguA true s u key Fr M Tables Phase Key Mark)as(Ru & Next).
pose proof(YCw s u key Key Mark)as Ku.
assert(Visit:reached(Yh guestFn_get_account_optional)s optional_tail u).
{ eapply reached_child;[exact At|apply(seq_right_run(YdR 8 "addr")optional_tail s u Mark)]. }
destruct(Yxt _ _ u t key rv Visit(proj1(YP _ _ _ _ Mark M))Ku Tail)
as[Same|(m & z & last & v & Km & Frame & Again & Site & Ev & End)].
- exact(YbKU u t Same Ru).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact(YP _ _ _ _ Mark M)).
assert(Pm:account_key_phase false m tx key \/YeR m tx 8 20 key).
{ destruct(Next eq_refl)as[Old|Resident];[left;exact(account_key_phase_frame false u m tx key Frame Old)|right;exact(Ynf u m tx 8 20 key Frame Resident)]. }
destruct(YguA false m z key Fr Mm(YbKU u m Frame Ru)
Pm Km Again)as(Rz & _).
pose proof(MarkQ m z Mm(YbKU u m Frame Ru)Km Again(FrameQ u m Frame(MarkQ s u M Tables Key Mark Qs)))as Qz.
exact(YbKU last t End(Block z last v Site Qz(YCw m z key Km Again)Rz Ev)).
Qed.


End OptionalRows.
End QaDS.

Module QafB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QKh QN1 QKg QacX Qcp Qip QaG Qbf Qaqv QfY QdV Qbs Qgh QJ Qao Qaf QaB Qac QaO QU Qae Qaa QaaY QN QT Qat QQ Qab.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition optional_tail:=Ymp(Yh guestFn_get_account_optional).

Import Qn5 QaDS Qnu.
End QafB.

Module Qaey.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QbD QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QaC QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL Qbr.
Import Qro Qbo Qad.
Import QgR QGr QAC QjE.
Import Q4s Qaf.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy Qek QaQ QaK Qa1 Qac.


Import QaF Qav QaY Qay QaH QfZ Qkr Qa2 QaP QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat Qbz QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 Qow QuS QU QoZ QaE QZ Qap Qbq QY Qa3 QadS QJ QQ QT QN Qao Qaa Qab QbA QcK QcZ QwA Qah ProtectedGlobal Qce.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QDF QBT QwM Q1S.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.

Import Qae6 QBc Qacr QmL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YaEB f:=Ya97 f=true /\Ydv YajA f<>true /\YaA7 f<>true /\f<>strlit "frame_exception".
Theorem YlqP {F}(fin:state 64 F)child rec parent prev:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->
(forall site f args,Ya97 f=true ->YJ site f args ->
Yha(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)site f args) ->
ProofBatch0063.Qis.YvX(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)YKA.
Proof.
intros M Ev Cur Mp FrC FrP Gc Gp Calls.
apply(Yfb8(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)M).
- intros x y E _ _(W & Em);split.
+ intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A).
+ destruct Em as(w & Ew);exists w;rewrite(f_equal snd E:globals y=globals x);exact Ew.
- intros x y E(W & Em);split.
+ intros a A;change(memory(Yl y)a=memory fin a);rewrite E;exact(W a A).
+ destruct Em as(w & Ew);exists w;change(FLOOKUP(globals(Yl y))(strlit "evm_empty")=Some(ValWord w));rewrite E;exact Ew.
- intros k e K x r z At(W & Em)E Flow.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[exact W|].
destruct Em as(w & Ew);exists w;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=strlit "evm_empty"))as[E1|_];[|exact Ew].
destruct K as[-> | ->];injection E1 as E1;discriminate E1.
- exact Calls.
Qed.

Theorem YlqQ {F}(fin:state 64 F)child rec parent prev:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->
(forall site f args,YaEB f ->YJ site f args ->
Yha(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)site f args) ->
ProofBatch0063.Qis.YvX(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)YKA.
Proof.
intros M Ev Cur Mp FrC FrP Gc Gp Rest.
apply(YlqP fin child rec parent prev M Ev Cur Mp FrC FrP Gc Gp).
intros site f args Pick Here x body ls rt r z At Px Enter Run Flow.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(classic(Ydv YajA f=true))as[H|NH].
{ destruct(YbYz fin x _ child rec parent(proj1 M)Ev Cur Mp At)as[Ex|Ex].
- exact(YfYj fin x z f args body ls rt r child child parent prev H Mx Ex(or_introl eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
- exact(YfYj fin x z f args body ls rt r parent child parent prev H Mx Ex(or_intror eq_refl)FrC FrP Gc Gp Px Enter Run Flow). }
destruct(classic(YaA7 f=true))as[Rl|NR].
{ exact(YiLu fin x z f args body ls rt r parent prev Rl Mx Px Enter Run Flow). }
destruct(classic(f=strlit "frame_exception"))as[->|NE].
{ exfalso;exact(YbGO fin x site args At Here). }
exact(Rest site f args(conj Pick(conj NH(conj NR NE)))Here x body ls rt r z At Px Enter Run Flow).
Qed.

Theorem YlqR {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->
YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
Yge fin parent ->
Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\
w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->Yab fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(Yh guestFn_finish_child)fin YdO ds ->
memory ds=memory fin ->YD ds parent ->
(arm=Yji \/ arm=YkE) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)fin YrJ s ->
eval s(Ykx 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->
Yj s parent 24=Yj ds parent 24) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall site f args,YaEB f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->YJ site f args ->
Yha(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)site f args) ->
ProofBatch0063.Qis.YvX(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)YKA.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep
Roll Merge Creation CRoll CMerge Rest.
apply(YlqQ fin child rec parent prev M Ev Cur Mp FrC FrP Gc Gp).
intros site f args(Allow & NH & NR & NE)Here x body ls rt r z At Px Enter Run Flow.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(classic(f=strlit "stack_push"))as[->|NP].
{ destruct(YeUz fin x site args rec parent prev rd cp hp ew M Cur Word FrP Placed R144 R216 Old Low Gp Hp Hpl Emp Roll Merge Creation CRoll CMerge At Here)as(Act & H16).
exact(YkkY fin x z args body ls rt r parent prev base sp cap Mx FrP Gp B0 S0 C0 Room Lim Below Side Act H16 Px Enter Run Flow). }
destruct(classic(f=strlit "memcpy"))as[->|NM].
{ exact(YjEs fin x z args body ls rt r parent prev Mx FrP Gp
(Ydvg fin x site args rec parent prev fp M Cur Mp FrP Fits Sus Buf Fpe FpP Gp Keep At Here)Px Enter Run Flow). }
exact(Rest site f args(conj Allow(conj NH(conj NR NE)))NP NM Here x body ls rt r z At Px Enter Run Flow).
Qed.

Theorem YlqS {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->
YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
Yge fin parent ->
Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\
w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->Yab fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(Yh guestFn_finish_child)fin YdO ds ->
memory ds=memory fin ->YD ds parent ->
(arm=Yji \/ arm=YkE) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)fin YrJ s ->
eval s(Ykx 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->
Yj s parent 24=Yj ds parent 24) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall site f args,YaEB f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->YJ site f args ->
Yha(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)site f args) ->
ProofBatch0063.Qis.YvX(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)YKA.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep
Roll Merge Creation CRoll CMerge Rest.
assert(Rf:Yqx fin parent prev)by(destruct Old as[->|L];[left;exact R216|right;exists rd,cp;auto]).
apply(YlqR fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp
B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge).
intros site f args Fr0 NP NM Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "set_retdata"))as[->|NR];[|exact(Rest site f args Fr0 NP NM NR Here x body ls rt r z At Px Enter Run Flow)].
destruct(YcQt fin x site args At Here)as[Kind|(ds & Pds & Mem & EvF & Keys & Pre)].
- destruct(Ydvs fin x site args At Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Pre).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Roommid & (hpm & Hpm & Hplm) & _).
set(xs:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
assert(Mxs:mapped xs)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YD xs parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals xs)k=FLOOKUP(globals mid)k)by exact F8.
assert(Roomx:Yqx xs parent prev)by exact(YaKq mid xs parent prev F6 Roommid).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals xs)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Ya3o sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yo xs hpm)by(unfold Yo;rewrite Kx;[exact Hpm| |];intro X;vm_compute in X;discriminate X).
destruct Pre as[(a & b & c & Ea & Eb & Ec & -> & Hq)|(a & Ea & -> & Hq)].
+ assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YcmM xs a c parent prev hpm ew Mxs Evx FrP Roomx Hpx Empx Ea(CRoll ds v a F5 Ea)Acc)as(Mc & Evc & Rc & Hc & _).
exact(Ye1a fin c z args body ls rt r parent prev hpm Mc FrP Gp Low Evc Rc Hc Hplm Px Enter Run Flow).
+ rewrite Hq,creation_set_retdata_shape in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Ma.
destruct(YbYz fin a site child rec parent(proj1 M)Ev Cur Mp At)as[Ea'|Ea'].
* exact(YgVs fin a z body ls rt r child child parent prev Ma Ea'(or_introl eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
* exact(YgVs fin a z body ls rt r parent child parent prev Ma Ea'(or_intror eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
- pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Mds.
assert(Evds:YD ds parent)by exact(EvF rec parent Cur Word).
assert(Rds:Yqx ds parent prev)by exact(YaKq fin ds parent prev Mem Rf).
assert(Hds:Yo ds hp)by(unfold Yo;rewrite Keys;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Eds:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Keys;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Pre as[(a & b & c & Ea & Eb & Ec & -> & Hq)|(a & Ea & Pa & -> & Hq)].
+ assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YcmM ds a c parent prev hp ew Mds Evds FrP Rds Hds Eds Ea(Roll ds a Pds Mem Ea)Acc)as(Mc & Evc & Rc & Hc & _).
exact(Ye1a fin c z args body ls rt r parent prev hp Mc FrP Gp Low Evc Rc Hc Hpl Px Enter Run Flow).
+ destruct(Merge ds a Pds Mem Ea)as(Pa' & hp' & Hp' & Hpl').
pose proof(pre_keys Yc0 _ _ _(proj1 Mds)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YP _ _ _ _ Ea Mds)as Ma.
exact(Ye1a fin a z args body ls rt r parent prev hp' Ma FrP Gp Low(YHb _ _ _ Ka Evds)(YbOM _ _ _ _ Pa' Rds)Hp' Hpl' Px Enter Run Flow).
Qed.

Theorem YlqT {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->
YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
Yge fin parent ->
Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\
w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->Yab fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(Yh guestFn_finish_child)fin YdO ds ->
memory ds=memory fin ->YD ds parent ->
(arm=Yji \/ arm=YkE) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)fin YrJ s ->
eval s(Ykx 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->
Yj s parent 24=Yj ds parent 24) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
Ypb fin child ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
evaluate(Yco,sn)=(None,mid) ->Ypb mid child) ->
(forall site f args,YaEB f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->f<>strlit "rollback_child_access" ->YJ site f args ->
Yha(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)site f args) ->
ProofBatch0063.Qis.YvX(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)YKA.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC Rest.
apply(YlqS fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge).
intros site f args Fr0 NP NM NRd Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "rollback_child_access"))as[->|NRb];[|exact(Rest site f args Fr0 NP NM NRd NRb Here x body ls rt r z At Px Enter Run Flow)].
destruct(YbrE fin x site args At Here)as[Kind|(ds & Pds & Mem & EvF & Keys & -> & Hq)].
- destruct(YbY5 fin x site args At Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & -> & Hq).
rewrite Hq in Here;unfold Yht,Y2v in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YRP fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Rx:Ypb(set_var(strlit "empty")v ds)child).
{ apply(Y6w mid _ child).
- exact F6.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(Yl sn)=ordinaryDomain);rewrite F2;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(YP _ _ _ _ F4 Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(Yac _ _ _ _ F5)),(evaluated_byte_order _ _ _ _ F4).
change(be fin=be(Yl sn));rewrite F2;reflexivity.
- exact(ReadyC sn mid F1 F2 F4). }
exact(YgYe fin _ z _ body ls rt r child parent prev Mx FrC FrP Gc Gp Args Rx Px Enter Run Flow).
- rewrite Hq in Here;unfold Yht,Y2v in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(YRP fin ds Pds),Ev;reflexivity).
assert(Rd:Ypb ds child)by(apply(Y6w fin ds child Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Pds))|exact ReadyFin]).
exact(YgYe fin ds z _ body ls rt r child parent prev Md FrC FrP Gc Gp Args Rd Px Enter Run Flow).
Qed.

Theorem YlqU {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->
YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
Yge fin parent ->
Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\
w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->Yab fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(Yh guestFn_finish_child)fin YdO ds ->
memory ds=memory fin ->YD ds parent ->
(arm=Yji \/ arm=YkE) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)fin YrJ s ->
eval s(Ykx 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->
Yj s parent 24=Yj ds parent 24) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
Ypb fin child ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
evaluate(Yco,sn)=(None,mid) ->Ypb mid child) ->
(forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Yc0 x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
Yiy(set_locals ls(dec_clock x))parent(Yym parent prev) /\Yuh x(Yym parent prev)) ->
(forall site f args,YaEB f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->f<>strlit "rollback_child_access" ->f<>strlit "incorporate_child_on_success" ->YJ site f args ->
Yha(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)site f args) ->
ProofBatch0063.Qis.YvX(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)YKA.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB Rest.
apply(YlqT fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC).
intros site f args Fr0 NP NM NRd NRb Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "incorporate_child_on_success"))as[->|NI];[|exact(Rest site f args Fr0 NP NM NRd NRb NI Here x body ls rt r z At Px Enter Run Flow)].
assert(HlL:w2n Yy=scratchStart)by reflexivity.
destruct(YaHe fin x site args At Here)as[Kind|(ds & Pds & Mem & EvF & Keys & -> & Hq)].
- destruct(YaNT fin x site args At Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & -> & Hq).
destruct(Creation sn mid F1 F2 F3 F4)as(_ & _ & (hpm & Hpm & Hplm) & _).
rewrite Hq in At,Here;unfold Yc0 in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YRP fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Hpx:Yo(set_var(strlit "empty")v ds)hpm)by(unfold Yo;rewrite F8;[exact Hpm| |];intro X;vm_compute in X;discriminate X).
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs0 & _ & Lk0 & _);rewrite(proj1 Mx)in Lk0;destruct(YdY _ _ _ _ _ _ _ _ Fn Lk0)as(m0 & _ & _ & Hb);subst body.
destruct(IncCB _ _ _ ls rt At Enter)as(Own & Union).
exact(Yf8O fin _ z _ _ ls rt r child parent prev hpm Mx FrC FrP Gc Gp Low(F7 rec parent Cur Word)Hpx ltac:(rewrite HlL;exact Hplm)Args
(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter))Own Union Px Enter Run Flow).
- rewrite Hq in At,Here;unfold Yc0 in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(YRP fin ds Pds),Ev;reflexivity).
assert(Hds:Yo ds hp)by(unfold Yo;rewrite Keys;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs0 & _ & Lk0 & _);rewrite(proj1 Md)in Lk0;destruct(YdY _ _ _ _ _ _ _ _ Fn Lk0)as(m0 & _ & _ & Hb);subst body.
destruct(IncCB _ _ _ ls rt At Enter)as(Own & Union).
exact(Yf8O fin ds z _ _ ls rt r child parent prev hp Md FrC FrP Gc Gp Low(EvF rec parent Cur Word)Hds ltac:(rewrite HlL;exact Hpl)Args
(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter))Own Union Px Enter Run Flow).
Qed.

 
Theorem Yheu {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->
YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
Yge fin parent ->
Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\
w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->Yab fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(Yh guestFn_finish_child)fin YdO ds ->
memory ds=memory fin ->YD ds parent ->
(arm=Yji \/ arm=YkE) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)fin YrJ s ->
eval s(Ykx 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->
Yj s parent 24=Yj ds parent 24) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
Ypb fin child ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
evaluate(Yco,sn)=(None,mid) ->Ypb mid child) ->
(forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Yc0 x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
Yiy(set_locals ls(dec_clock x))parent(Yym parent prev) /\Yuh x(Yym parent prev)) ->
ProofBatch0063.Qis.YvX(Yh guestFn_finish_child)fin(fun z=>YKk fin z parent prev)YKA.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
apply(YlqU fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB).
intros site f args(Allow & NH & NR & NE)NP NM NRd NRb NI Here.
exfalso;unfold Ya97,finish_allow in Allow.
apply andb_true_iff in Allow as(Allow & Nc);apply andb_true_iff in Allow as(Allow & Ns).
apply existsb_exists in Allow as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn in In;repeat destruct In as[<-|In];try contradiction;
first[apply NH;vm_compute;reflexivity|apply NR;vm_compute;reflexivity|vm_compute in Ns;discriminate Ns|vm_compute in Nc;discriminate Nc].
Qed.
End Qaey.

Module QcGu.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Import Q21 Qag.
Lemma YcNA {F} root(start:state 64 F)key sh e q(s t:state 64 F)ret:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return ret),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return ret),u) /\Yx t=Yx u.
Proof.
intros At Run;destruct(Yacx _ _ _ _ _ _ _ _ _ At Run)as(x & u & X & Visit & B & M).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(y & v & Y & Body & ->);rewrite X in Y;injection Y as <-;rewrite B in Body;injection Body as <-;exists x,u;auto.
Qed.
Theorem YlUT {F} (s t:state 64 F)child rec parent previous msg ret :
code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
Yiq s rec parent previous(n2w 2)msg ->
(forall en mid,reached finish_body s Yco en ->memory en=memory s ->globals en=globals s ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->evaluate(Yco,en)=(None,mid) ->Yj mid rec 8=panSem.Word previous) ->
evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
exists en mid u last,reached finish_body s Yco en /\ memory en=memory s /\globals en=globals s /\
Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child /\
evaluate(Yco,en)=(None,mid) /\reached finish_body s YdO u /\
FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\
Ya u(strlit "child")child /\ Ya u(strlit "kind")(n2w 2) /\memory u=memory mid /\
evaluate(YdO,u)=(Some(panSem.Return ret),last) /\ Yx last=Yx t /\code u=code s /\memaddrs u=memaddrs s /\
FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals mid)(strlit "evm_empty").
Proof.
intros Code Rec Child(Parent & Prev & Kind & Msg)Space E.
pose proof(reached_root finish_body s)as Path.
destruct(YcNA _ _ _ _ _ _ _ _ _ Path E)as(r & z & R & Step & Body & M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as <-.
destruct(YcNA _ _ _ _ _ _ _ _ _ Path Body)as(c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as <-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YcNA _ _ _ _ _ _ _ _ _ site E)as(val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(YcNA _ _ _ _ _ _ _ _ _ Path Body')as(refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YDy st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YcNA _ _ _ _ _ _ _ _ _ Path Body')as(val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec /\ Ya entry(strlit "child")child /\
Ya entry(strlit "kind") (n2w 2) /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re & Ch & K & M & P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with Yco in Body';
destruct(Ydl Yco rest entry _ _(Ybhx _ creation_prefix_returns)Body')as(mid & Pre & After);
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Pre))as Visit end.
assert(Site:reached finish_body s Yco entry)by(exact(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))).
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ylc(strlit "rec")Yco eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylc(strlit "parent")Yco eq_refl _ _ _ Pre I);exact P).
assert(Cm:Ya mid(strlit "child")child)by(unfold Ya;rewrite(Ylc(strlit "child")Yco eq_refl _ _ _ Pre I);exact Ch).
assert(Km:Ya mid(strlit "kind")(n2w 2))by(unfold Ya;rewrite(Ylc(strlit "kind")Yco eq_refl _ _ _ Pre I);exact K).
assert(Mid:Yj mid rec 8=panSem.Word previous).
{ exact(Space entry mid Site eq_refl eq_refl K Ch Pre). }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cod;change(code mid=code s)in Cod.
pose proof(proj1(evaluate_invariants _ _ _ _ Pre))as Dom;change(memaddrs mid=memaddrs s)in Dom.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydl q rest mid _ _(Ybhx q eq_refl)After)as(u & SetEv & Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as <-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(Ydl q rest ps _ _(Ybhx q eq_refl)Next)as(d & SetRec & Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YDy _ rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as <-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists entry,mid,ds,z end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
Qed.
End QcGu.

Module QaeP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL Qbr.
Import Qro Qbo Qad.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV QdE Qit Qiy Qek QaQ QaK Qa1 Qac.


Import QfZ Qkr.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qh1 Qrl Qrj QeV QaV Qae Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QeT Qql QrH Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaB QpD QdP Qq9 Qln Qw6 Qw9 QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QaE Qbq QadS Qab QbA QcZ QwA.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QDF QBT QwM Q1S.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk QxN QP2.
Import Qae6 QBc Qacr.
Import QgZ Qbp.
Import Qrm.
Import QnN.
Import Qoe Qa2 Qks Qb1 Qmn Qeq Qah.
Import Qyg Quv Qwn.
Import Qaa Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 Qdd Qmc QqC Qcu QqB Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN.
Import Qmh QlF QjC Qj5.
Import Qaf.
Import Qs8.

Import QbO.
Import Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao.
Import QjZ QbD QKa QaC.
Import QdQ QxT Qam.
Import QvP Qgg QbK.
Import QEy QML QbF.


Import QcE.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import Qap.
Import QcW.
Import Qow Qce.
Import QB2 Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Import Q21 Qag.

Import Qaey QAF Qjq QcGu QmL Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yil6 {F} name sh e p(s t last:state 64 F)value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
memory last=memory t /\clock last=clock t /\globals last=globals t ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
(memory last=memory u /\clock last=clock u /\globals last=globals u).
Proof.
intros E H;destruct(YbxZ _ _ _ _ _ _ _ E)as(v & u & Ev & Sh & Run & ->).
exists v,u;exact(conj Ev(conj Sh(conj Run H))).
Qed.

Ltac peel_decl P E Out:=
let v:=fresh "v" in let u:=fresh "u" in let Ev:=fresh "Ev" in let Sh:=fresh "Sh" in let E2:=fresh "E" in
let Out2:=fresh "Out" in
destruct(Yil6 _ _ _ _ _ _ _ _ E Out)as(v & u & Ev & Sh & E2 & Out2);
clear Out;rename Out2 into Out;
let P2:=fresh "P" in pose proof(lrs _ _ _ _ _ _ P(l_dec _ _ _ _ _ _ Ev Sh))as P2;clear P E;rename P2 into P;rename E2 into E.

 
Lemma Ydvf {F}(fin t:state 64 F)rv:
evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
exists sn mid u,lreach(Yh guestFn_finish_child)fin Yco sn /\memory sn=memory fin /\globals sn=globals fin /\
Yl sn=Yl fin /\FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\
evaluate(Yco,sn)=(None,mid) /\lreach(Yh guestFn_finish_child)fin YKA mid /\
evaluate(YKA,mid)=(Some(panSem.Return rv),u) /\memory t=memory u /\clock t=clock u /\globals t=globals u.
Proof.
intros E.
pose proof(Qa3.lr0(Yh guestFn_finish_child)fin)as P.
unfold Yh in E;cbn[guestFn_finish_child body]in E.
match type of E with evaluate(?bd,_)=_=>change(lreach(Yh guestFn_finish_child)fin bd fin)in P end.
assert(Exit:memory t=memory t /\clock t=clock t /\globals t=globals t)by exact(conj eq_refl(conj eq_refl eq_refl)).
do 11 peel_decl P E Exit.
destruct Exit as(MExit & CExit & GExit).
lazymatch type of E with evaluate(Seq ?q ?r,?st)=_ =>change q with Yco in E,P;change r with YKA in E,P end.
destruct(Ydl Yco YKA _ _ _(Ybhx _ creation_prefix_returns)E)as(mid & Pre & After).
lazymatch type of Pre with evaluate(_,?st)=_ =>exists st,mid end.
eexists;split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|split;[exact Pre|split;[exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Pre))|split;[exact After|split;[exact MExit|split;[exact CExit|exact GExit]]]]]]]]]].
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals fin)(strlit "ev"));
change(FLOOKUP(globals fin)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.
End QaeP.

Module QagY.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp.
Import QtS Qj6 Qjq QAU.
Import Qaf Qags QwA.
Definition YaMm {F} root(start:state 64 F)(p:prog 64):=forall s,reached root start p s ->
forall t exn,evaluate(p,s)<>(Some(Exception(strlit "EvmErr")exn),t).
Lemma YgLh {F} root(start:state 64 F)p:code start=Yi ->@YCz F p ->YaMm root start p.
Proof. intros Code Safe s At t x;exact(Safe s t x(YN _ _ Code _ _ At)). Qed.
Lemma YkrO {F} root(start:state 64 F)p q:YaMm root start p ->YaMm root start q ->YaMm root start(Seq p q).
Proof.
intros A B s At t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:Run.
- injection E as -> ->;exact(A s(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))_ _ Run).
- exact(B u(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Run))_ _ E).
Qed.
Lemma YkrM {F} root(start:state 64 F)g p q:YaMm root start p ->YaMm root start q ->YaMm root start(If g p q).
Proof.
intros A B s At t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Site.
destruct(negb _)eqn:T in E;rewrite T in Site;[exact(A _ Site _ _ E)|exact(B _ Site _ _ E)].
Qed.
Lemma YkrN {F} root(start:state 64 F)key sh exp p:YaMm root start p ->YaMm root start(Dec key sh exp p).
Proof. intros H s At t x E;destruct(YfMk _ _ _ _ _ _ _ _ _ At E)as(v & u & _ & Site & B);exact(H _ Site _ _ B). Qed.
Lemma YkrL {F} root(start:state 64 F)name key sh args q:
code start=Yi ->@Y7o F name ->YaMm root start q ->YaMm root start(DecCall key sh name args q).
Proof.
intros Code Fn H s At t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s name args b ls rt)by(exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]).
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool eqn:Sh in E;[|discriminate E];apply andb_true_iff in Sh as[S R];apply bool_decide_spec in S,R.
destruct(evaluate(q,_))as[o u]eqn:Q in E;injection E as -> _.
exact(H _(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S R))_ _ Q).
- injection E as -> -> _;pose proof(YN _ _ Code _ _ At)as C;rewrite C in L;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
End QagY.

Module QLE.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE Qcz QQ Qap Qvf QiV Qcc Qbl Qa0 Qbh QaP Qak QaF QpN QY Qyl Qjq.
Definition YetH:list(exp 64):=[YWd 0;YWd 1;Var Local(strlit "av")].
Definition YaVq {F}(s:state 64 F):=forall arg u,List.In arg YetH ->
reached finish_body s(discard "stack_push"[arg])u ->
exists ev,FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YG ev /\YahW u ev /\Ybh u ev 16<1024.
Theorem YcQv {F}(s t:state 64 F)exn:
mapped s ->YaVq s ->evaluate(finish_body,s)<>(Some(Exception(strlit "EvmErr")exn),t).
Proof.
intros M Room;assert(C:code s=Yi)by exact(proj1 M).
assert(Push:forall arg,List.In arg YetH ->YaMm finish_body s(discard "stack_push"[arg])).
{ intros arg I u At last err E;destruct(Room arg u I At)as(ev & Ev & Geo & Bound & Free).
assert(Mu:mapped u)by(split;[exact(YN _ _ C _ _ At)|rewrite(YbN _ _ _ _ At);exact(proj2 M)]).
destruct(YeoV u last _ ev err Mu Geo Ev Bound E)as(Full & _);lia. }
enough(All:YaMm finish_body s finish_body)by exact(All s(reached_root _ _)t exn).
unfold finish_body at 2;cbn[Yh guestFn_finish_child body].
Ltac finish_safe F C Push := first[
solve[apply YgLh;[exact C|apply Yelz]]
|solve[apply Push;cbv[YetH List.In YWd];tauto]
|apply YkrN;finish_safe F C Push
|apply YkrO;[finish_safe F C Push|finish_safe F C Push]
|apply YkrM;[finish_safe F C Push|finish_safe F C Push]
|apply YkrL;[exact C|apply(@YmM F 16);vm_compute;reflexivity|finish_safe F C Push]
|apply YgLh;[exact C|apply(Yzt _(@YmM F 16));vm_compute;reflexivity]].
finish_safe F C Push.
Qed.
End QLE.

Module QlI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.

Import Qow QcW Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 Qjq QB2.
Import QagI QaV Qky QbK.
Import Qa1 Qbj Qav QY Qdu Qac Qak Qcz QaC QbN QeO Qep Qok QiT Qdi QiV Qek QJ QN QG Qox QyE Qca Qay QaH QT Qaf.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.


 
Lemma Yh2t {F}(s mid ep last:state 64 F):
evaluate(Ygf,Ya2 s)=(None,mid) ->Ya mid(strlit "done")(n2w 1) ->
evaluate(Ybv,mid)=(None,last) ->~Ya last(strlit "go")(n2w 0) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->
follows_route Yvv YU s Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep).
Proof.
intros Sel Dn E Again Epi.
assert(On:eval mid Yy9=Some(ValWord(n2w 1)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite Dn;reflexivity).
pose proof(branch_run Yy9 YG5 panLang.Skip mid _ On)as Arm1.
change(evaluate(If Yy9 YG5 panLang.Skip,mid)=(None,last))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite On in E;change(evaluate(YG5,mid)=(None,last))in E.
rewrite choose_child_shape in E;destruct(Ya3 _ _ _ _ E)as(z & Sk & Work);pose proof Sk as S0;rewrite evaluate_eqn in S0;injection S0 as <-.
destruct(Ya3 _ _ _ _ Work)as(ep' & Epi' & Do).
assert(Eq:ep'=ep)by(change(evaluate(Qep.epilogue_call,mid)=(None,ep'))in Epi';congruence);subst ep'.
assert(K:exists w,eval ep Yky=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=false).
{ change(evaluate(If Yky YoH YfB,ep)=(None,last))in Do.
rewrite evaluate_eqn in Do;cbn[evaluate_body]in Do.
destruct(eval ep Yky)as[[[w]| | ]|]eqn:G;try discriminate Do.
exists w;split;[reflexivity|].
destruct(negb(bool_decide(w=n2w 0)))eqn:B;[exfalso;apply Again;exact(Yatr _ _ Do)|reflexivity]. }
destruct K as(w & G & B).
pose proof(branch_run Yky YoH YfB ep w G)as Arm;rewrite B in Arm.
cbn[follows_route Yvv].
exists(Seq Ygf Ybv),(Ya2 s);split;[reflexivity|split;[apply dec_run with(val:=ValWord(n2w 0));reflexivity|]].
exists Ybv,mid;split;[reflexivity|split;[apply seq_right_run;exact Sel|]].
exists YG5,mid;split;[reflexivity|split;[exact Arm1|]].
exists(Seq Qep.epilogue_call YXe),mid;split;[reflexivity|split;[apply seq_right_run;rewrite evaluate_eqn;reflexivity|]].
exists YXe,ep;split;[reflexivity|split;[apply seq_right_run;exact Epi|]].
exists YfB,ep;split;[reflexivity|split;[exact Arm|]].
exists YGZ,(set_var(strlit "err2")(ValWord(n2w 0))ep);split;[reflexivity|split;[apply dec_run;reflexivity|]].
split;reflexivity.
Qed.

 
Lemma YcZb {F} root(start s t:state 64 F):code s=Yi ->reached root start YGZ s ->evaluate(YGZ,s)=(None,t) ->
exists en,reached root start finish_body en /\child_run YGZ s finish_body en /\Yl en=Yl s /\
((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yl t=Yl z /\clock t=clock z) \/
(exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YegO root start z t exn /\clock t<=clock z)).
Proof.
intros C At E;rewrite evaluate_eqn in E;cbn[YGZ evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
pose proof(Yai _ _ _ _ _ _ _ _ _ C finish_decl L)as ->.
assert(Enter:QJ.entry_call s(strlit "finish_child")[]finish_body ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in *;exists en;split;[eapply reached_child;[exact At|eapply called_run;exact Enter]|split;[eapply called_run;exact Enter|split;[reflexivity|]]].
destruct(evaluate(finish_body,en))as[[res|]u]eqn:R in E;[destruct res as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|injection E as <-];left;exists v,u;split;[exact R|split;reflexivity].
- destruct(bool_decide _)eqn:Tag in E;[apply bool_decide_spec in Tag;subst tag|discriminate E].
destruct(FLOOKUP(eshapes s)(strlit "EvmErr"))as[sh|]eqn:Sh in E;[|discriminate E].
destruct(_ && _)%bool eqn:Valid in E;[|discriminate E].
apply Bool.andb_true_iff in Valid as[V S];apply bool_decide_spec in V.
right;exists exn,u;split;[exact R|].
set(h:=set_var(strlit "err2")exn(set_locals(locals s)u))in *.
split;[exists h,t|exact(evaluate_clock _ _ _ _ E)].
split;[eapply reached_child;[exact At|eapply handler_run;[exact Enter|exact R|exact Sh|exact V|exact S]]|].
split;[reflexivity|split;[unfold h;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|auto]].
Qed.
Theorem YaqA {F}(s t:state 64 F)k:code s=Yi ->evaluate(YU,s)=(None,t) ->
Yoc t ->YbM s t k ->exists mid ep en,
reached YU s Ybv mid /\Yl mid=Yl s /\evaluate(Ygf,Ya2 s)=(None,mid) /\
evaluate(Qep.epilogue_call,mid)=(None,ep) /\
follows_route Yvv YU s Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) /\
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en /\
reached YU s finish_body en /\Yl en=Yl ep /\
((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yl t=Yl z /\clock t=clock z) \/
(exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YegO YU s z t exn /\clock t<=clock z)).
Proof.
intros C Run On(mid & fin & j & Sel & Done & Frame & Finish & _ & _).
destruct(YaQ YI YU s)as(w & W).
destruct(YatD _ _ _ _ _ _ _ Run W)as(v & last & b & [= <-] & Body & BW & End & _).
destruct(YaaR _ _ _ _ _ Body BW)as(actual & jj & hh & Select & J & Fin & _).
change(evaluate(Ygf,Ya2 s)=(None,actual))in Select;rewrite Sel in Select;injection Select as <-.
change(evaluate(Ybv,mid)=(None,last))in Fin;rewrite Finish in Fin;injection Fin as <-.
assert(At:reached YU s Ybv mid)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run with(val:=ValWord(n2w 0));reflexivity]|apply seq_right_run;exact Sel]).
assert(Again:~Ya fin(strlit "go")(n2w 0)).
{ intro G;destruct On as(a & Test & Nonzero);rewrite End in Test;pose proof(YcI s fin(strlit "done") (strlit "go")_ ltac:(discriminate)G)as Bad;
cbn[Yap eval]in Test;rewrite Bad in Test;injection Test as <-;contradiction. }
destruct(Ykr6 _ _ _ _ At Done Finish Again)as(ep & u & Epi & Hit & Call & Z).
assert(Cm:code mid=Yi)by(change(code(Yl mid)=Yi);rewrite Frame;exact C).
assert(Ce:code ep=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Epi)Cm)).
destruct(YcZb _ _(set_var(strlit "err2")(ValWord(n2w 0))ep)u Ce Hit Call)as(en & Visit & Edge & Before & Result).
exists mid,ep,en;split;[exact At|split;[exact Frame|split;[exact Sel|split;[exact Epi|split;[exact(Yh2t s mid ep fin Sel Done Finish Again Epi)|split;[exact Edge|split;[exact Visit|split;[exact Before|]]]]]]]].
destruct Result as[(rv & z & Eval & Eq & Ck)|(exn & z & Raised & (h & last & CatchSite & He & Hlocal & Catch & Et) & Ck)].
- left;exists rv,z;split;[exact Eval|split;[rewrite End,Z;exact Eq|rewrite End,Z;exact Ck]].
- right;exists exn,z;split;[exact Raised|split;[exists h,last;split;[exact CatchSite|split;[exact He|split;[exact Hlocal|split;[exact Catch|rewrite End,Z;exact Et]]]]|rewrite End,Z;exact Ck]].
Qed.
End QlI.

Module Q2P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QbD QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QaC QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qro Qbo.
Import QgR QGr QAC QjE.
Import Q4s Qaf.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy Qek QaQ QaK Qa1 Qac.


Import QaF Qav QaY Qay QaH QfZ Qkr Qa2 QaP QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 Qow QuS QU QoZ QaE QZ Qap Qbq QY Qa3 QadS QJ QQ QT QN Qaa Qab QbA QcK QcZ QwA ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl.
Import QmV QdC QcB Qqj Qaj Qau Qai.


Import QbK Qak Qae.
Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import Qaey QaeP Qld Q1S Qcz QDF.
Import ffi.
Import QT QN Qaa QJ QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qap QiV Qcc Qbl Qbh QaP Qak QaF QpN QY Qyl Qjq.

Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Fixpoint close(n:nat)(acc:list funname):list funname:=match n with O=>acc |S m=>
close m(fold_left(fun a g=>fold_left(fun b f=>if existsb(fun h=>bool_decide(h=f))b then b else f::b)(callees(bodyof g))a)acc acc)end.
Definition finC:=close 12(callees finish_body).
Example finC_root_check:forallb(fun f=>existsb(fun h=>bool_decide(h=f))finC)(callees finish_body)=true.
Proof. vm_compute;reflexivity. Qed.
Example finC_closed_check:forallb(fun g=>forallb(fun f=>existsb(fun h=>bool_decide(h=f))finC)(callees(bodyof g)))finC=true.
Proof. vm_compute;reflexivity. Qed.
Example finC_nopush_check:forallb(fun g=>forallb(fun q=>negb(YZD(strlit "stack_push")q))(subs(bodyof g)))finC=true.
Proof. vm_compute;reflexivity. Qed.

Lemma in_finC f:existsb(fun h=>bool_decide(h=f))finC=true ->In f finC.
Proof. intros E;apply existsb_exists in E as(h & I & B);apply bool_decide_spec in B;subst h;exact I. Qed.
Lemma finC_root f:In f(callees finish_body) ->In f finC.
Proof. intros I;apply in_finC;exact(proj1(forallb_forall _ _)finC_root_check f I). Qed.
Lemma finC_closed g f:In g finC ->In f(callees(bodyof g)) ->In f finC.
Proof. intros Ig If;apply in_finC;exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)finC_closed_check g Ig)f If). Qed.

Lemma YhUx(q:prog 64)f args:YJ q f args ->YZD f q=true.
Proof. destruct q;cbn[YJ YZD];try contradiction;intros[-> _];apply bd_true;reflexivity. Qed.

 
Lemma YiLo {F}(s u:state 64 F)q args:code s=Yi ->reached finish_body s q u ->YJ q(strlit "stack_push")args ->
lreach finish_body s q u.
Proof.
intros Cs R Here;destruct(YaDn finish_body s finC Cs finC_root finC_closed q u R)as[L|(g & Ig & Iq)];[exact L|exfalso].
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)finC_nopush_check g Ig)q Iq)as N.
cbv beta in N;rewrite(YhUx q _ _ Here)in N;discriminate N.
Qed.

Theorem YiLy {F}(fin:state 64 F)parent sp cap:
mapped fin ->YG parent ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->
(forall q u args,lreach finish_body fin q u ->YJ q(strlit "stack_push")args ->
YD u parent /\Yj u parent 16=Yj fin parent 16 /\Yj u parent 232=Yj fin parent 232) ->
YaVq fin.
Proof.
intros M Fr S0 C0 Room Lim Sites arg u I R.
assert(Here:YJ(discard "stack_push"[arg])(strlit "stack_push")[arg])by(split;reflexivity).
destruct(Sites _ u[arg](YiLo fin u _[arg](proj1 M)R Here)Here)as(Act & H16 & H232).
exists parent;split;[exact Act|split;[exact Fr|split]].
- unfold YahW,Ybh;rewrite H16,H232,S0,C0;lia.
- unfold Ybh;rewrite H16,S0;lia.
Qed.
End Q2P.

Module QPt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qro Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV QdE Qit Qiy Qek QaQ QaK Qa1 Qac.


Import QfZ Qkr.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qh1 Qrl Qrj QeV QaV Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QeT Qql QrH Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaB QpD QdP Qq9 Qln Qw6 Qw9 QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QaE Qbq QadS Qab QbA QcZ QwA.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QDF QBT QwM Q1S.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk QxN QP2.
Import Qae6 QBc Qacr.
Import QgZ Qbp.
Import Qrm.
Import QnN.
Import Qoe Qa2 Qks Qb1 Qmn Qeq.
Import Qyg Quv Qwn.
Import Qaa Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 Qmc QqC Qcu QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN.
Import Qmh QlF QjC Qj5.
Import Qaf.
Import Qs8.

Import QbO.
Import Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA.
Import QjZ QbD QKa QaC.
Import QdQ QxT Qam.
Import QvP Qgg.
Import QEy QML QbF.


Import QcE.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QhP Qaw QhD QhI QaP Qf2.
Import Qap.
Import QcW.

Import QB2 Qoj QnT Qbw QbU QpY QJ Qav.
Import Qm5.
Import Q21 Qag.
Import Qaey QAF QcGu QmL Qa3.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl.
Import QmV QdC QcB Qqj Qaj Qau Qai.


Import QbK Qak Qae.
Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import QaeP QQ2 Qow Qld QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YetF {F}(fin t:state 64 F)rv rec parent:
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yj fin rec 0=panSem.Word parent ->
evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
exists sn mid u,lreach(Yh guestFn_finish_child)fin Yco sn /\memory sn=memory fin /\globals sn=globals fin /\
Yl sn=Yl fin /\FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\
evaluate(Yco,sn)=(None,mid) /\lreach(Yh guestFn_finish_child)fin YKA mid /\
evaluate(YKA,mid)=(Some(panSem.Return rv),u) /\memory t=memory u /\clock t=clock u /\globals t=globals u /\
Ya sn(strlit "rec")rec /\Ya sn(strlit "parent")parent.
Proof.
intros Cur P0 E.
pose proof(Qa3.lr0(Yh guestFn_finish_child)fin)as P.
unfold Yh in E;cbn[guestFn_finish_child body]in E.
match type of E with evaluate(?bd,_)=_=>change(lreach(Yh guestFn_finish_child)fin bd fin)in P end.
assert(Exit:memory t=memory t /\clock t=clock t /\globals t=globals t)by exact(conj eq_refl(conj eq_refl eq_refl)).
do 11 peel_decl P E Exit.
destruct Exit as(MExit & CExit & GExit).
lazymatch type of E with evaluate(Seq ?q ?r,?st)=_ =>change q with Yco in E,P;change r with YKA in E,P end.
destruct(Ydl Yco YKA _ _ _(Ybhx _ creation_prefix_returns)E)as(mid & Pre & After).
cbn[eval]in Ev;change(FLOOKUP(globals fin)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
lazymatch type of Ev1 with eval ?st _=Some _=>
assert(Hst:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec 0 parent v1 Hst P0 Ev1)as ->;clear Hst end.
lazymatch type of Pre with evaluate(_,?st)=_ =>exists st,mid end.
eexists;split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|split;[exact Pre|split;[exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Pre))|split;[exact After|split;[exact MExit|split;[exact CExit|split;[exact GExit|split]]]]]]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals fin)(strlit "ev"));
change(FLOOKUP(globals fin)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

 
Theorem YgUw {F}(mid u:state 64 F)rec parent previous ret:
code mid=Yi ->Ya mid(strlit "rec")rec ->Ya mid(strlit "parent")parent ->Yj mid rec 8=panSem.Word previous ->
evaluate(YKA,mid)=(Some(panSem.Return ret),u) ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Cm Rm Pm Mid Body'.
apply(YbkU _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in *.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.

lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YDy pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(YaNS st last _ Cm Body')as(Gev & Gcur);
rewrite Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.

 
End QPt.

Module QPg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import QT QN QU QaX Qak Qat QhI QbD QdQ QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav.
Import Parameters.
Import alignment.
Import Qmh QlF QjC Qj5.
Import QAF QcK QbA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque Ys7 Ywd YGo YbGK strip_decs ld Y07 YUy.

 
Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(YbxZ _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem YcQm {F}(s t:state 64 F)rec ret:
code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory s)rec 56)) /\
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord(Y8(memory s)rec 48)).
Proof.
intros C Cc E.
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
pose proof(Ybo s rec 48)as M48;pose proof(Ybo s rec 56)as M56.
set(m48:=Y8(memory s)rec 48)in *;set(m56:=Y8(memory s)rec 56)in *.
rewrite finish_body_shape in E.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as <-.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(YaJR st rec 48 v7 m48 ltac:(hw)V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(YaJR st rec 56 v8 m56 ltac:(hw)V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
rewrite Gend.
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Cw:code w=Yi)by exact C.
assert(Wcm:Ya w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:Ya w(strlit "child_mem_mark")m56)by(unfold w;hw).
clearbody w.
assert(NRpre:forall(a b:state 64 F)x,evaluate(Ys7,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Ys7,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(Y07,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Y07,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(YUy,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YUy,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(Ywd,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Ywd,a)Nq _ _ Bad x eq_refl)).
pose proof(Ydl Ys7 _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1 & A1 & E12).
assert(Lk:forall key,keeps_local key Ys7=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(YeV key(Ys7,w)K None y1 A1(or_introl eq_refl))).
assert(Hcm:Ya y1(strlit "child_mark")m48)by(unfold Ya;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:Ya y1(strlit "child_mem_mark")m56)by(unfold Ya;rewrite(Lk _ Kmm);exact Wcmm).
pose proof(Ydl Y07 _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2 & A2 & E13).
pose proof(Ydl YUy _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3 & A3 & E14).
pose proof(YajQ _ _ _ _ A2)as Hd17;destruct Hd17 as(e2 & _ & Y2);pose proof(YajQ _ _ _ _ A3)as Hd18;destruct Hd18 as(e3 & _ & Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
pose proof(Ydl Ywd _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4 & A4 & E15).
assert(Hcm4:Ya y4(strlit "child_mark")m48).
{ unfold Ya;rewrite(YeV _(Ywd,y3)Km' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:Ya y4(strlit "child_mem_mark")m56).
{ unfold Ya;rewrite(YeV _(Ywd,y3)Kmm' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcmm. }
assert(Cy4:code y4=Yi)
by exact(eq_trans(evaluate_code_invariant _ _ _ _ A4)(eq_trans(evaluate_code_invariant _ _ _ _ A3)(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cw)))).
pose proof E15 as E15'.
pose proof(Yp5 _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1 & pc1 & ls1 & sh1 & val1 & z1 & Ar1 & Lr1 & Cr1 & E16).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn[extra.OPT_MMAP eval]in Ar1;unfold Ya in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as <-.
rewrite Cy4 in Lr1;pose proof(Yas6 pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1 & Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Cy5:code y5=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ N1)Cy4).
pose proof E16 as E16'.
pose proof(Yp5 _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2 & pc2 & ls2 & sh2 & val2 & z2 & Ar2 & Lr2 & Cr2 & E17).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn[extra.OPT_MMAP eval]in Ar2;rewrite Y5 in Ar2;cbn[set_locals locals]in Ar2;unfold Ya in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as <-.
rewrite Cy5 in Lr2;pose proof(YeuO pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2 & Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Cy6:code y6=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ N2)Cy5).
rewrite Tail in E17.
pose proof(Yp5 _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3 & pc3 & ls3 & sh3 & val3 & z3 & Ar3 & Lr3 & Cr3 & E18).
rewrite Cy6 in Lr3;cbn[extra.OPT_MMAP eval]in Ar3;injection Ar3 as <-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(Yvk _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn[evaluate_body eval]in E18;destruct(_<=?_)in E18;[injection E18 as _ <-|discriminate E18].
cbn[globals set_locals empty_locals];split.
- rewrite(Keeps(strlit "frame_mem_ptr"))by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
- rewrite(Keeps(strlit "scratch_ptr"))by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Y5;cbn[set_locals globals];rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
Qed.
End QPg.

Module Qya.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qro Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QaF QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QbA QcK QcZ QwA ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.
Import QAU Qbl.
Import QdC QcB Qqj Qau.



Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import Qaey QaeP Q1S QDF.
Import Qxa QoX Qab Qae QaK QZ Qdy QbH QbE Qcy Qa5 Qaj QrO Qsd Qah Qce Qld Qaa QaQ.
Import QbS Qcc QQK QA3 Qbh Qadt QjL QaE Qbq.
Import Qai.
Import QmV.
Import QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag.
Import QQ QEy QML QbF.

Import Qow QcW Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 Qjq QB2.
Import QagI QaV Qky QbK.
Import Qa1 Qbj Qav QY Qdu Qac Qak Qcz QaC QbN QeO Qep Qok QiT Qdi QiV Qek QJ QN QG Qox QyE Qca Qay QaH QT Qaf.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import ffi.
Import QT QN Qaa QJ QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qap Qcc Qbl Qbh QaP Qak QaF QpN QY Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QZ QbA QlI Q2P Qc6 Qcy QiV QDF.
Open Scope N_scope.
Local Opaque evaluate.

Definition YDX(fin:state 64 HostMemory.HostMemory)child rec parent prev:=exists(rd cp hp:word 64)(ew:word 64)(base sp cap fp:word 64),
((forall a,parent_watch parent prev a ->YdS(w2n a)(globals fin))) /\
(mapped fin) /\
(FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child)) /\
(FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec)) /\
(memory fin rec=Word parent) /\
(Yj fin rec 0=panSem.Word parent) /\
(YG child) /\
(YG parent) /\
(w2n child+280<=w2n prev) /\
(w2n prev+104<=w2n parent) /\
(scratchStart<=w2n prev) /\
(Yge fin parent) /\
(Yj fin parent 144=panSem.Word rd) /\
(Yj fin parent 216=panSem.Word cp) /\
((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev)) /\
(Yo fin hp) /\
(w2n hp<=scratchStart) /\
(FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew)) /\
(Yj fin parent 8=panSem.Word base) /\
(Yj fin parent 16=panSem.Word sp) /\
(Yj fin parent 232=panSem.Word cap) /\
(w2n sp<w2n cap) /\
(w2n cap<=1024) /\
(w2n base+32*w2n cap<=w2n parent) /\
((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base)) /\
((0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\
w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64)) /\
(holds(suspended_output parent rec)(memory fin)) /\
(Yab fin parent) /\
(FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp)) /\
(w2n fp<=w2n prev) /\
((forall ds arm s len,lreach(Yh guestFn_finish_child)fin YdO ds ->
memory ds=memory fin ->YD ds parent ->
(arm=Yji \/ arm=YkE) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)fin YrJ s ->
eval s(Ykx 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->
Yj s parent 24=Yj ds parent 24)) /\
((forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent)) /\
((forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart)) /\
((forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16)) /\
((forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) /\
((forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) /\
(Ypb fin child) /\
((forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
evaluate(Yco,sn)=(None,mid) ->Ypb mid child)) /\
((forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Yc0 x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
Yiy(set_locals ls(dec_clock x))parent(Yym parent prev) /\Yuh x(Yym parent prev))).




 
End Qya.

Module QGv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qro Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QaF QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QbA QcK QcZ QwA ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.
Import QAU Qbl.
Import QdC QcB Qqj Qau.



Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import Qaey QaeP Q1S QDF.
Import Qxa QoX Qab Qae QaK QZ Qdy QbH QbE Qcy Qa5 Qaj QrO Qsd Qah Qce Qld Qaa QaQ.
Import QbS Qcc QQK QA3 Qbh Qadt QjL QaE Qbq.
Import Qai.
Import QmV.
Import QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag.
Import QQ QEy QML QbF.

Import Qow QcW Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 Qjq QB2.
Import QagI QaV Qky QbK.
Import Qa1 Qbj Qav QY Qdu Qac Qak Qcz QaC QbN QeO Qep Qok QiT Qdi QiV Qek QJ QN QG Qox QyE Qca Qay QaH QT Qaf.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import ffi.
Import QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qags QwA.
Import QagY QOw QYE Qcc QpN Qyl.
Import Qcr QxC QLE Qro.
Import QlI Q2P Qc6 QiV QDF.
Import QaW.
Import Qky QaN Qai QFR QjZ Qji QfO.
Import QjC Qj5 QLN Qmc QlF Qdc Qan Qcy QKR QkD QoE Qcl.
Import Qce Qd1 Qabg Qax QaV Qbr Qc5 Qbp.
Import Qajp Qs6 Qcz Qh8 Qa1.
Import Qakb Qagf QaiM Qjq QaZ QtW Qow QbG QaC Qoj QaK Qca.
Import Qep QLA QagB Qbi Qdu Qek Qbj QaE.
Import Qld Qbw QbU.
Import Qya Qu9 QJq QbH.

Import Qay QaH QT QN Qak Qa0.
Import QU QQ QY Qhz Qap Qbh Qvf QzR.
Import Qmj Qid Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa QbA QcK Qgn Qaj QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import Qd6 QyW QVD QcW QdS Qaw Qkw.
Import Qag Qgb QUN QGC QGr QAC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qu8 QvO.
Import QZ QIK QbQ QdX Qdd QaL.
Open Scope N_scope.

Section Cells.
Context {F:Type}(s t:state 64 F)(parent rec:word 64).
Hypothesis Hi:forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Hypothesis Keys:forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Hypothesis Fp:YG parent.
Hypothesis Rlo:scratchStart<=w2n rec.
Hypothesis Rhi:w2n rec+104<=scratchEnd.

Lemma Yaso off:off<280 ->memory t(parent+n2w off)%w=memory s(parent+n2w off)%w.
Proof.
intros O;apply Hi;destruct Fp as(L & H & _).
assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia.
Qed.
Lemma YeXp off:off<=104 ->memory t(rec+n2w off)%w=memory s(rec+n2w off)%w.
Proof.
intros O;apply Hi.
assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia.
Qed.
Lemma YaC1:Yge s parent ->Yge t parent.
Proof.
intros(base & sp & cap & fp & top & R);exists base,sp,cap,fp,top;unfold Yj in *.
rewrite(Yaso 8),(Yaso 16),(Yaso 232)by lia.
rewrite(Keys(strlit "scratch_ptr"))by(cbn;tauto);rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma YbL5:Yab s parent ->Yab t parent.
Proof.
unfold Yab,Y8;intros R.
rewrite(Yaso 24),(Yaso 32),(Yaso 40)by lia.
rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma YdbV:holds(suspended_output parent rec)(memory s) ->holds(suspended_output parent rec)(memory t).
Proof.
apply holds_local;intros a C;destruct C as[(i & I & ->)|(i & I & ->)].
- apply Yaso;destruct I as[<-|[<-|[]]];lia.
- apply YeXp;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma Yg2M c:YdS c(globals s) ->YdS c(globals t).
Proof.
unfold YdS;rewrite(Keys(strlit "scratch_ptr"))by(cbn;tauto);rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact(fun R=>R).
Qed.
End Cells.
End QGv.
