From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0018 ProofBatch0007 ProofBatch0047 ProofBatch0054 ProofBatch0030 ProofBatch0009 ProofBatch0004 ProofBatch0019 ProofBatch0016 ProofBatch0014 ProofBatch0005 ProofBatch0055 ProofBatch0013 ProofBatch0015 ProofBatch0056 ProofBatch0023 ProofBatch0027 ProofBatch0003 ProofBatch0006 ProofBatch0036 ProofBatch0057 ProofBatch0024 ProofBatch0011 ProofBatch0037 ProofBatch0063 ProofBatch0062 ProofBatch0001 ProofBatch0077 ProofBatch0072 ProofBatch0035 ProofBatch0042 ProofBatch0058 ProofBatch0066 ProofBatch0026 ProofBatch0081 ProofBatch0067 ProofBatch0034 ProofBatch0028 ProofBatch0045 ProofBatch0041 ProofBatch0043 ProofBatch0082 ProofBatch0012 ProofBatch0083 ProofBatch0038 ProofBatch0080 ProofBatch0073 ProofBatch0046 ProofBatch0074 ProofBatch0078 ProofBatch0044 ProofBatch0051 ProofBatch0076 ProofBatch0059 ProofBatch0033 ProofBatch0020 ProofBatch0061 ProofBatch0084 ProofBatch0079 ProofBatch0070 ProofBatch0025 ProofBatch0065 ProofBatch0052 ProofBatch0053 ProofBatch0049 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0060 ProofBatch0075 ProofBatch0010 ProofBatch0064 ProofBatch0008 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0071.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics Require ast.
From Stdlib Require ZArith.

Module QayQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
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
Import QyH Qgf Qav5.
Import Qaj QbK Qm4 QUS QiU QsU Qom QtS Qpp Qa6.
Import Parameters SourceSemantics.
Lemma indexed_stack_writer {F} root(start:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped start ->YG ev ->forall site f args,YcE f=true ->YJ site f args ->
YcC root start(fun x=>Yd0 x ev rec bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex & Cur & Empty & St) & Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybw k 7 f((proj1(forallb_forall _ _))Ks f(YAd f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YD;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(YaK4 x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width);exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(Ye8U x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YeR0(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
exact(YeUu(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.

Import QawM.
Definition blob_effect:=QawM.blob_effect.
Definition Yedg:=QawM.Yedg.
Local Opaque guestAst.
End QayQ.

Module Q4u.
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
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Import Qm4.
Import lemmas.
Import Qaj QG QiU QyH QUS Qdu Qm7 QtS QayQ Qbq.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Definition Ytv:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Const(n2w 5)].
Definition Yfss(e:exp 64):exp 64:=panLang.Load One(Op asm.Add[e;panLang.Const(n2w 32)]).
Definition YHw:=Yfss(Ya7(strlit "ev")112).
Definition balance_tail:prog 64:=match Yh guestFn_op_selfbalance with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example balance_shape:Yh guestFn_op_selfbalance=Seq Ytv(DecCall(strlit "a")One(strlit "get_account")[YHw]balance_tail).
Proof. reflexivity. Qed.
Lemma Y7h {F}(s t:state 64 F)ev r addr:
mapped s ->YD s ev ->(forall i,List.In i Y3P ->addr<>(ev+n2w i)%w) ->
evaluate(Ytv,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Sep Run;destruct mark_slot_programs as(Calls & Globals).
pose proof(YAI Ytv s ev(Ydv Y5Y)Y3P addr(proj1 M)Ev
(Yyb _ _ Globals) (YvH _ _ Calls)eq_refl Sep)as Safe.
exact(YgH Ytv s addr(proj1 M)Safe(Ytv,s)(reached_root _ _)eq_refl r t Run).
Qed.
Lemma YazK {F}(s:state 64 F)ev msg target vs:
mapped s ->YG ev ->YD s ev ->Yj s ev 112=Word msg ->Yj s msg 32=Word target ->
extra.OPT_MMAP(eval s)[YHw]=Some vs ->vs=[ValWord target].
Proof.
intros M Fr Ev Ptr Field;pose proof(YNt s _ _ _(Ydy s _ ev 112 Ev)(Yca s ev 112 M Fr ltac:(lia)eq_refl)Ptr)as Msg.
change(eval s(Ya7(strlit "ev")112)=Some(ValWord msg))in Msg.
unfold YHw,Yfss;cbn[extra.OPT_MMAP eval];rewrite Msg;cbn[extra.OPT_MMAP];
change(match mem_load One(msg+(n2w 32+n2w 0))%w(memaddrs s) (memory s) (structs s)with Some v=>Some[v]|None=>None end=Some vs ->vs=[ValWord target]).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(memory s(msg+n2w 32)%w=Word target)in Field;rewrite Field;intros[= <-];reflexivity|discriminate].
Qed.
End Q4u.

Module Qank.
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
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Import Qm4.
Import Qaj QG QiU QyH QUS Qdu Qm7 QtS QayQ Qbq.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Import Qa7 Qan Qai QbG Qaw Q4u.
 
Theorem YbPA {F} root(start s t:state 64 F)ev msg target r
(P:state 64 F->Prop):
reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YG ev ->
w2n msg+40<=scratchStart ->Yj s ev 112=Word msg ->Yj s msg 32=Word target ->
(forall x,P x ->YD x ev) ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall stmt x y o fuel,Yd9(effect_function YcE fuel)stmt=true ->
mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaU o ->P y) ->
(forall en z v,reached root start(Yh guestFn_get_account)en ->
Ya en(strlit "addr")target ->P en ->
evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->
P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ytv,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(Phrase Ytv s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good || contradiction. }
pose proof(Phrase Ytv s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YP _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yj mid ev 112=Word msg).
{ unfold Yj;rewrite(Y7h s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yj mid msg 32=Word target).
{ unfold Yj;rewrite(Y7h s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YHw]balance_tail)in *.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YHw])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(YazK mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YHw](Yh guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as <- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YP _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yhw(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End Qank.

Module QEZ.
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
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo Qah ProtectedGlobal QbU Qae.
Import QdO.
Import Qak QeN QiY Qjt QjE QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QbF Qkt Qbr Qag.
Import Qi6 QjP Qh9.

Import QdN QO3 QQX.
Import Qma Qeg.
Import QT2 QUi.
Import QQ4 QUr QQY QzD.
Import Qjp QjL Qq7.
Import QN4 QoK QAC Q8F QGr Qgb.
Import Qk5 QajH Q06 QDE QdX QdS.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import QbK QaF Qce Qm3 QAB Qb1 Qbq.
Import Qca.
Import QLO QAj.
Import Qkc Qeq QHv QJR.
Import Qk7 Qc6 Qaf Qau Qa5 Qcy Qbj.
Import QFV QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF QhH Qel QaK Qay.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import Qaaw QFU Qvk Qcf Qpf.
Import QsG Qp2 QbA.

Import Qbc QK1 QaS Qad Qb8.
Import QR8 Qa1 Qdi Qjf Qfq QyZ QcW.
Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF QbS QeJ.
Import Q96 QDb Qku Qgw Qaw Qcc Qbh Qia QpG QbE QcL Qai QG Qaa Qaj QQ QaH.
Import Qxg QeX Qsl.
Import SourceSemantics.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QhU Qxo.
Import Qcc.

Import QFV.
Import Qni QdO Qjg.
Import Qd6 QyW QVD QcW.
Import QUN QGC QN4 QHe.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qcf QdX Qpf QjE QoK QaV.
Import QeN QiY QaE.

Import Q06 QjA.
Import QSr QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt Qk5 QCq.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX Q19 Qac6.
Import QiZ Qet QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi Qa2 QbV QBl QBF Qom Qae QbL Qiu Qd9 Qbe Qbv QabM Qaje Q95 Qxl QgM QlG Qa3 Qbr QHj Qjf Qia QpG Qfq Qxp QjM QBq Qkp.
Import QhS QbQ Qer QB3 Qon QRW QsG Qb8.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS QeX.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QBD ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QakS QafM QbQ.
Import QPe QkT QoB Qac Qag Qaky Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QbS QnQ QcK QoL Qap QiP QgB Qbl QR8.
Import Q9s QxG Qko Qmh QqM Q07 Qj7 QaS.
Import Qakj QkG QdW QaV QN QT QJ Qah Qce QaE Qaa Qab Qao Q61 Qr1.
Import Qsl QamK QzG Qj3 QeX Qf7 QOF QQ Qkw.
Open Scope N_scope.
Import QagX Qp1 Q4k QajJ QTj Qakk QiU QaaR QaK Qor Qbq QbZ QaN Qxg.
Import Qca Qa1 Qbp Qox QiT QaC Qgx.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qatx QFp QQu QaaR QiU.

Import Qam QU QJ QT QN QaC QQ Qac QCW QTS Qwn Qdr Qbp QaK Qa1 Qgx QBO Qaa QdE Qca.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qbw QdE Qit QaL Qiy Qek QaQ.
Import QjF QcP Qbo QbU.


Import QgR QeL Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.

Import QO3 QQX.

Import QT2 QUi.
Import QUr.
Import Qjp QjL Qq7.

Import QajH.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qm3 QAB.

Import QLO QAj.
Import Qkc Qeq QHv QJR.
Import Qk7 Qc6 Qau.
Import QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QajV Qahf QBL QfF.
Import QHg QHm QGN QJx Qpl Qdw QIS QlM.
Import Qaaw QFU.




Import Qkv.
Import QbE Qai.

Import QdQ Qdr QfX.
Import Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qf2.
Import QsH QNH.


Import Q1E Q2y QiL.
Import QabU Qfi QkN QfZ Qbc Qdl Qik QaI QmG QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds Qd0 QabS Q8E QKv QGK QvE QMh Qac5 QOt QmM QsO Qack.
Import QTg Qlm Q2n QcD Q2o QwH QjT QLZ QIe QwF QJm.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QhU Qxo.


Import QFV.
Import Qni Qjg.
Import Qd6 QyW QVD.
Import QUN QGC QN4 QHe.
Import Qvk.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QK1 Qjz Qaq Qjt QAC Q8F QGr QBm QDE QdS QdX Qpf QjE QoK.
Import QeN QiY.

Import Q06 QjA.
Import QSr.
Import Qbb QaT QaA Qa9 QaG QdL.
Import QQt Qk5 QCq.

Import Qab4 QZq QxX.
Import QiZ Qet Qt3 QMF.
Import QakF Qahi QBl QBF Qom Qae QbL Qiu Qd9 Qbe QabM Qaje Q95 Qxl QgM QlG Qbr QHj QpG Qfq Qxp QBq Qkp.
Import QhS Qer QB3 QRW QsG.
Import Qaco QeO QhH Qel QsS.
Import Qpu Qgb Qak Qa0.
Import QU QY Qhz QcZ Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qri QaM Qbu Qci Qcv QAe Qa8 Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf QbA Qgn Qaj QZ QiX QbF QnL QG QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW QBD ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import QPe QkT QoB Qag Qaky Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QbS QcK QoL Qap QiP QgB Qbl QR8.
Import Q9s QxG Qko Qmh QqM Q07 Qj7 QaS.
Import Qakj QkG QdW QaV QN QT QJ Qah Qce QaE Qaa Qab Qao Q61 Qr1.
Import Qsl QamK QzG Qj3 QeX Qf7 QOF QQ Qkw.
Import QagX Qp1 Q4k QajJ QTj QiU QaaR QbZ QaN Qxg.
Import Qca Qbp Qox QiT QaC Qgx.
Import QjR QkZ Qbv QbV QxF Qbh Qcc QaK Qay QaH.
Import Qcy.
Import Q2N Qbq QiV Qcf QcW Qdi Qpb Qcj QIK QTV.
Import Qku QXP QKc Qb8 QnQ.
Import Qzr Qia QDb Qa1 QeJ Qjf.
Import QhE Qyh QRg.
Import QyZ Q96 Qgw Qakk.
Import QL4 QI4 Qor Qbj.
Import Qadj QZS QuN QaR QmP QGu.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QoI QSC QBw QbQ Qaw QcL.
Import QoT QEB QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3 Qac.
Local Opaque Yi guestAst evaluate dispatcher.


Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qfb.
Import Qcv QAe Qa8 QeK QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi QnL.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import QtZ QAM QBJ QgW Qcj QBD Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh.
Import Qgf QalE.
Import Qamu QiP.
Import QO9.
Import QRm.
Import Qaky.
Import Qov.

Import Qbw Qbp QdE Qit Qiy Qek QaQ.
Import QjF QcP Qbo QbU.


Import QgR Qam Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.
Import QzF.
Import QE6.
Import Qx9 Qqe Qv8.
Import Qm3 Qb1.
Import Qca.
Import QLO.
Import QHv QJR.
Import Qk7 QcL Qai Qc6 QbE QG Qaf Qau Qaj Qcy Qbj.
Import QcY Qji.
Import QWo QCC.

Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc.
Import QaoB.
Import Qaos QML Qgg.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QiX QgB Qj4 QaL QbF Qkc QAB.

Import QeG QBe Qwn Qks.

Import QPe.
Import Quv.

Import Qri Ql4 Qa0 QvP QEy QxT.

Import QbZ QaN QxF.
Import Q9s QxG Qko Qmh Q07 Qj7.
Import Qakj QkG QdW Qah Qce Qao Q61 Qr1.
Import QzG.
Import Qakk.


Import QmC.
Import QdN QO3 QQX.

Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qeq.

Import QajH.
Import QNL.
Import QMD QyP Qsg QHr Qr9.
Import QajV Qahf QBL QfF.
Import QHg QHm QGN QJx Qpl Qdw QIS QlM.
Import Qaaw QFU.



Import QDb Qku Qa1 Qdi QyZ.
Import Qkv.

Import QajJ Q96 QamK QTj QaoC.
Import Qqp QKo QkT.


Import Qxg.
Import QdQ Qdr QfX Qgn QaP.
Import Qex.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay Qf2.
Import QsH QJ QNH.


Import Q1E Q2y QiL.
Import QabU Qfi QkN QfZ Qak QU Qap Qdl Qik QaI QY Qa7 QmG QaX QaC QN QT QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds Qd0 QabS Q8E QKv QGK QvE QMh Qac5 QOt QmM QsO Qack.
Import QTg Qlm Q2n QcD Q2o QwH QjT QLZ QIe QwF QJm.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QhU Qxo.
Import Qcc Qbh.

Import QFV.
Import Qni Qjg.
Import Qd6 QyW QVD QcW Qkw.
Import QUN QGC Qpu QN4 QHe QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qpf Qgb QjE QoK QaV.
Import QeN QiY.

Import Q06 QjA.
Import QSr QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt QCq.

Import Qab4 ProtectedGlobal Q1w Q8s Q19 Qac6.
Import QiZ QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi QBl QBF Qae QbL Qat Qiu QQ QabM Qaje Q95 QgM QlG Qbr Qia QpG Qfq QBq Qkp.
Import QZ Qab Qaa QB3 Qon QRW QsG Qb8.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS QaH.
Import Qamt Qaot Qafx QWz Qj3 Qv6.
Import QbA Qp2.
Import QagM QaF QFK Qae0 Qa2 Qbq QcK QeL Qaim Qqk Qqs QZq QHj.
Import Qjf.

Import QxX Qaw QbQ QkZ Qnv Qh1 Qkb Qxp QjM Qer Qbv QaJ Qbc QhF Qom QhS Qa3.
Import QCD QoB.
Import Qajf QeX QacI Qk5.

Import MessageFields Qm4 Ql3 QdO QMG QlO QdX QaE Qcf.
Import Qaou Qeg Qjn QanE.
Import QoH QBE Qet.
Import Qxl QjR QaM QbV.
Import Qn9 Qav QeV.
Import Qd9 Qafr Q3M Qaoy.

Import QagX Qp1 Q4k QFp QcE QaB QbK Qbl Qbg.
Import QRJ Qj6 Qpp QtS Qaab Qag Qbe QG2 Qln Qci QjN.
Import Qxq Qbu.
Local Opaque Yi guestAst evaluate dispatcher.


Import Qvf QzR.
Import Qmj Qid.
Import Qfb.
Import Qbu Qcv QAe Qa8 QeK QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi QnL.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import QtZ QAM QBJ QgW Qcj QBD Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh.
Import Qgf QalE.
Import Qamu QiP.
Import QO9.
Import QRm.
Import Qaky.
Import Qov.

Import QdE Qit Qiy Qek QaQ.
Import QjF QcP Qbo.


Import QgR Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.
Import QzF.
Import QE6.
Import Qx9 Qqe Qv8.
Import Qm3 Qb1.

Import QLO.
Import QHv QJR.
Import Qk7 QcL Qai Qc6 QbE Qau Qaj Qcy.
Import QcY Qji.
Import QWo.

Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QiX QgB Qj4 QaL QAB.

Import QeG QBe Qwn Qks.

Import QPe.
Import Quv.

Import Qri Ql4 Qa0.

Import QbZ QaN QxF.
Import Q9s QxG Qko Qmh Q07 Qj7.
Import Qakj QkG QdW Q61 Qr1.
Import QzG.
Import Qakk.


Import QmC.
Import QdN QO3 QQX.

Import QT2 QUi.
Import QUr QAj.
Import Qjp Qq7.

Import QajH.
Import QNL.
Import QMD QyP Qsg QHr Qr9.
Import QajV Qahf QBL QfF.
Import QHg QHm QGN QJx Qpl QIS QlM.
Import Qaaw QFU.



Import QDb Qku Qdi QyZ.
Import Qkv.

Import QajJ Q96 QamK QTj QaoC.
Import Qqp QKo QkT.


Import Qxg.
Import Qdr QfX Qgn.
Import Qex.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay Qf2.
Import QsH QNH.


Import Q1E Q2y QiL.
Import QabU Qfi QkN QfZ Qdl Qik QaI Qa7 QmG QaX QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds Qd0 QabS Q8E QKv QGK QvE QMh Qac5 QOt QmM QsO Qack.
Import QTg Qlm Q2n QcD Q2o QwH QjT QLZ QIe QwF QJm.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QhU Qxo.


Import QFV.
Import Qni Qjg.
Import Qd6 QyW QVD Qkw.
Import QUN QGC Qpu QN4 QHe.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qpf Qgb QjE QoK.
Import QeN QiY.

Import Q06 QjA.
Import QSr QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt QCq.

Import Qab4 Q1w Q8s Q19 Qac6.
Import QiZ QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi QBl QBF Qae QbL Qat Qiu QabM Qaje Q95 QgM QlG Qia QpG Qfq QBq Qkp.
Import QZ Qab QB3 Qon QRW QsG Qb8.
Import Qaco QiU Qsl QeO QhH QR8 Qgw Qel QsS QaH.
Import Qamt Qaot Qafx QWz Qj3 Qv6.
Import QbA Qp2.
Import QagM QFK Qae0 QcK QeL Qaim Qqs QZq QHj.
Import Qjf.

Import QxX Qaw QbQ QkZ Qnv Qh1 Qkb Qxp QjM Qer Qbv QaJ Qbc QhF Qom QhS Qa3.
Import QCD QoB.
Import Qajf QeX QacI Qk5.

Import MessageFields Qm4 Ql3 QdO QMG QlO QdX QaE Qcf.
Import Qaou Qeg QRJ Qjn QanE.
Import QoH QBE Qet.
Import Qxq Qxl QjR Qbe QaM Qci.
Import Qn9 Qav Qj6 QeV Qpp QtS Qaab.
Import Qd9 Qln Qafr Q3M Qaoy QjN.
Import QG2.
Import QagX Qp1 Q4k QQu QcE QaB Qbl Qbg.

Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QY.
Import QdQ QxT Qam.
Import QvP Qgg QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qac QaC.

Import QaV.
Import Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.

Import QFp Q3J.
Import Qaof QTs QLv.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qavc Qke QWA QahJ QUu.
Local Opaque Yi guestAst evaluate dispatcher.

Import QabB Q7p Qke.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YyM {F} root(start s z:state 64 F)op fname hbody ret:
(exists n,YfR(n2w op)dispatcher=Some(n,Some(handler_leaf(fname)))) ->
FLOOKUP Yi(fname)=Some([], (hbody,One)) -> code s=Yi ->Ya s(strlit "op")(n2w op) ->
reached root start dispatcher s -> evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->
exists en t value,reached root start(hbody)en /\
Yl en=Yl s /\evaluate(hbody,en)=(Some(panSem.Return value),t) /\Yl z=Yl t.
Proof.
intros Route Fn C O At Run.
destruct Route as(n & R).
pose proof(YEN _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YkK _ _ _ R s O)as(_ & Same & _);rewrite Same in Run.
destruct(Yp5 _ _ _ _ _ _ Run)as(vs & p & ls & sh & val & t & [= <-] & L & Body & Post).
assert(Tick:clock s<>0).
{ pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(fname)[](hbody)ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _ <-;reflexivity]].
Qed.
Lemma YyL {F} root(start s z:state 64 F)op fname hbody exn:
(exists n,YfR(n2w op)dispatcher=Some(n,Some(handler_leaf(fname)))) ->
FLOOKUP Yi(fname)=Some([], (hbody,One)) -> code s=Yi ->Ya s(strlit "op")(n2w op) ->
reached root start dispatcher s -> evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->
exists en t,reached root start(hbody)en /\
Yl en=Yl s /\evaluate(hbody,en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t.
Proof.
intros Route Fn C O At Run.
destruct Route as(n & R).
pose proof(YEN _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YkK _ _ _ R s O)as(_ & Same & _);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yi(fname) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Entry:QJ.entry_call s(fname)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=hbody).
{ assert(Look:lookup_code(code s)(fname)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yai _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(hbody,en))as[[res|]u]eqn:Body in Run;
[destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+ exact(conj eq_refl(conj Body eq_refl)).
Qed.

 
Definition Yz4:list N:=[71;49;59;63;60;84;93].
Definition Ytm(op:N):decl 64:=match op with
|71=>guestFn_op_selfbalance|49=>guestFn_op_balance|59=>guestFn_op_extcodesize|63=>guestFn_op_extcodehash
|60=>guestFn_op_extcodecopy|84=>guestFn_op_sload|_=>guestFn_op_tstore end.
Definition Ye78(op:N):mlstring:=match op with
|71=>strlit "op_selfbalance"|49=>strlit "op_balance"|59=>strlit "op_extcodesize"|63=>strlit "op_extcodehash"
|60=>strlit "op_extcodecopy"|84=>strlit "op_sload"|_=>strlit "op_tstore" end.






Lemma YEX op:List.In op Yz4 ->exists n,YfR(n2w op)dispatcher=Some(n,Some(handler_leaf(Ye78 op))).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];eexists;reflexivity. Qed.
Lemma YEW op:List.In op Yz4 ->FLOOKUP Yi(Ye78 op)=Some([], (Yh(Ytm op),One)).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.








 



 
End QEZ.

Module Qatl.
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
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo Qah ProtectedGlobal QbU Qae.
Import QdO.
Import Qak QeN QiY Qjt QjE QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QbF Qkt Qbr Qag.
Import Qi6 QjP Qh9.

Import QdN QO3 QQX.
Import Qma Qeg.
Import QT2 QUi.
Import QQ4 QUr QQY QzD.
Import Qjp QjL Qq7.
Import QN4 QoK QAC Q8F QGr Qgb.
Import Qk5 QajH Q06 QDE QdX QdS.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import QbK QaF Qce Qm3 QAB Qb1 Qbq.
Import Qca.
Import QLO QAj.
Import Qkc Qeq QHv QJR.
Import Qk7 Qc6 Qaf Qau Qa5 Qcy Qbj.
Import QFV QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF QhH Qel QaK Qay.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import Qaaw QFU Qvk Qcf Qpf.
Import QsG Qp2 QbA.

Import Qbc QK1 QaS Qad Qb8.
Import QR8 Qa1 Qdi Qjf Qfq QyZ QcW.
Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF QbS QeJ.
Import Q96 QDb Qku Qgw Qaw Qcc Qbh Qia QpG QbE QcL Qai QG Qaa Qaj QQ QaH.
Import Qxg QeX Qsl.
Import SourceSemantics.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QhU Qxo.
Import Qcc.

Import QFV.
Import Qni QdO Qjg.
Import Qd6 QyW QVD QcW.
Import QUN QGC QN4 QHe.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qcf QdX Qpf QjE QoK QaV.
Import QeN QiY QaE.

Import Q06 QjA.
Import QSr QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt Qk5 QCq.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX Q19 Qac6.
Import QiZ Qet QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi Qa2 QbV QBl QBF Qom Qae QbL Qiu Qd9 Qbe Qbv QabM Qaje Q95 Qxl QgM QlG Qa3 Qbr QHj Qjf Qia QpG Qfq Qxp QjM QBq Qkp.
Import QhS QbQ Qer QB3 Qon QRW QsG Qb8.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS QeX.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QBD ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QakS QafM QbQ.
Import QPe QkT QoB Qac Qag Qaky Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QbS QnQ QcK QoL Qap QiP QgB Qbl QR8.
Import Q9s QxG Qko Qmh QqM Q07 Qj7 QaS.
Import Qakj QkG QdW QaV QN QT QJ Qah Qce QaE Qaa Qab Qao Q61 Qr1.
Import Qsl QamK QzG Qj3 QeX Qf7 QOF QQ Qkw.
Open Scope N_scope.
Import QagX Qp1 Q4k QajJ QTj Qakk QiU QaaR QaK Qor Qbq QbZ QaN Qxg.
Import Qca Qa1 Qbp Qox QiT QaC Qgx.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qatx QFp QQu QaaR QiU.

Import Qam QU QJ QT QN QaC QQ Qac QCW QTS Qwn Qdr Qbp QaK Qa1 Qgx QBO Qaa QdE Qca.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qbw QdE Qit QaL Qiy Qek QaQ.
Import QjF QcP Qbo QbU.


Import QgR QeL Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.

Import QO3 QQX.

Import QT2 QUi.
Import QUr.
Import Qjp QjL Qq7.

Import QajH.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qm3 QAB.

Import QLO QAj.
Import Qkc Qeq QHv QJR.
Import Qk7 Qc6 Qau.
Import QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QajV Qahf QBL QfF.
Import QHg QHm QGN QJx Qpl Qdw QIS QlM.
Import Qaaw QFU.




Import Qkv.
Import QbE Qai.

Import QdQ Qdr QfX.
Import Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qf2.
Import QsH QNH.


Import Q1E Q2y QiL.
Import QabU Qfi QkN QfZ Qbc Qdl Qik QaI QmG QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds Qd0 QabS Q8E QKv QGK QvE QMh Qac5 QOt QmM QsO Qack.
Import QTg Qlm Q2n QcD Q2o QwH QjT QLZ QIe QwF QJm.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QhU Qxo.


Import QFV.
Import Qni Qjg.
Import Qd6 QyW QVD.
Import QUN QGC QN4 QHe.
Import Qvk.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QK1 Qjz Qaq Qjt QAC Q8F QGr QBm QDE QdS QdX Qpf QjE QoK.
Import QeN QiY.

Import Q06 QjA.
Import QSr.
Import Qbb QaT QaA Qa9 QaG QdL.
Import QQt Qk5 QCq.

Import Qab4 QZq QxX.
Import QiZ Qet Qt3 QMF.
Import QakF Qahi QBl QBF Qom Qae QbL Qiu Qd9 Qbe QabM Qaje Q95 Qxl QgM QlG Qbr QHj QpG Qfq Qxp QBq Qkp.
Import QhS Qer QB3 QRW QsG.
Import Qaco QeO QhH Qel QsS.
Import Qpu Qgb Qak Qa0.
Import QU QY Qhz QcZ Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qri QaM Qbu Qci Qcv QAe Qa8 Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf QbA Qgn Qaj QZ QiX QbF QnL QG QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW QBD ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import QPe QkT QoB Qag Qaky Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QbS QcK QoL Qap QiP QgB Qbl QR8.
Import Q9s QxG Qko Qmh QqM Q07 Qj7 QaS.
Import Qakj QkG QdW QaV QN QT QJ Qah Qce QaE Qaa Qab Qao Q61 Qr1.
Import Qsl QamK QzG Qj3 QeX Qf7 QOF QQ Qkw.
Import QagX Qp1 Q4k QajJ QTj QiU QaaR QbZ QaN Qxg.
Import Qca Qbp Qox QiT QaC Qgx.
Import QjR QkZ Qbv QbV QxF Qbh Qcc QaK Qay QaH.
Import Qcy.
Import Q2N Qbq QiV Qcf QcW Qdi Qpb Qcj QIK QTV.
Import Qku QXP QKc Qb8 QnQ.
Import Qzr Qia QDb Qa1 QeJ Qjf.
Import QhE Qyh QRg.
Import QyZ Q96 Qgw Qakk.
Import QL4 QI4 Qor Qbj.
Import Qadj QZS QuN QaR QmP QGu.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QoI QSC QBw QbQ Qaw QcL.
Import QoT QEB QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3 Qac.
Local Opaque Yi guestAst evaluate dispatcher.


Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qfb.
Import Qcv QAe Qa8 QeK QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi QnL.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import QtZ QAM QBJ QgW Qcj QBD Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh.
Import Qgf QalE.
Import Qamu QiP.
Import QO9.
Import QRm.
Import Qaky.
Import Qov.

Import Qbw Qbp QdE Qit Qiy Qek QaQ.
Import QjF QcP Qbo QbU.


Import QgR Qam Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.
Import QzF.
Import QE6.
Import Qx9 Qqe Qv8.
Import Qm3 Qb1.
Import Qca.
Import QLO.
Import QHv QJR.
Import Qk7 QcL Qai Qc6 QbE QG Qaf Qau Qaj Qcy Qbj.
Import QcY Qji.
Import QWo QCC.

Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc.
Import QaoB.
Import Qaos QML Qgg.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QiX QgB Qj4 QaL QbF Qkc QAB.

Import QeG QBe Qwn Qks.

Import QPe.
Import Quv.

Import Qri Ql4 Qa0 QvP QEy QxT.

Import QbZ QaN QxF.
Import Q9s QxG Qko Qmh Q07 Qj7.
Import Qakj QkG QdW Qah Qce Qao Q61 Qr1.
Import QzG.
Import Qakk.


Import QmC.
Import QdN QO3 QQX.

Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qeq.

Import QajH.
Import QNL.
Import QMD QyP Qsg QHr Qr9.
Import QajV Qahf QBL QfF.
Import QHg QHm QGN QJx Qpl Qdw QIS QlM.
Import Qaaw QFU.



Import QDb Qku Qa1 Qdi QyZ.
Import Qkv.

Import QajJ Q96 QamK QTj QaoC.
Import Qqp QKo QkT.


Import Qxg.
Import QdQ Qdr QfX Qgn QaP.
Import Qex.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay Qf2.
Import QsH QJ QNH.


Import Q1E Q2y QiL.
Import QabU Qfi QkN QfZ Qak QU Qap Qdl Qik QaI QY Qa7 QmG QaX QaC QN QT QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds Qd0 QabS Q8E QKv QGK QvE QMh Qac5 QOt QmM QsO Qack.
Import QTg Qlm Q2n QcD Q2o QwH QjT QLZ QIe QwF QJm.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QhU Qxo.
Import Qcc Qbh.

Import QFV.
Import Qni Qjg.
Import Qd6 QyW QVD QcW Qkw.
Import QUN QGC Qpu QN4 QHe QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qpf Qgb QjE QoK QaV.
Import QeN QiY.

Import Q06 QjA.
Import QSr QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt QCq.

Import Qab4 ProtectedGlobal Q1w Q8s Q19 Qac6.
Import QiZ QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi QBl QBF Qae QbL Qat Qiu QQ QabM Qaje Q95 QgM QlG Qbr Qia QpG Qfq QBq Qkp.
Import QZ Qab Qaa QB3 Qon QRW QsG Qb8.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS QaH.
Import Qamt Qaot Qafx QWz Qj3 Qv6.
Import QbA Qp2.
Import QagM QaF QFK Qae0 Qa2 Qbq QcK QeL Qaim Qqk Qqs QZq QHj.
Import Qjf.

Import QxX Qaw QbQ QkZ Qnv Qh1 Qkb Qxp QjM Qer Qbv QaJ Qbc QhF Qom QhS Qa3.
Import QCD QoB.
Import Qajf QeX QacI Qk5.

Import MessageFields Qm4 Ql3 QdO QMG QlO QdX QaE Qcf.
Import Qaou Qeg Qjn QanE.
Import QoH QBE Qet.
Import Qxl QjR QaM QbV.
Import Qn9 Qav QeV.
Import Qd9 Qafr Q3M Qaoy.

Import QagX Qp1 Q4k QFp QcE QaB QbK Qbl Qbg.
Import QRJ Qj6 Qpp QtS Qaab Qag Qbe QG2 Qln Qci QjN.
Import Qxq Qbu.
Local Opaque Yi guestAst evaluate dispatcher.


Import Qvf QzR.
Import Qmj Qid.
Import Qfb.
Import Qbu Qcv QAe Qa8 QeK QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi QnL.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import QtZ QAM QBJ QgW Qcj QBD Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh.
Import Qgf QalE.
Import Qamu QiP.
Import QO9.
Import QRm.
Import Qaky.
Import Qov.

Import QdE Qit Qiy Qek QaQ.
Import QjF QcP Qbo.


Import QgR Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.
Import QzF.
Import QE6.
Import Qx9 Qqe Qv8.
Import Qm3 Qb1.

Import QLO.
Import QHv QJR.
Import Qk7 QcL Qai Qc6 QbE Qau Qaj Qcy.
Import QcY Qji.
Import QWo.

Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QiX QgB Qj4 QaL QAB.

Import QeG QBe Qwn Qks.

Import QPe.
Import Quv.

Import Qri Ql4 Qa0.

Import QbZ QaN QxF.
Import Q9s QxG Qko Qmh Q07 Qj7.
Import Qakj QkG QdW Q61 Qr1.
Import QzG.
Import Qakk.


Import QmC.
Import QdN QO3 QQX.

Import QT2 QUi.
Import QUr QAj.
Import Qjp Qq7.

Import QajH.
Import QNL.
Import QMD QyP Qsg QHr Qr9.
Import QajV Qahf QBL QfF.
Import QHg QHm QGN QJx Qpl QIS QlM.
Import Qaaw QFU.



Import QDb Qku Qdi QyZ.
Import Qkv.

Import QajJ Q96 QamK QTj QaoC.
Import Qqp QKo QkT.


Import Qxg.
Import Qdr QfX Qgn.
Import Qex.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay Qf2.
Import QsH QNH.


Import Q1E Q2y QiL.
Import QabU Qfi QkN QfZ Qdl Qik QaI Qa7 QmG QaX QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds Qd0 QabS Q8E QKv QGK QvE QMh Qac5 QOt QmM QsO Qack.
Import QTg Qlm Q2n QcD Q2o QwH QjT QLZ QIe QwF QJm.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QhU Qxo.


Import QFV.
Import Qni Qjg.
Import Qd6 QyW QVD Qkw.
Import QUN QGC Qpu QN4 QHe.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qpf Qgb QjE QoK.
Import QeN QiY.

Import Q06 QjA.
Import QSr QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt QCq.

Import Qab4 Q1w Q8s Q19 Qac6.
Import QiZ QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi QBl QBF Qae QbL Qat Qiu QabM Qaje Q95 QgM QlG Qia QpG Qfq QBq Qkp.
Import QZ Qab QB3 Qon QRW QsG Qb8.
Import Qaco QiU Qsl QeO QhH QR8 Qgw Qel QsS QaH.
Import Qamt Qaot Qafx QWz Qj3 Qv6.
Import QbA Qp2.
Import QagM QFK Qae0 QcK QeL Qaim Qqs QZq QHj.
Import Qjf.

Import QxX Qaw QbQ QkZ Qnv Qh1 Qkb Qxp QjM Qer Qbv QaJ Qbc QhF Qom QhS Qa3.
Import QCD QoB.
Import Qajf QeX QacI Qk5.

Import MessageFields Qm4 Ql3 QdO QMG QlO QdX QaE Qcf.
Import Qaou Qeg QRJ Qjn QanE.
Import QoH QBE Qet.
Import Qxq Qxl QjR Qbe QaM Qci.
Import Qn9 Qav Qj6 QeV Qpp QtS Qaab.
Import Qd9 Qln Qafr Q3M Qaoy QjN.
Import QG2.
Import QagX Qp1 Q4k QQu QcE QaB Qbl Qbg.

Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QY.
Import QdQ QxT Qam.
Import QvP Qgg QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qac QaC.

Import QaV.
Import Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.

Import QFp Q3J.
Import Qaof QTs QLv.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qavc Qke QWA QahJ QUu.
Local Opaque Yi guestAst evaluate dispatcher.

Import QabB Q7p Qke QEZ.
Local Opaque Yi guestAst evaluate dispatcher.


 
Definition Yapf:list N:=[85;255].
Definition Yt8(op:N):decl 64:=match op with 85=>guestFn_op_sstore |_=>guestFn_op_selfdestruct end.
Definition Yg7o(op:N):mlstring:=match op with 85=>strlit "op_sstore" |_=>strlit "op_selfdestruct" end.








Lemma YSC op:List.In op Yapf ->exists n,YfR(n2w op)dispatcher=Some(n,Some(handler_leaf(Yg7o op))).
Proof. intros[<-|[<-|[]]];eexists;reflexivity. Qed.
Lemma YSB op:List.In op Yapf ->FLOOKUP Yi(Yg7o op)=Some([], (Yh(Yt8 op),One)).
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.





Lemma YkSH {F}(x z o:state 64 F)root stack ev rec tail l bs tx msg fence first a e r:
YuS[96;104]a e=true ->nested_frames root stack((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first x ->evaluate(panLang.Store a e,x)=(r,z) ->YaU r ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros Sq N(Lx & Cx & Ox)Run Flow.
pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaJ _ _ _ N)as((Fe & _) & _).
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B0 & _).
refine(YbeX x z o root stack ev rec tail l bs tx msg fence first N(proj2(Ybi _ _ _ _ Run))D B0 _ Lx Cx Ox).
intros addr Aw;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j & J & E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.







 
End Qatl.

Module Qata.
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
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Import Q2A QUY QauE QBl Qcf Qni.
Import QsG QpG Qjf Qgw Qp2 Qpf QV7 Qbe QdC.
Import SourceSemantics.
Import QsU QaxX QawN Q4t Qvn Qdq QiM QpA Qom QavI Qj6 QaS Qaj Qau Qah.


 
Import Qadj QZS Qaw3.
 
Definition YaUZ(f:mlstring):=division_boundary f ||bool_decide(f=strlit "u256_addmod") ||bool_decide(f=strlit "calculate_blob_gas_price").
Definition YaGN op:=YvU YaUZ 5 op.




Import QZS QhE Qk5 Q6P Qel QhH QTx Qb8 Qdq QiU QCW QaK.
 
Lemma YhDw input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec a v ws site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->
FLOOKUP(globals s)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n a ->
YaUZ f=true ->YJ site f args ->YcC Yz s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros D start Root Fr Gap Cls Ws Fa B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold YaUZ,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Stack|Div]|Mul]|Add]|Blob].
- exact(YBk Yz s ev rec a v Ms Fr Gap Cls site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_divmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(YajU input ctxt s0 k divide_words _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yg3 YJm Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Ba & Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y4n x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(YET x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YET x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+ rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_mulmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(YajU input ctxt s0 k multiply_mod _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yg3 YJm Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Ba & Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y4n x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(YET x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YET x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+ rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_addmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(YajU input ctxt s0 k add_mod _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yg3 YJm Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Ba & Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y4n x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(YET x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YET x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+ rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yh guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_calculate_blob_gas_price)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(YajU input ctxt s0 k blob_price _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yg3 YJm Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Ba & Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y4n x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(YET x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YET x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+ rewrite(Keep a Fa);exact Old.
Qed.


 
Theorem Ybbs input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a ws op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->YaGN op=true ->eval s Yan=Some(ValWord op) ->
YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->Yen ev rec a ->
FLOOKUP(globals s)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n a ->
cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Check Fetch Fr Gap Cls Hand Ws Fa Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Body Good.
unfold YaGN,YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yis Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YEN _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YkK _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(YtX Yz s P Transport _(Yoq _ _ P Transport YaUZ
(fun site f args B H=>YhDw input ctxt s0 k s ev rec a(memory s a)ws site f args D Root Fr Gap Cls Ws Fa B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(YP _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Lemma YhDB input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec l ws site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)Yg3=Some(ValWord ws) ->
YaUZ f=true ->YJ site f args ->YcC Yz s(fun x=>placeP x ev rec l)site f args.
Proof.
intros D start Root Fr Gap Ws B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold YaUZ,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Stack|Div]|Mul]|Add]|Blob].
- exact(Y1I Yz s ev rec l Ms Fr Gap site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_divmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(YajU input ctxt s0 k divide_words _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yg3 YJm Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Pl & L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y4n x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(YET x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YET x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+ rewrite(YET x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_mulmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(YajU input ctxt s0 k multiply_mod _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yg3 YJm Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Pl & L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y4n x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(YET x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YET x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+ rewrite(YET x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_addmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(YajU input ctxt s0 k add_mod _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yg3 YJm Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Pl & L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y4n x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(YET x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YET x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+ rewrite(YET x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yh guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_calculate_blob_gas_price)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(YajU input ctxt s0 k blob_price _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yg3 YJm Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Pl & L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y4n x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(YET x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YET x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+ rewrite(YET x z ev Fr K 88 ltac:(lia));exact L88.
Qed.

Theorem Ydh9 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l ws op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->YaGN op=true ->eval s Yan=Some(ValWord op) ->
YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)Yg3=Some(ValWord ws) ->
placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Check Fetch Fr Gap Ws Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>placeP x ev rec l).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Body Good.
unfold YaGN,YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yis Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YEN _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YkK _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(YtX Yz s P Transport _(Yoq _ _ P Transport YaUZ
(fun site f args B H=>YhDB input ctxt s0 k s ev rec l ws site f args D Root Fr Gap Ws B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(YP _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import QuN QcM Qnz QaR QeX QeJ Qfq QbS QGu.
 
Theorem YhDD input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->YaGN op=true ->YYo op=true ->
eval a Yan=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(Yz,a)=(None,out) ->
(forall owns,YZ a bs tx msg fence first owns ->YZ out bs tx msg fence first owns) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call Tables C.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
destruct(Y3B input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof C as(owns & Rt & _).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
rewrite Bs in B;injection B as <-.
change(w2n Yy)with scratchStart in Hi.
apply(YcGK a out root stack ev rec tail l bs tx msg fence first N Live Tables).
- exact(proj2(YRA input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
exact(Ybbs input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hand W ltac:(lia)(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.

Import QsU Qvn Qdq QiM Qdj Qih QQ QG QN QT Qaj Qau QJ Qad Qae.
Import Parameters.
Import QLs QBl QUY QeL Qer Qd6 Qni QawM Qi6 QdX Qcf Qa2 Qom QiU QY Qap QZ Qbq Qbv Qab Qaa Qac Qag Qak Qay Qam QU Qah ProtectedGlobal QaE QaK Qa1 Qaf QaV Qbp Qar Qca QaP Qbz Qci Qao.

Import Qash.
 
Theorem Yauz input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec op ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->YaGN op=true ->
eval s Yan=Some(ValWord op) ->YG ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya0 s ev rec ->FLOOKUP(globals s)Yg3=Some(ValWord ws) ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n ws+640<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Site Check Fetch Fr Rec Gap St Ws Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(YcOG s t ev rec _(w2n ws+640)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(Yis Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>YbVC s x ev rec(w2n ws+640)).
intros z r Run Good.
refine(Ybo4 Yz s P
(fun x y D0 _ _=>Ydl9 s x y ev rec(w2n ws+640)D0)YaUZ _ Ms 5 op
(YaY s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx & Kx & Wx)Enter Body Flow.
unfold YaUZ,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Basic|Div]|Mul]|Add]|Blob].
- destruct(YCm Yz s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached Yz s(Yh guestFn_u256_divmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YajU input ctxt s0 k divide_words en u o D(Yn _ _ _ _ _ _ Site Inside)Body Flow)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yg3 YJm Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;unfold Yj;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold YD in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached Yz s(Yh guestFn_u256_mulmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YajU input ctxt s0 k multiply_mod en u o D(Yn _ _ _ _ _ _ Site Inside)Body Flow)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yg3 YJm Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;unfold Yj;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold YD in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached Yz s(Yh guestFn_u256_addmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YajU input ctxt s0 k add_mod en u o D(Yn _ _ _ _ _ _ Site Inside)Body Flow)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yg3 YJm Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;unfold Yj;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold YD in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yh guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached Yz s(Yh guestFn_calculate_blob_gas_price)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YajU input ctxt s0 k blob_price en u o D(Yn _ _ _ _ _ _ Site Inside)Body Flow)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yg3 YJm Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;unfold Yj;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold YD in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.

Import QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qaq Qjz.
 
Theorem Yfq7 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->YaGN op=true ->YYo op=true ->
eval a Yan=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
destruct(Y3B input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
rewrite Bs in B;injection B as <-.
change(w2n Yy)with scratchStart in Hi.
destruct(Ydh9 input ctxt s0 k a out ev rec l ws op D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(Yauz input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_ & Keys & Wint).
pose proof(proj2(YRA input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
 
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yef a p b len ->forall x,YA b len x ->
w2n ws+640<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:YAO a p r)by(destruct I as[E|I];[injection E as <- <-;exact(Yev a ev rec Act)|exact(Yev a p r(Tl p r I))]).
destruct(YF1 a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
unfold YA in Cw;split;lia. }
apply(YQP a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X].
+ destruct(YIC a ev rec hp x(Yev a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
+ pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:Yls ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(Ybbs input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
Qed.

Import QSr Qh5 QX0 Qayp Qbf.
 
Lemma YbTX {F}(s t:state 64 F)bs tx msg fence first owns P lo:
YZ s bs tx msg fence first owns ->YZ s bs tx msg fence first P ->
P(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YZ t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Low Kh BG TG Dom Be Keep.
pose proof(Yp6 s bs tx msg fence first owns P Ro Rp)as RU.
pose proof RU as(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Rest).
apply(Yd4 t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
apply(YaDG s t bs tx msg fence first hp hp _ RU H);
[unfold Yo in *;rewrite Kh;exact H|exact A|lia|exact BG|exact TG|exact Dom|exact Be|].
intros old fresh warm B T W Gr a[C|[C|[C|(r & b & len & I & S & Cell)]]];apply(Keep hp H);unfold YA in *;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Stride & Live);destruct(Ycu s hp _ _ _ _ Live Base Stride b len S)as(L & Size & End);try lia.
all:pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len(or_intror Pfx)S)as Away;unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.

 
Theorem YhDF input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->YaGN op=true ->YYo op=true ->
eval a Yan=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(Yz,a)=(None,out) ->
(exists P,YZ a bs tx msg fence first P /\P(n2w 88)(w2n bs+80-88)) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P & Rp & Pfx)C.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(Ycz a ev rec Sx)as Low.
destruct(Y3B input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in B;injection B as <-.
destruct(Yauz input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
apply(YhDD input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first D Site Check Priced Fetch M N Live Call);[|exact C].
intros owns Ro.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _).
change(w2n Yy)with scratchStart in Hi.
apply(YbTX a out bs tx msg fence first owns P(w2n ws+640)Ro Rp Pfx Fit);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros hp Hp x X Y;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-;exact(Wint x X ltac:(lia)).
Qed.
End Qata.

Module Qatb.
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
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo Qah ProtectedGlobal QbU Qae.
Import QdO.
Import Qak QeN QiY Qjt QjE QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QbF Qkt Qbr Qag.
Import Qi6 QjP Qh9.

Import QdN QO3 QQX.
Import Qma Qeg.
Import QT2 QUi.
Import QQ4 QUr QQY QzD.
Import Qjp QjL Qq7.
Import QN4 QoK QAC Q8F QGr Qgb.
Import Qk5 QajH Q06 QDE QdX QdS.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import QbK QaF Qce Qm3 QAB Qb1 Qbq.
Import Qca.
Import QLO QAj.
Import Qkc Qeq QHv QJR.
Import Qk7 Qc6 Qaf Qau Qa5 Qcy Qbj.
Import QFV QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF QhH Qel QaK Qay.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import Qaaw QFU Qvk Qcf Qpf.
Import QsG Qp2 QbA.

Import Qbc QK1 QaS Qad Qb8.
Import QR8 Qa1 Qdi Qjf Qfq QyZ QcW.
Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF QbS QeJ.
Import Q96 QDb Qku Qgw Qaw Qcc Qbh Qia QpG QbE QcL Qai QG Qaa Qaj QQ QaH.
Import Qxg QeX Qsl.
Import SourceSemantics.
Import QdQ Qdr Qac Qat QfX Qgn QaP.
Import QmM Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QhU Qxo.
Import Qcc.

Import QFV.
Import Qni QdO Qjg.
Import Qd6 QyW QVD QcW.
Import QUN QGC QN4 QHe.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qcf QdX Qpf QjE QoK QaV.
Import QeN QiY QaE.

Import Q06 QjA.
Import QSr QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt Qk5 QCq.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX Q19 Qac6.
Import QiZ Qet QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi Qa2 QbV QBl QBF Qom Qae QbL Qiu Qd9 Qbe Qbv QabM Qaje Q95 Qxl QgM QlG Qa3 Qbr QHj Qjf Qia QpG Qfq Qxp QjM QBq Qkp.
Import QhS QbQ Qer QB3 Qon QRW QsG Qb8.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS QeX.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QtZ QAM QBJ QgW QBD Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh.
Import Qgf QalE.
Import Qamu QiP.
Import Q9s QxG Qko Q07 Qj7.
Import Qakj QkG.
Import Qsl QzG Qkw.


Import Qatx QaaR.
Import QBO QdE.
Import QaH.
Import Qcy.
Import Q2N Qdi Qpb Qcj QIK QTV.
Import QXP QKc.
Import Qzr Qia.
Import Qyh QRg.

Import QI4 Qor.
Import QmP.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QoI QSC QBw QcL.
Import QoT QEB QCr.
Import QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s.
Import QO9.
Import QRm.
Import Qaky.
Import QqM QBm QCq Q61 Qov Qr1 QR8.

Import QDb QcY Qji QzD.
Import Qmh QWo.

Import QLP Qn1 QmT QlF QjC Qj5 QLN Qcl Qdc QdW.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QyZ QoL QiX QgB Qj4 Qq7 QaL Qa7 QAB.

Import QeG QBe Qwn Qdr Qks QaX.

Import QPe.
Import Quv.

Import Qri Ql4 Qa0.

Import QbZ QaN QxF.
Import Qku Qakk QOF.

Import Qxo QTi QwF Qyr QTg QOA Qds QaI.

Import QajJ Q96 QamK QaoC.
Import Qqp QKo QkT.


Import Qxg.
Import Qamt Qaot Qafx QWz Qj3 Qv6.
Import QbA.
Import QagM QFK Qae0 QcK Qaim Qqs QZq QHj.


Import QxX Qaw QbQ QkZ Qnv Qh1 Qkb Qxp QjM QhF QhS Qa3.
Import QCD QoB.
Import Qajf QacI.

Import MessageFields Qm4 Ql3 QdO QMG QlO.
Import Qaou Qjn QanE.
Import QoH QBE Qet.
Import Qxl QjR QaM.
Import Qn9 Qav QeV.
Import Qd9 Qafr Q3M Qaoy.


Import QRJ Qpp QtS Qaab QG2 Qln QjN.
Import Qxq Qbu.
Import QagX Qp1 Q4k QQu QcE QaB Qbl Qbg.


Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA QnT.
Import QjZ QbD QKa.
Import QdQ QxT.
Import QvP Qgg QbK.
Import QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qbj Qq1.
Import Qep.
Import QM0 Qox QiT Qh8.


Import Qbw QpY QbU Qkc.
Import Q7B Qok.
Import QahA.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QoZ QcZ QjL Qeq QaF.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import QOU Q1C QBN QafL Q4S QBM Qcc QBa.

Import QFp Q3J.
Import Qaof QTs QLv.
Import Qavc QWA QahJ QUu.
Import QabB Q7p Qke QEZ.
Import QdS QHe QiG QhI QGC QaJ QaC Qbc.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qax QasH QbV.
Import Q2A QauE.
Import QsG QpG Qjf Qgw Qp2 Qpf QV7 Qbe QdC.
Import QaxX QawN Q4t QpA QavI Qj6 QaS.

Import Qadj Qaw3.
Import QZS QhE Qk5 Q6P Qel QhH QTx Qb8 QCW.
Import QuN QcM Qnz QaR QeX QeJ Qfq QbS QGu.
Import QsU Qvn Qdq QiM Qdj Qih QQ QG QN QT Qaj Qau QJ Qad Qae.
Import QLs QBl QUY QeL Qer Qd6 Qni QawM Qi6 QdX Qcf Qa2 Qom QiU QY Qap QZ Qbq Qbv Qab Qaa Qac Qag Qak Qay Qam QU Qah ProtectedGlobal QaE QaK Qa1 Qaf QaV Qbp Qar Qca QaP Qbz Qci Qao.
Import Qash.
Import QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qaq Qjz.
Import QSr Qh5 QX0 Qayp Qbf.
Import Qatl Qata QTj.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Definition YbCh:list N:=[8;74].
Lemma YcfO(b:N):List.In b YbCh ->
YaGN(n2w b)=true /\YYo(n2w b)=true.
Proof. intros[<-|[<-|[]]];vm_compute;split;reflexivity. Qed.
End Qatb.

Module QaxY.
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
Import QBa QbV QvX.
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
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qakj Q07 Q61 Qf7 QqM QR8 QkG Qaa Qab QaE Qap Qad QaS Qcl QiU.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 



Import extra.
Import option.
Import QhL QU QbU Qak QY.
Local Transparent evaluate.
 
Lemma YdYe {F}(z x:state 64 F)rec w:
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Ya z(strlit "snapshot")w ->
evaluate(Ytn,z)=(None,x) ->globals x=globals z /\forall a,a<>(rec+n2w 24)%w ->memory x a=memory z a.
Proof.
intros Cur Snap E;unfold Ytn in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[eval ?u(Yfl _ _)]=>rewrite(Ydy u _ _ 24 Cur)in E end.
cbn[eval]in E;unfold Ya in Snap;rewrite Snap in E;cbn[ValWord flatten]in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem)as[m|]eqn:Store end;[|discriminate E].
injection E as <-.
split;[reflexivity|intros addr Sep];apply(YBi addr(rec+n2w 24)%w[Word w] (memaddrs z) (memory z)m);[split;[exact Sep|exact I]|exact Store].
Qed.
Local Opaque evaluate.

 
Theorem YlfC {F}(z x:state 64 F)ev rec w:
mapped z ->mapped x ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Ya z(strlit "snapshot")w ->
evaluate(Ytn,z)=(None,x) ->YG ev ->w2n rec+104<=w2n ev ->Ycp z ev rec ->
(forall a,YdW z ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a /\w2n a<w2n ev)) ->
Ycp x ev rec /\(forall a,YdW x ev a ->YdW z ev a) /\
forall j,(j=8 \/j=88 \/j=232) ->memory x(ev+n2w j)%w=memory z(ev+n2w j)%w.
Proof.
intros Mz Mx Cur Snap Run Fr Gap Pk Where.
destruct(YdYe z x rec w Cur Snap Run)as(G & Keep).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R24:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,YdW z ev a ->memory x a=memory z a).
{ intros a A;apply Keep;intro E;subst a;destruct(Where _ A)as[E|[E|(Lo & _)]];
[apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by lia;lia|apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by lia;lia|rewrite R24 in Lo;lia]. }
split;[|split].
- apply(YmX z x ev rec Pk(Yzc z x Mz Mx));[intros low L;unfold YaG in *;rewrite G;exact L|exact Kp].
- intros a A;exact(Y30 z x ev rec a Pk Kp A).
- intros j J;apply Keep;intro E;apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by(destruct J as[->|[->| ->]];lia);destruct J as[->|[->| ->]];lia.
Qed.
End QaxY.

Module QaXR.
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
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbs QaB Qgh QhY QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S QbQ Qet.
Import QNr QN1 QfY.
Import Qaz Qhk QKZ Q0n QZy QrT QeR QayL.
Import Qaaf QajS Qahe.
Theorem YfhK {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:
YG child ->YG root ->mapped s ->YfD s child rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->Ya s(strlit "addr")addr ->YbzR s child ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
ordered_message_handles t bs msg.
Proof.
intros Fr Root M Live Handles Addr Supported Run.
pose proof Live as(_ & _ & _ & _ & aa & bb & R & _).
pose proof(YbSk s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Supported Run)as(_ & _ & _ & _ & a0 & b0 & Rt & _).
set(tab:=Y8(memory s)child 168)in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Yca s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybo s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(At:YfD en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Ynw s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_ & _ & _ & (Av & Sv) & a & b & Tables & Rest).
assert(Field:Yj en msg 152=Word tab)by(change(Yj s msg 152=Word tab);change(Y8(memory s)child 168=Y8(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybo).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
apply(YaHD fin t bs msg(f_equal(@Yx _)FrT)).
exact(Yfic en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Handles Field M eq_refl eq_refl eq_refl SetCall).
Qed.
End QaXR.

Module Qb25.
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


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QauD QaoL Qet QbQ.
Import Qiw Qaul Qatt.
Import QbF2 Qaaf QbA Qap.
Import Qahe QCX QaoA QaXR.
Lemma Yc0a {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YG root ->YlM s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Ya s name(ev+n2w 240)%w ->evaluate(YaCG name,s)=(None,t) ->YlM t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Root(Live & Ix & Handles)Word E.
pose proof(YdJs s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(YcW s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(Y4K s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Pen:YfD en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(Ynw s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
pose proof(YeIJ en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr)as W.
assert(K:YdQ en bs tx(ev+n2w 240)%w).
{ left;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart;lia. }
pose proof(Yd4s en z ev rec root bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w rv Fr Root M Pen(Yh2 s en bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)K Addr W Run)as(Iz & _).
pose proof(YfhK en z ev rec root bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w rv Fr Root M Pen Handles Addr W Run)as Hz.
split;[exact Pt|split;[exact(Yh2 z t bs pl rows n bo arr tx log builder msg fence first Iz(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))|exact(YaHD z t bs msg(f_equal(@Yx _)Frame)Hz)]].
Qed.
End Qb25.

Module Qan0.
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


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QauD QaoL Qet QbQ.
Import Qiw Qaul Qatt.
Import Qadi Qjb Qci Qbu Qay QQ.
Definition price_site(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost")|_=>false end.
Definition price_callees:=Eval vm_compute in grow_preparation 18(source_callees(Yn0 244)++source_callees(Yn0 250)).
Definition Ybwi f:=existsb(fun g=>bool_decide(f=g))price_callees.
Example price_spine_checked:forallb(YaE price_site Ybwi)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition price_prefix op:=before_mark price_site(Yn0 op).
Definition YaMr op(p:prog 64):=arithmetic_read_only(arithmetic_reader 5)p ||match p with
|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=YaCG(Ygx op))
|_=>false end.
Definition YbCQ f:=arithmetic_reader 12 f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2").
Example price_prefix_checked op:op=244 \/op=250 ->
checked_binding_spine price_site Ybwi(Yn0 op)=true /\
fallthrough_check(YaMr op)YbCQ(price_prefix op)=true /\
keeps_operand_on_descent(Ygx op)(YaMr op)(price_prefix op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
End Qan0.

Module QdqH.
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


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QauD QaoL Qet QbQ.
Import Qiw Qaul Qatt.
Import QbF2 Qaaf QbA Qap.
Import Qahe QCX QaoA QaXR.
Import Qb25 Qan0 Qbe.
Theorem YhI7 {F} op(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let J:=fun x=>YlM x ev rec root bs pl rows n bo arr tx log builder msg fence first in
J s ->Ya s(Ygx op)(ev+n2w 240)%w ->evaluate(price_prefix op,s)=(None,t) ->J t.
Proof.
intros Op M Fr Root Geo J Js Word Run.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->J x ->J y).
{ intros x y E;apply(Ypj x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
destruct(price_prefix_checked op Op)as(_ & Checked & Keeps).
refine(YctQ(price_prefix op)s J(Ygx op)(ev+n2w 240)%w Same(YaMr op)YbCQ _ _ _ Checked Keeps s t(reached_root _ _)Js Word Run).
- intros q Q x y At Px Key E;apply orb_true_iff in Q as[Read|Warm].
+ pose proof(Ydf _(YbP 5)q Read x y None(YN _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(Ypj x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+ assert(Orig:q=YaCG(Ygx op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;exact(Yc0a x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E).
- intros site f args Q Here x body ls rt rv y At Px Key Enter E.
unfold YbCQ in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+ destruct Enter as(vs & _ & Look & _);pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbP 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(Ypj x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+ apply bool_decide_spec in Charge;eapply YbHp;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+ apply bool_decide_spec in Cost;eapply YbHp;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
End QdqH.

Module QavP.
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


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QauD QaoL Qet QbQ.
Import Qiw Qaul Qatt.
Import QbF2 Qaaf QbA Qap.
Import Qahe QCX QaoA QaXR.
Import Qb25 Qan0 Qbe.
Import QdqH Qci Qadi QNI.
Theorem Yktj {F} op(s x:state 64 F)goal ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
YlM s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(Ygx op)(ev+n2w 240)%w ->
reached(Yn0 op)s goal x ->price_site goal=true ->YlM x ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site Ybwi price_spine_checked _(proj1(price_prefix_checked op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfW _ _ _ _ _ Path)as(t & Run & Mem).
pose proof(YhI7 op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(Ypj t x ev rec root bs pl rows n bo arr tx log builder msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QNI.reached_byte_order _ _ _ _ At)|exact Jt].
Qed.
End QavP.

Module Qaw4.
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
Import QbE QNK Qsr Qgf.
Theorem Yi9I {F}(s t:state 64 F)rv lower bs pl rows n bo arr tx log builder msg fence first:
let L:=fun u=>Yav6 u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>Yee u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->L s ->
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->~Yazf a ->L a ->G b /\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
(~Yav8 a op) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
forall x,driver_prefix s x ->reached driver s Ycc x /\ G x /\(Yal Yap x=true -> L(dec_clock x)).
Proof.
intros L G M Start Finish Other Run Time x Past.
assert(Lf:forall u v:state 64 F,Yl v=Yl u ->L u ->L v).
{ intros u v E(R & ev & rec & Fr & Low & Gap & Stack);split.
- exact(YJR u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya0(Yl v)ev rec);now rewrite E]]]. }
induction Past as[|u v Past IH On Iter].
- split;[apply YasN|];split.
+ exact(YJR s(YcY s)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1 Start)).
+ intros _;exact(Lf s(dec_clock(YcY s))eq_refl Start).
- destruct IH as(At & R & Live);destruct(YeF u On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YBe _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(YaQ YI YU(dec_clock u))as(j & W).
destruct(Yi9H s lower bs pl rows n bo arr tx log builder msg fence first M Finish Other _ _ j Inside Iter W ltac:(lia) (Live On))as(Gv & Lv).
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
split;[exact Gv|intro Next;exact(Lf v(dec_clock v)eq_refl(Lv Next))].
Qed.
End Qaw4.

Module Qbca.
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
Import QdN QQX Qcf.
Import Qma Qeg.
Import Qgx QjR Qci Qbu QaM QjN.
Import Qh1 QnL QeN QO3 Qb1 QQ QQy QTa Qrq Qak QaF.
Import Qet QbQ.
Lemma YaXs {F}(s t:state 64 F)key f args ev cost:
Yrh f=Some cost ->mapped s ->YG ev ->YD s ev ->
Yw5 s t key f args ->Yab s ev ->Yab t ev.
Proof.
intros Price M Fr Ev(vs & p & ls & sh & val & z & Args & Look & Run & ->)B.
set(en:=set_locals ls(dec_clock s))in *.
change(Yab z ev).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold Yrh in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(Ybv4 en z ev _ M Fr Ev Run Logic.I B).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Ywr en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl & Mem).
assert(Header:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Mem;left;rewrite Yq by lia;lia).
apply(Yio s z ev);[now rewrite Gl|intros j J;apply Header;unfold Ymm in J;intuition lia|exact B].
Qed.
End Qbca.

Module QcFM.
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
Import QdN QQX Qcf.
Import Qma Qeg.
Import Qgx QjR Qci Qbu QaM QjN.
Import Qh1 QnL QeN QO3 QQ QQy QTa Qrq Qak QaF.
Import QSV Qat QeK.
Import Qb1 QWY Qbd.
Import Qy8 Qbca QbQ.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem YlVy {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->YG ev ->
Yab s ev ->Yg2 s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->Ya s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last /\
Yab u ev /\Yg2 u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\YoX s u ev /\globals u=globals s /\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YU9 Scan s t:=injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YU9 Scan s t.
- destruct p;try solve[YU9 Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(Yrh f)as[cost|]eqn:Price;[|YU9 Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in * end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yw5 s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(YV9 s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by exact(YP _ _ _ _ Call M).
pose proof(Ya2o operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YaXs s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind Buf)as Bmid.
destruct(IH rest mid last q consumed _ Next Mid Fr Bmid New At NextTo Body)as(u & fin & Reach & Eval & Data & Bu & Group & High & Gend & To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
End QcFM.

Module QcFN.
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
Import QdN QQX Qcf.
Import Qma Qeg.
Import Qgx QjR Qci Qbu QaM QjN.
Import Qh1 QnL QeN QO3 QQ QQy QTa Qrq Qak QaF.
Import QSV Qat QeK.
Import Qb1 QWY Qbd.
Import Qy8 Qbca QbQ.
Import Qgf.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem Yk29 {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->YG ev ->
(Yab s ev /\Yee s bs pl rows count bo arr tx log builder msg fence first) ->Yg2 s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->Ya s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last /\
(Yab u ev /\Yee u bs pl rows count bo arr tx log builder msg fence first) /\Yg2 u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\YoX s u ev /\globals u=globals s /\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YU9 Scan s t:=injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YU9 Scan s t.
- destruct p;try solve[YU9 Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(Yrh f)as[cost|]eqn:Price;[|YU9 Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in * end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yw5 s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(YV9 s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by exact(YP _ _ _ _ Call M).
pose proof(Ya2o operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YaXs s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(YYa s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as(u & fin & Reach & Eval & Data & Bu & Group & High & Gend & To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
Theorem Ylz9 {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YG ev ->(Yab s ev /\Yee s bs pl rows n bo arr tx log builder msg fence first) ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return ret),t) ->
exists u last,reached(Yh(Yaz op))s(YnY op)u /\
evaluate(YnY op,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last /\
(Yab u ev /\Yee u bs pl rows n bo arr tx log builder msg fence first) /\Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first a b /\YoX s u ev /\globals u=globals s /\Ya u(Ygx op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold YnY,YdGH.
destruct(scan_message_operands 8(Yh(Yaz op)))as[q price]eqn:Cut;cbn.
destruct(Yk29(Ygx op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as(u & last & R & E & Frame & Bu & G & Hi & Gl & Key).
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QcFN.

Module QcX5.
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
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag Qlo.
Import QFh QjR Qgx.
Import Qy8.
Import QcFM QbQ.
Import Qgf QcFN.
Theorem YhiF {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->YG root ->
(root=ev \/w2n ev+280<=w2n root) ->Ya0 s ev rec ->(Yab s ev /\Yee s bs pl rows n bo arr tx log builder msg fence first) ->Ybf s ev msg ->
YcZ s bs pl rows n bo arr tx log builder msg fence first root a b ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return ret),t) ->
exists u last,reached(Yh(Yaz op))s(YnY op)u /\
evaluate(YnY op,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last /\
Ya u(Ygx op)(ev+n2w 240)%w /\(Yab u ev /\Yee u bs pl rows n bo arr tx log builder msg fence first) /\Y7 u /\child_arena u rec /\Ya0 u ev rec /\Ybf u ev msg /\
YcZ u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(Ya5R s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(Ylz9 op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)
as(u & last & R & Body & Eq & Bu & (St & New) & High & Gl & Key).
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h & f & top & Ptr & Ord);exists h,f,top;split;[unfold YaL in *;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in *;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdfS s u ev root High Fr Above)as(KeepA & KeepB).
assert(Share:Ybf u root msg).
{ destruct G as(_ & (floor & A & B & _) & _);destruct New as(_ & (hp & Pa & Pb & _) & (At & Bt));unfold Ybf;split;congruence. }
exact(Ya5R u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QcX5.

Module Qch9.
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
Lemma YkL5 {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:
reached root start Ymh s ->mapped s ->YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya0 s child rec ->Yee s bs pl rows n bo arr tx log builder msg fence first ->YcZ s bs pl rows n bo arr tx log builder msg fence first child a b ->
YiE s(strlit "csnap"::Yfw) ->evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
exists en last out,reached root start(Yh guestFn_frame_start)en /\mapped en /\
Ya0 en child rec /\(Yee en bs pl rows n bo arr tx log builder msg fence first /\YcZ en bs pl rows n bo arr tx log builder msg fence first child a b) /\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return out),last) /\Yx t=Yx last /\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap(Ev & Cur & Empty & Stack)Ix G Keys Run.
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
exists en,last,out;split;[exact R|split;[exact Me|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]].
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
End Qch9.

Module QbOc.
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
Import Q4M Q8U.
Import Qaer QAA QlK QwQ Qv5 QrV QfF QeL QMe Qbv Qbe Qd1 Qao Qc5 QeO QbK QOC QdW.
Import QkT Qbtx QaP.
Definition Ycke(f:funname):=bool_decide(f=strlit "move_ether") || bool_decide(f=strlit "emit_transfer_log").
Local Example transfer_prefix_checked:YeM(arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f ||Ycke f)Yug=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfKF {F}(en z:state 64 F)ev msg r(P:state 64 F->Prop):
mapped en ->YD en ev ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->
(forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x,P x ->Yj x msg 104=Word(n2w 0)) ->
(forall site f args,Ycke f=true ->YJ site f args ->
YcC Yug(YBV en msg)P site f args) ->
P en ->evaluate(prologue,en)=(r,z) ->Yaf r ->P z.
Proof.
intros M Active Dom Link Move Code Actions Init Run Good.
pose proof(YUX en ev msg Active Dom Link)as Read.
set(st:=YBV en msg).
assert(Plan:YdX Yug st P Yug).
{ refine(YZN Yug st P _ _ Yug M Move _ _ transfer_prefix_checked).
- intros q Q x o y Here Px Ex Flow;pose proof(path_mapped _ _ _ _(M:mapped st)Here)as Mx.
destruct(evaluate_invariants _ _ _ _ Ex)as(D & _ & B & _);refine(Move x y Mx _ D B Px).
exact(Ydf prologue_reads(@Yaos F)q Q x y o(proj1 Mx)Ex).
- intros site f args K Here;apply orb_true_iff in K as[ReadFn|Write];[|exact(Actions site f args Write Here)].
intros x b ls rt o y Visit Px Enter Ex Flow.
pose proof(path_mapped _ _ _ _(M:mapped st)Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
destruct(evaluate_invariants _ _ _ _ Ex)as(D & _ & B & _);refine(Move x y Mx _ D B Px).
exact(Yaos f ReadFn vs b ls rt L(set_locals ls(dec_clock x))y o(proj1 Mx)Ex). }
assert(Pst:P st)by(exact(Move en st M eq_refl eq_refl eq_refl Init)).
rewrite evaluate_eqn in Run;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in Run;
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;unfold Ya7,Yfl in Read;rewrite Read in Run.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in Run.
change(match evaluate(Seq Yug YjT,st)with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals en)(strlit "msg")))u)end=(r,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yug,st))as[[out|]mid]eqn:Prefix.
- injection Run as <- <-;pose proof(Plan st _ mid(reached_root _ _)Pst Prefix Good)as Pmid.
eapply(Move mid);[exact(YP _ st _ _ Prefix M)|reflexivity|reflexivity|reflexivity|exact Pmid].
- pose proof(Plan st _ mid(reached_root _ _)Pst Prefix Logic.I)as Pmid.
destruct(evaluate(YjT,mid))as[o last]eqn:Tail;injection Run as -> <-.
assert(Named:Ya mid(strlit "msg")msg)by(exact(Ybl(strlit "msg")Yug eq_refl st mid _ Prefix Logic.I)).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
eapply(Move mid);[exact(YP _ st _ _ Prefix M)|exact(YcYR mid last msg r Named(Code mid Pmid)Tail)|exact D|exact B|exact Pmid].
Qed.
End QbOc.

Module Qb9Q.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QaxW QfB QY Qad Qae.

Open Scope N_scope.

Theorem YlBQ {F}(s t:state 64 F)ev l hp stop(P Q:word 64->Prop):
YFi s ev l hp P ->Yo t stop ->w2n hp<=w2n stop<=scratchStart ->
(forall a,Q a ->P a) ->
(forall off,off=0 \/off=8 \/off=16 ->Yj t l off=Yj s l off) ->
YFi t ev l stop Q.
Proof.
intros(data & n & cap & _ & _ & (Data & Len & Cap) & Shape & Bound & Low & High & End & Sep)Heap Room Sub Header.
exists data,n,cap;split;[exact Heap|split;[lia|split]].
- unfold YfF;rewrite !Header by lia;auto.
- split;[exact Shape|split;[exact Bound|split;[exact Low|split;[exact High|split;[exact End|]]]]];intros a Own;specialize(Sep a(Sub a Own));lia.
Qed.
End Qb9Q.

Module QcX6.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qap QQ QN QT QU QY Qm3 QZ QfF Qel Qb1 QbF QwQ Qad QaL Qab QaxW Qb9Q Qa2 Qah Qdu Qbq QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZf QfB.
Lemma YhaD {F}(s t:state 64 F)ev rec:
YG ev ->YYH s ev(w2n rec+104) ->
(forall a,Yen ev rec a ->memory t a=memory s a) ->
YYH t ev(w2n rec+104).
Proof.
intros Fr(l & data & n & cap & Field & Vec & Pos & Fit & Before & Span & End)Out.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(K:forall base off,(base=ev /\off=88) \/(base=l /\off<=16) ->
Yj t base off=Yj s base off).
{ intros base off Case;unfold Yj;apply Out;split.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Case as[(-> & ->)|(-> & Off)];cbn[List.In]in I;
repeat destruct I as[<-|I];try contradiction;
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Case as[(-> & ->)|(-> & Off)];
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists l,data,n,cap;rewrite(K ev 88 ltac:(auto));split;[exact Field|].
split;[unfold YfF;rewrite !K by(right;split;[reflexivity|lia]);exact Vec|].
exact(conj Pos(conj Fit(conj Before(conj Span End)))).
Qed.
Theorem YfVd {F}(s t:state 64 F)ev rec err rv:
mapped s ->Ybd s ->YG ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YYH s ev(w2n rec+104) ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->YYH t ev(w2n rec+104).
Proof.
intros M Empty Fr Ev Cur Live Err Run;apply(YhaD s t ev rec Fr Live);intros a Safe.
assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 M);apply(Yca s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
destruct Live as(l & data & n & cap & _ & _ & _ & _ & Lo & Span & End).
exact(proj2(proj2(YaPj s t ev rec err rv a _ M Empty(conj Ev(conj Cur eq_refl))ltac:(lia)Cells Safe Err Run))).
Qed.
Import QAA Qcf.
Theorem Yhg3 {F}(s t:state 64 F)ev rec rv:
YG ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YYH s ev(w2n rec+104) ->
evaluate(Y9g,s)=(Some(panSem.Return rv),t) ->YYH t ev(w2n rec+104).
Proof.
intros Fr Cur Live Run;apply(YhaD s t ev rec Fr Live);intros a Safe.
destruct(YIT s t rec rv Cur Run)as(_ & [Equal|(_ & Keep)]);
[now rewrite Equal|exact(Keep a(proj2 Safe))].
Qed.
End QcX6.

Module Qbpr.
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
Import Q4M Q8U.
Import Qaer QAA QlK QwQ Qv5 QrV QfF QeL QMe Qbv Qbe Qd1 Qao Qc5 QeO QbK QOC QdW.
Import QbOc QEJ QhH Qel.
Import QlO.
Import QZf QcX6.
Import Qa7.
Definition Ya0u(child a:word 64):=YaaX child a \/a=(child+n2w 112)%w.
Lemma YcCm child rec a:YG child ->w2n rec+104<=w2n child ->
Ya0u child a ->Yen child rec a /\w2n child<=w2n a.
Proof.
intros Fr Gap[Field| ->];[exact(Yaoa child rec a Fr Gap Field)|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
split;[split|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i In Eq;apply(f_equal w2n)in Eq;cbn[List.In]in In;
repeat destruct In as[<-|In];try contradiction;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section RegisteredStart.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybr F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step := (Yas4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YkEv(s:state 64 F)lower:=forall en,
reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
forall site f args x body ls rt r z,YFt f=true ->YJ site f args ->
reached prologue en site x ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->lower<=clock z ->step x z.

Definition YcNc(s:state 64 F)lower:=forall en,
reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
lower<=clock(snd(evaluate(prologue,en))) ->reg en ->
forall site f args x body ls rt r z,Ycke f=true ->YJ site f args ->
reached Yug(YBV en msg)site x ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->lower<=clock z ->reg x ->
(reg z /\forall a,watch a ->memory z a=memory x a) /\
forall owner rec,YD en owner ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
YYH z owner(w2n rec+104).

Theorem YkEw(track:Prop)(s t:state 64 F)child rec ret lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet \/Ya0u child a) ->
YD s child ->YG child ->Ybd s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->((YkEv s lower /\ ~track) \/
(watch(msg+n2w 104)%w /\Yj s msg 104=Word(n2w 0) /\Yj s child 112=Word msg /\YcNc s lower)) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->
(track ->YYH s child(w2n rec+104)) ->
reg t /\ (forall a,watch a ->memory t a=memory s a) /\ (track ->YYH t child(w2n rec+104)).
Proof.
intros M Owned Room Before Active Fr Empty Cur Low Gap Sites Run Time Init Seed.
assert(Scratch:forall q(x y:state 64 F)r,mapped x ->YatE x y ->evaluate(q,x)=(r,y) ->
(forall w,Ya0u child w ->memory y w=memory x w) ->step x y).
{ intros q x y r Mx Foot Ex High R.
destruct(Ya9f q x y r bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun w=>w2n w+8<=w2n packet)Mx Owned Room(fun _ H=>H)Foot Ex R)as(Ry & Words).
split;[exact Ry|intros w W;destruct(Before w W)as[B|B];[exact(Words w B)|exact(High w B)]]. }
set(Live:=fun x:state 64 F=>track ->YYH x child(w2n rec+104)).
set(G:=fun x:state 64 F=>reg x /\ (forall a,watch a ->memory x a=memory s a) /\ Live x).
assert(Initial:G s)by(split;[exact Init|split;[reflexivity|exact Seed]]).
assert(Same:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R & W & V);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|intro T;exact(YaZV x y child _(f_equal memory E)(V T))]. }
assert(Pass:forall x y,step x y ->(Live x ->Live y) ->G x ->G y).
{ intros x y Step Copy(R & W & V);destruct(Step R)as(End & Move);split;[exact End|split;[intros a A;exact(eq_trans(Move a A)(W a A))|exact(Copy V)]]. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->G x ->G y).
{ intros x y Mx Eq Dom Byte(R & W & V);pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
injection Eq as Mem Gl.
assert(H:table_heap_frame x y h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mx R Owned Room H _ _);now rewrite Gl|split;[intros;now rewrite Mem;apply W|intro T;exact(YaZV x y child _ Mem(V T))]]. }
destruct(YRV s t ret(proj1 M)Run)as(en & z & before & last & Entry & C & At & Path & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Men.
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->Yaf r ->G z).
{ intros r Ev Good;destruct Sites as[(Sites & Off)|(Watched & Zero & Link & Sites)].
2:{ assert(LinkEn:Yj en child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yj z child 112)Entry)Link)).
assert(Aen:YD en child)by(change(YD(Yl en)child);now rewrite Entry).
assert(Den:memaddrs en(child+n2w 112)%w)by(exact(Yca en child 112 Men Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ya7(strlit "ev")112)(Seq Yug YjT):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Yug YjT)(YBV en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YUX en child msg Aen Den LinkEn)|reflexivity]]. }
assert(Pre:reached prologue en Yug(YBV en msg))by(eapply reached_child;[exact Both|constructor]).
refine(YfKF en z child msg r G Men Aen Den LinkEn Move _ _(Same s en Entry Initial)Ev Good).
- intros x(_ & W & _);unfold Yj;rewrite(W _ Watched);exact Zero.
- intros site f args Q Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(YaN _ _ _ _ At)as PrologueTime;rewrite Run in PrologueTime;cbn[snd]in PrologueTime.
pose proof(proj1 Px:reg x)as Rx.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Pre(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)))as Nested.
pose proof(YaN _ _ _ _ Nested)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx)as((Ry & Keep) & Logs).
split;[exact Ry|split;[intros a A;exact(eq_trans(Keep a A)(proj1(proj2 Px)a A))|]].
intros _;apply(Logs child rec Aen);rewrite(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur. }
assert(Check:YdX prologue en G prologue).
{ refine(YZN prologue en G _ _ prologue Men Move _ _ reflected_prologue).
- intros q Q x o y Here Px Ex Flow;pose proof(path_mapped _ _ _ _ Men Here)as Mx.
destruct(evaluate_invariants _ _ _ _ Ex)as(D & _ & B & _);refine(Move x y Mx _ D B Px).
exact(Ydf prologue_reads(@Yaos F)q Q x y o(proj1 Mx)Ex).
- intros site f args K Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(path_mapped _ _ _ _ Men Visit)as Mx;apply orb_true_iff in K as[Read|Write].
+ pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
destruct(evaluate_invariants _ _ _ _ Ex)as(D & _ & B & _);refine(Move x y Mx _ D B Px).
exact(Yaos f Read vs b ls rt L(set_locals ls(dec_clock x))y o(proj1 Mx)Ex).
+ apply(Pass x y);[|intros _ T;contradiction|exact Px]. apply(Sites en At Entry site f args x b ls rt o y Write Here Visit Enter Ex Flow).
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ At(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)))as T.
rewrite Run,Ex in T;cbn[snd]in T;lia. }
apply(Check en r z(reached_root _ _) (Same s en Entry Initial)Ev);destruct r;[exact Good|contradiction]. }
assert(Work:G before /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before).
{ destruct Path as[(v & Ev & Done & E)|(err & handler & Ev & Err & E & Hcode & Catch)].
- split;[exact(Same z before E(Body _ Ev Logic.I))|].
split;[rewrite(f_equal(@globals _ _)E:globals before=globals z),(proj2(Yb7a en z _ C Ev)),(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur|].
change(mapped(Yl before));rewrite E;exact(YP _ _ _ _ Ev Men).
- destruct(Yg9 handler before err Hcode Err Catch)as(v & ls & u & rv & _ & Arg & Hand & Res).
set(h:=set_locals ls(dec_clock handler))in *.
assert(Eh:Yl h=Yl z)by exact E.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite Eh;exact(YP _ _ _ _ Ev Men)).
pose proof(Yb7a en z _ C Ev)as(A & K).
assert(Ah:YD h child)by(unfold YD;rewrite(f_equal(@globals _ _)Eh:globals h=globals z),A,(f_equal(@globals _ _)Entry:globals en=globals s);exact Active).
assert(Kh:FLOOKUP(globals h)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eh:globals h=globals z),K,(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur).
assert(Em:Ybd h)by(change(Ybd(Yl h));rewrite Eh;refine(YsF _ en z _ _ _ Ev);change(Ybd(Yl en));now rewrite Entry).
pose proof(YcPL h u child rec v rv Mh Em Ah Kh Fr Low Gap Arg Hand)as Foot.
pose proof(proj2(Ynl h u child rec v rv YqA handler_catalog_keys Mh Em Ah Kh Fr Gap Arg Hand))as Keep.
split;[apply(Same u before Res);apply(Pass h u);[exact(Scratch _ h u _ Mh Foot Hand
(fun w W=>Keep w(proj1(YcCm child rec w Fr Gap W))))|intros V H;exact(YfVd h u child rec v rv Mh Em Fr Ah Kh(V H)Arg Hand)|exact(Same z h Eh(Body _ Ev eq_refl))]|].
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YJQ h u child rec rv(proj1 Mh)Ah Kh Hand)))|].
change(mapped(Yl before));rewrite Res;exact(YP _ _ _ _ Hand Mh). }
destruct Work as(Gb & Kb & Mb);apply(Same last t End);apply(Pass before last);[|intros V H;exact(Yhg3 before last child rec ret Fr Kb(V H)Tail)|exact Gb].
destruct(YIT before last rec ret Kb Tail)as(Gl & Stores).
apply(Scratch Y9g before last(Some(panSem.Return ret))Mb);[|exact Tail|].
- split;[intros;now rewrite Gl|].
intros a LowA;destruct Stores as[E|(_ & Writes)];[now rewrite E|apply Writes;intro Eq;subst a].
destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
rewrite Yq in LowA by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros w W;destruct Stores as[E|(_ & Keep)];[now rewrite E|exact(Keep w(proj2(proj1(YcCm child rec w Fr Gap W))))].
Qed.






End RegisteredStart.
End Qbpr.

Module Qbrn.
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
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Example driver_arenas_checked:
forallb(YaE driver_mark YlE)(functions guestAst)=true /\
forallb(YaE driver_mark Yjl)(functions guestAst)=true /\
excludes_site driver_mark Yjl Yf2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example startup_checked:
excludes_site YB3 neutral startup=true /\check_live false startup=true /\YpF startup /\
keeps_key(strlit "ev")YaB9 startup=true /\keeps_key(strlit "cur_cont")YaB9 startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

Lemma Ybzw {F}(en mid:state 64 F)child rv:
mapped en ->YD en child ->evaluate(startup,en)=(Some(panSem.Return rv),mid) ->YD mid child.
Proof.
intros M A Run;destruct startup_checked as(_ & _ & _ & Key & _).
exact(eq_trans(Yao _ _(proj1 closed_active_frame)(startup,en)(proj1 M)Key _ _ Run)A).
Qed.
Lemma Yfaj {F}(en mid:state 64 F)rec rv:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(startup,en)=(Some(panSem.Return rv),mid) ->
FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros M Cur Run;destruct startup_checked as(_ & _ & _ & _ & Key).
exact(eq_trans(Yao _ _(proj2 closed_active_frame)(startup,en)(proj1 M)Key _ _ Run)Cur).
Qed.
Theorem Ye99 {F}(start en mid head:state 64 F)lower child rec rv:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->lower<=clock head ->Yl head=Yl mid ->
mapped en ->Ya0 en child rec ->YG child ->scratchStart<=w2n rec ->
w2n rec+104<=w2n child ->evaluate(startup,en)=(Some(panSem.Return rv),mid) ->
(forall a,YaaX child a ->memory mid a=memory en a) ->Yce head.
Proof.
intros M Base U P Head Cut Frame Me(Active & Cur & Empty & base & sp & cap & fp & top & B & S & C & Size & Limit & Floor & Fit & Top & Fp & Lo & Order & Hi)Fr Low Gap Run Cells.
destruct driver_arenas_checked as(A & I & Init).
destruct(YkX driver_mark start head driver lower A I eq_refl eq_refl Init ltac:(intros tag;destruct tag;reflexivity)
ltac:(intros;reflexivity)M Base U P eq_refl Head Cut)as(h & fp1 & top1 & (_ & Fp1 & _) & Arenas).
destruct startup_checked as(No & Marks & Safe & Ke & Kc).
assert(Start:YdS(w2n child)(globals en))by(exists fp,top;auto).
destruct(YXc startup en mid(w2n child)_(proj1 Me)No Marks Safe Start Run Logic.I)as(fp2 & top2 & Fp2 & Top2 & Ordered).
pose proof(f_equal(@globals 64 F)Frame:globals head=globals mid)as G.
rewrite G in Fp1;rewrite Fp2 in Fp1;injection Fp1 as <-.
assert(Em:Ybd mid)by(exact(YsF _ en mid _ _ Empty Run)).
assert(W:forall i,List.In i[8;16;232] ->Yj mid child i=Yj en child i).
{ intros i In;apply Cells;exists i;auto. }
exists child,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(Ya0(Yl head)child rec);rewrite Frame;change(Ya0 mid child rec).
split;[unfold YD;rewrite(Yao _ _(proj1 closed_active_frame)(startup,en)(proj1 Me)Ke _ _ Run);exact Active|].
split;[rewrite(Yao _ _(proj2 closed_active_frame)(startup,en)(proj1 Me)Kc _ _ Run);exact Cur|split;[exact Em|]].
exists base,sp,cap,fp2,top2;rewrite !W by(cbn;auto);unfold YbK in Arenas;intuition lia.
Qed.
End Qbrn.

Module Qb9R.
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
Import QmS QMG Qbrn Qqp QKo QkT QcK QbA Qam.
Local Opaque evaluate Yi guestAst.
Local Example child_start_cap:
excludes_site YB3 neutral(Yh guestFn_frame_start)=true /\
check_live false(Yh guestFn_frame_start)=true /\YpF(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem YdAT input ctxt s0 k head last child rec ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)head ->
mapped head -> Ya0 head child rec -> YG child -> w2n rec+104<=w2n child ->
YiL head(Y8(memory head)child 112) ->
evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->
Ya0 last child rec.
Proof.
intros D Root M(Ev & Cur & Em & Placed)Fr Gap Quiet Run.
split;[exact(Ybzw head last child ret M Ev Run)|split].
- exact(Yfaj head last rec ret M Cur Run).
- split;[exact(YsF _ head last _ _ Em Run)|].
apply(YaC0 head last child Placed).
+ intros a Field.
destruct(Yaoa child rec a Fr Gap Field)as(Away & High).
refine(proj2(YYN head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YD en child)by(change(YD(Yl en)child);now rewrite Frame).
set(msg:=QbA.Y8(memory head)child 112)in *.
assert(Ptr:Yj en child 112=panSem.Word msg).
{ change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact(QcK.Ybo head child 112). }
assert(Q:YiL en msg)by(change(YiL(Yl en)msg);now rewrite Frame).
refine(YdAS input ctxt s0 k en child msg a r t D
(Yn _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
* exact(N.le_trans _ _ _(proj1 Fr)High).
* destruct Field as(i & Off & Eq);right;exists i;split;[right|exact Eq].
destruct Off as[<-|[<-|[<-|[]]]];auto.
+ destruct Placed as(base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Floor & Order & Hi).
destruct child_start_cap as(Ex & Live & CapSafe).
assert(Init:YdS(w2n child)(globals head))by(exists fp,top;auto).
destruct(YXc _ head last _ _(proj1 M)Ex Live CapSafe Init Run Logic.I)
as(f & sp & Fptr & Sp & Range).
pose proof Fptr as Fpost.
change(FLOOKUP(globals last)YVV=Some(ValWord f))in Fptr.
rewrite(Yaze(Yh guestFn_frame_start)head last _(proj1 M)eq_refl Run)in Fptr.
unfold YVV in Fptr;rewrite Fp in Fptr;injection Fptr as <-.
exists fp,sp;intuition lia.
Qed.
End Qb9R.

Module QcFO.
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
Theorem Yi9V input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybm s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->
Yee s bs pl rows n bo arr tx log builder rootmsg fence first ->YcZ s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists head last out child cr,reached Ybm s(Yh guestFn_frame_start)head /\
YG child /\w2n child+280<=w2n ev /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
Yee head bs pl rows n bo arr tx log builder rootmsg fence first /\Yg2 head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b /\
evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yx t=Yx last /\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(YlW s -> YiL head(Y8(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run.
destruct(Yi9U input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(en & opened & child & _ & _ & Open & Active & Fr & SeparatedRanges & _ & _ & (cr & Low & Gap & Stack) & (Io & Rows) & ready & endcall & rv & After & AF & Scalars & Resumed & Last & HighReady & cm & Ptr & Csep & Room & Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yix opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF(conj Stack Rows))as(St & Gr).
destruct(YkL5 Ybm s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site After))Fr Low Gap St(YJR opened ready bs pl rows n bo arr tx log builder rootmsg fence first AF Io)Gr Scalars Resumed)as(head & last & out & R & Map & S & (Ihead & Gout) & Body & End & HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj SeparatedRanges(conj Low(conj Gap(conj Ihead(conj(conj S Gout)(conj Body(conj(eq_trans Last End)_))))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:Y8(memory head)child 112=cm).
{ unfold Y8;rewrite HighHead.
- unfold Yj in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(YalH ready head cm(w2n child)Room ltac:(lia));[rewrite(YbN _ _ _ _ R),(YbN _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End QcFO.

Module QcX7.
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
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import QQ Qaj Qaf Qau Qaa Qao QbO Qcu Qcm Qf1 QfC Qax QfE QcA Qae Qad Qc8 Qth Qah Qnq Qgf QQd QdL Qan.

Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Example start_heap_checks:
YjK[]startup=true /\YhO startup=true /\
excludes_site YlV Yl9 startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

Theorem Yljq input ctxt s0 k head last out bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)startup head ->
Yee head bs pl rows n bo arr tx log builder msg fence first ->
w2n YF<=w2n bs ->
evaluate(startup,head)=(Some(panSem.Return out),last) ->
(forall hp,Yo head hp ->w2n hp<=scratchStart ->
forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory head a) ->
Yee last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D Site Ix Floor Run Words.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(YzW head bs pl rows n bo arr tx log builder msg fence first Ix)
as(hp & old & fresh & warm & (H & Al & Lim & BT & TF & FM & Top & End & _) & _).
destruct start_heap_checks as(Marks & Pure & No).
destruct(Yhk startup head last(w2n hp)out C Marks Pure No
(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(stop & Ptr & Span).
assert(Range:Yf4 head).
{ exists hp;split;[exact H|split;[|exact(conj Lim Al)]].
change(w2n YF)with 2701132496 in Floor;unfold sourceBase;lia. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)
(startup,head)Site Pure _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite Ptr in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YbgZ head last bs pl rows n bo arr tx log builder msg fence first hp stop
Ix H Ptr Align Span _ _ Dom Byte(Words hp H Lim)).
- exact(Yao _ _(proj1 Qc8.block_pointer_after_init)(startup,head)C eq_refl _ _ Run).
- exact(Yao _ _(proj1 Qth.message_transaction_pointer)(startup,head)C eq_refl _ _ Run).
Qed.
End QcX7.

Module QcX8.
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
Import Qb9R QcFO QyH.
 
Theorem Yjar input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybm s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->
Yee s bs pl rows n bo arr tx log builder rootmsg fence first ->YcZ s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
YlW s ->
exists head last out child cr,
reached Ybm s(Yh guestFn_frame_start)head /\
YG child /\w2n child+280<=w2n ev /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
Yee head bs pl rows n bo arr tx log builder rootmsg fence first /\
Yg2 head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b /\
YiL head(Y8(memory head)child 112) /\
evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\
Yx t=Yx last /\ Ya0 t child cr /\
(Yee last bs pl rows n bo arr tx log builder rootmsg fence first ->
Yav6 t bs pl rows n bo arr tx log builder rootmsg fence first).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run Q.
destruct(Yi9V input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)
as(head & last & out & child & cr & R & Fr & Sep & Low & Gap & Ih & Live & Body & End & _ & Quiet).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site R)as At.
pose proof(YdAT input ctxt s0 k head last child cr out D At
(path_mapped _ _ _ _ M At) (proj1 Live)Fr Gap(Quiet Q)Body)as Placed.
pose proof(YhF last t child cr End Placed)as St.
exists head,last,out,child,cr.
split;[exact R|split;[exact Fr|split;[exact Sep|split;[exact Low|split;[exact Gap|]]]]].
split;[exact Ih|split;[exact Live|split;[exact(Quiet Q)|split;[exact Body|split;[exact End|split;[exact St|]]]]]].
intro Il;split;[|exists child,cr;auto].
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
pose proof(evaluate_invariants _ _ _ _ Body)as(Dl & _ & Bl & _).
apply(lookup_handles_data last t bs pl rows n bo arr tx log builder rootmsg fence first Il End).
- rewrite Dl,Dt,(YbN _ _ _ _ R);reflexivity.
- rewrite Bl,Bt,(reached_byte_order _ _ _ _ R);reflexivity.
Qed.
End QcX8.

Module QdqI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao Qaq6 QJ Qbv QN Qam.

Local Definition run_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.

Local Definition dispatch_callees:=
Eval vm_compute in call_closure 5000[](Qdc.callees YjT).
Local Definition Yepa f:=existsb(fun k=>bool_decide(f=k))dispatch_callees.

Local Example dispatch_before_run_checked:
forallb(YaE run_site Yepa)(functions guestAst)=true /\
reached_prefix_check run_site Yepa
(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)YjT=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem Yivx {F}(en caller:state 64 F)site args:
code en=Yi ->reached YjT en site caller ->
YJ site(strlit "run_precompile")args ->Yx caller=Yx en.
Proof.
intros Code Visit Called.
assert(Mark:run_site site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
destruct dispatch_before_run_checked as(Closed & Prefix).
refine(reached_prefix_sound run_site Yepa
(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)YjT en
(fun s=>Yx s=Yx en)
(fun s t Same Prior=>eq_trans Same Prior)_ _ Closed YjT Prefix
en site caller Code(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
rewrite(Ydf _(@YbP F 3)p Pure u t outcome
(YN _ _ Code _ _ At)Run);exact Prior.
- intros p f args0 Pure Called0 u body ls rt outcome t At Prior(vs & Args & Lookup & Tick)Run Flow.
pose proof(YN _ _ Code _ _ At)as Cu;rewrite Cu in Lookup.
change(Yx t=Yx en).
rewrite(YbP 3 f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
exact Prior.
Qed.
End QdqI.

Module Qbga.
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
Import Qak QkT QY Q8t QdqI Qac QmS QaE QQ QbF Qel.

 
Definition Ybwc {F} (head:state 64 F) (a:word 64) :=
forall site s args ls rt r t,
reached(Yh guestFn_frame_start)head site s ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call s(strlit "run_precompile")args YgL ls rt ->
Yx s=Yx head ->
evaluate(YgL,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
memory t a=memory s a.

Lemma Yixa {F}(head mid last:state 64 F)a r:
code mid=Yi ->
reached(Yh guestFn_frame_start)head YjT mid ->
Yx mid=Yx head ->Ybwc head a ->
evaluate(YjT,mid)=(r,last) ->YaU r ->
memory last a=memory mid a.
Proof.
intros C Site Data Word Run Flow.
set(P:=fun s:state 64 F=>memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;now rewrite(f_equal fst E:memory t=memory s). }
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
pose proof(Yivx mid s p args C At Here)as Before.
unfold P in *. rewrite(Word p s args ls rt rr t(Yn _ _ _ _ _ _ Site At)
Here Enter(eq_trans Before Data)Body Good);exact H. }
exact(Keep mid r last(reached_root _ _)eq_refl Run Flow).
Qed.

Theorem Yb7w {F}(head last:state 64 F)child rec ret a:
mapped head ->Ybd head ->YD head child ->
FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->
YG child ->w2n rec+104<=w2n child ->Yen child rec a ->
YiL head(QbA.Y8(memory head)child 112) ->
Ybwc head a ->
evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->
memory last a=memory head a.
Proof.
intros M Em Ev Cur Fr Gap Away Quiet Word Run.
refine(proj2(YYN head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
assert(Active:YD en child)by(change(YD(Yl en)child);now rewrite Frame).
set(msg:=QbA.Y8(memory head)child 112)in *.
assert(Ptr:Yj en child 112=panSem.Word msg).
{ change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact(QcK.Ybo head child 112). }
assert(Q:YiL en msg)by(change(YiL(Yl en)msg);now rewrite Frame).
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(YaJD en t child msg r C Active Ptr Q Good Body)as[(_ & Same)|(mid & final & Prefix & Msg & Same & Dispatch & End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yaor en t child msg r Active Ptr Body Good)as(Domain & _).
pose proof(YUX en child msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ya7(strlit "ev")112)(Seq Yug YjT):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Yug YjT)(YBV en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached(Yh guestFn_frame_start)head YjT mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory final).
rewrite(Yixa head mid final a r(YN _ _(proj1 M)_ _ Actual)Actual
(eq_trans Same(f_equal(@Yx _)Frame))Word Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow || contradiction.
Qed.
End Qbga.

Module Qbt2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao Qaq6 QJ Qbv QN Qam.

Import QhN Qnp QaP Qbi Qbz.

Local Definition names:=Eval vm_compute in call_closure 5000[](Qdc.callees YgL).
Local Definition allow f:=existsb(fun k=>bool_decide(f=k))names.
Local Definition off:=excludes_site YKP allow.

 
Local Definition guarded(p:prog 64):bool:=
match p with If _(Seq _(panLang.Return(panLang.Const _)))panLang.Skip=>true|_=>false end.
Local Fixpoint spine(p:prog 64):bool:=
if off p then true else match p with
| Seq a b=>spine a && spine b && (off b || guarded a)
| If _ a b=>spine a && spine b
| Call(Some(_,None))f _=>allow f
| _=>false end.
Local Example checked:
forallb(YaE YKP allow)(functions guestAst)=true /\
spine YgL=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Lemma unchanged {F} p(s t:state 64 F):
guarded p=true ->evaluate(p,s)=(None,t) ->t=s.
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

Local Lemma origin {F} p:spine p=true ->forall(s:state 64 F)q t,
code s=Yi ->reached p s q t ->YKP q=true ->t=s.
Proof.
pose proof(proj1 checked)as Closed.
induction p;intros Check st site fin C At Mark;cbn[spine]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(YaT _ _ Closed _ _ _ _ C Safe At);congruence];try discriminate Check;
destruct(Ya5 _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try reflexivity;
pose proof(Ye5 _ _ _ _ C Edge)as Cu;
repeat rewrite andb_true_iff in Check.
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ rewrite(IHp2 R _ _ _ Cu Tail Mark).
apply orb_true_iff in Prefix as[Bad|Good].
* pose proof(YaT _ _ Closed _ _ _ _ Cu Bad Tail);congruence.
* eapply unchanged;eassumption.
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ Closed _ _ _ _ _ _ C E Check)as No end.
pose proof(YaT _ _ Closed _ _ _ _ Cu No Tail);congruence.
Qed.

Theorem Yc16 {F}(en s:state 64 F)site f args:
code en=Yi ->reached YgL en site s ->YJ site f args ->
Yoh f=true ->s=en.
Proof.
intros Code Visit Called Name.
refine(origin _(proj2 checked)en site s Code Visit _).
destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];exact Name.
Qed.
End Qbt2.

Module Qblw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Import Qzo QCj LinRel Qa8n QaAC Qcr QdP QgM Qa3 QnU Qa2 QDn Qadn.

Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
 










 


 
Definition sg:exp 64:=Cmp asm.NotLower(kv "len")(Op asm.Add[kv "i";panLang.Const(n2w 64)]).






















Definition SP {F}(nw:word 64)(u:state 64 F):=
(forall v,FLOOKUP(locals u)(strlit "i")=Some v ->exists w,v=ValWord w /\w2n w<=w2n nw) /\
(forall v,FLOOKUP(locals u)(strlit "rem")=Some v ->exists w,v=ValWord w /\w2n w<64) /\
(forall v,FLOOKUP(locals u)(strlit "total")=Some v ->v=ValWord(n2w 64) \/v=ValWord(n2w 128)) /\
FLOOKUP(locals u)(strlit "len")=Some(ValWord nw).
Lemma SP_locals {F} nw(s u:state 64 F):locals u=locals s ->SP nw s ->SP nw u.
Proof. intros L;unfold SP;rewrite L;exact(fun x=>x). Qed.
















Definition SI {F} nw(q:prog 64)(u:state 64 F):=SP nw u /\(is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+64).








Example s_decl:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_sha256,One)).
Proof. vm_compute;reflexivity. Qed.


 
End Qblw.

Module Qbwr.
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
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaE QdN Qcj QD4 QcK QbA.
Import Qac QoB.
Import Qlo Qaa Qag Qab QQ Qaj Qbga Qcf Qeg QaG QkT.

Import Qbt2 Q7H QaL QhN Qnp QtL QaV Qao Qhn QGS QaS Qaf Qad Qcr.


Import Qbk4 Qb9o QxL Qx4 Qan Qblw Qadn QeV QU Qae Qbw Qa3 QEh Qh7 QAP Ql5 QCg QZ Qak.
Local Opaque evaluate Yi.

Local Example quiet_sha:Yeu(strlit "sha256")=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem Yg6d {F}(s:state 64 F)src len dst body ls rt out a:
mapped s ->YIS s YNx YPS ->
QJ.entry_call s(strlit "sha256")[src;len;dst]body ls rt ->
eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
w2n YF<=w2n a ->w2n a+8<=w2n out ->
YnE a s body ls.
Proof.
intros M G Call D Fit Above Below r t Run Flow.
pose proof(Yrw _ _ _ _ _ _(proj1 M)Call quiet_sha)as Free.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(Yjh(body,set_locals ls(dec_clock s))(proj1 M)Free _ _ Run payload eq_refl). }
pose proof Call as(vs & Args & _).
destruct(Qadn.entry3 s _ _ _ _ _ _ _ _ _ _(proj1 M)s_decl Args Call)
as(p & n & o & -> & -> & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval s src)in Args;[|discriminate Args];destruct(eval s len)in Args;[|discriminate Args].
injection Args as _ _ Eq;subst o.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
assert(L:Ya en(strlit "len")n)by reflexivity.
pose proof(YgW4 en t n ret L Run)as Bound.
assert(N:Ya en(strlit "len")(n2w(w2n n)))by(rewrite n2w_w2n;exact L).
destruct(Ye7i en t YNx YPS out(w2n n)ret M G eq_refl N Bound
ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Fit Run)as(_ & Frame).
apply Frame;destruct sha_buffers_before_sponge as(A & B).
unfold Yc9q,outside_bytes;repeat split;[right;lia|right;lia|left;exact Below].
Qed.
End Qbwr.

Module QcX9.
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
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaE QdN Qcj QD4 QcK QbA.
Import Qac QoB.
Import Qlo Qaa Qag Qab QQ Qaj Qbga Qcf Qeg QaG QkT.

Import Qbt2 Q7H QaL QhN Qnp QtL QaV Qao Qhn QGS QaS Qaf Qad Qcr.


Import Qbk4 Qb9o QxL Qx4 Qan Qblw Qadn QeV QU Qae Qbw Qa3 QEh Qh7 QAP Ql5 QCg QZ Qak.
Local Opaque evaluate Yi.

Import Qi8 QjK QdP QnU Qbe Qbwr.
Local Definition pre_sha:=Yh guestFn_pre_sha256.

Definition Yg58 {F}(en:state 64 F)low:Prop:=
forall z y sh xs tail,
reached pre_sha en(DecCall y sh(strlit "alloc")xs tail)z ->
exists hp,Yo z hp /\ low<=w2n hp<=scratchStart.

Lemma Yg59 {F}(s t:state 64 F)body ls rt v hp:
code s=Yi ->Yo s hp ->w2n hp<=scratchStart ->
QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 32)]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
v=ValWord hp /\w2n hp+32<=dimword 64.
Proof.
intros C Ptr High(vs & [= <-] & L & _)E.
assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
destruct(YdK entry t(n2w 32)v C eq_refl E)as(p & P & Size & Fit & V & _).
change(Yo s p)in P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-.
split;[exact V|assert(Room:scratchStart+32<=dimword 64)by(vm_compute;discriminate);lia].
Qed.

Theorem YlaC {F}(en s:state 64 F)low site args:
code en=Yi ->Yg58 en low ->lreach pre_sha en site s ->
YJ site(strlit "sha256")args ->
exists out,Ya s(strlit "out")out /\low<=w2n out /\w2n out+32<=dimword 64.
Proof.
intros C Floor R Here.
destruct(Yl1 _ _ _ _ _ _ _ R)as[(-> & _)|(v & E & Sh & A)];[contradiction|].
destruct(Yl1 _ _ _ _ _ _ _ A)as[(-> & _)|(v1 & E1 & Sh1 & B)];[contradiction|].
destruct(Yhi _ _ _ _ _ _ _ _ B)as[(-> & _)|(bd & ls & rt & val & u & Enter & Run & Sv & Sr & SeqAt)];[destruct Here as[Bad _];discriminate Bad|].
destruct(Yew _ _ _ _ _ SeqAt)as[(-> & _)|[Left|(m & Pay & Alloc)]];[contradiction| |].
{ pose proof(lreach_sub _ _ _ _ Left)as[<-|[]];destruct Here as[Bad _];discriminate Bad. }
assert(Seen:reached pre_sha en(DecCall(strlit "out")One(strlit "alloc")[panLang.Const(n2w 32)]
(match Yh guestFn_pre_sha256 with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ rest))))=>rest|_=>panLang.Skip end))m).
{ apply Yac;eapply lrs;[|apply l_seqr;exact Pay].
eapply lrs;[|eapply l_cont;[exact Enter|exact Run|exact Sv|exact Sr]].
eapply lrs;[|eapply l_dec;[exact E1|exact Sh1]].
eapply lrs;[apply lr0|eapply l_dec;[exact E|exact Sh]]. }
destruct(Floor _ _ _ _ _ Seen)as(hp & Ptr & Low & High).
destruct(Yhi _ _ _ _ _ _ _ _ Alloc)as[(-> & _)|(ab & al & ar & ret & fin & Ent & Eval & _ & _ & Tail)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(Yg59 m fin ab al ar ret hp(YN _ _ C _ _ Seen)Ptr High Ent Eval)as(-> & Fit).
exists hp;split;[|auto].
unfold Ya;lazymatch type of Tail with lreach ?root _ _ _=>rewrite(YiQ(strlit "out")root _ _ _ ltac:(vm_compute;reflexivity)Tail)end;reflexivity.
Qed.
End QcX9.

Module Qbdo.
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
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaE QdN Qcj QD4 QcK QbA.
Import Qac QoB.
Import Qlo Qaa Qag Qab QQ Qaj Qbga Qcf Qeg QaG QkT.

Import Qbt2 Q7H QaL QhN Qnp QtL QaV Qao Qhn QGS QaS Qaf Qad Qcr.


Import Qbk4 Qb9o QxL Qx4 Qan Qblw Qadn QeV QU Qae Qbw Qa3 QEh Qh7 QAP Ql5 QCg QZ Qak.
Local Opaque evaluate Yi.

Import Qi8 QjK QdP QnU Qbe Qbwr QcX9.
Local Definition pre_sha:=Yh guestFn_pre_sha256.

Local Lemma direct {F} root(start:state 64 F)b en p s:
act(fun _=>true)root start b en p s ->lreach root start p s.
Proof. induction 1;[assumption|discriminate]. Qed.

Theorem Ybwa {F}(caller:state 64 F)args ls rt ev a low:
mapped caller ->YIS caller YNx YPS ->
QJ.entry_call caller(strlit "pre_sha256")args pre_sha ls rt ->
YD caller ev ->YG ev ->w2n a<w2n ev ->
w2n YF<=w2n a ->w2n a+8<=low ->
Yg58(set_locals ls(dec_clock caller))low ->
YnE a caller pre_sha ls.
Proof.
intros M G Enter Active Fr Below Above Bound Floor r t Run Flow.
pose proof(proj1 M)as C.
assert(Name:Yoh(strlit "pre_sha256")=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller))in *.
refine(YaFb(fun _=>true)pre_sha en a C
(checked_callee _ _ _ _ _ _ C Enter)
(YaC2 _ _ _ _ _ _ C Name Enter)_ _ r t Run _).
- intros b be p s At.
pose proof(lreach_sub _ _ _ _(direct _ _ _ _ _ _ At))as I.
cbn[pre_sha Yh guestFn_pre_sha256 body subs app]in I.
repeat(destruct I as[<-|I];[try exact Logic.I|]);[..|destruct I].
all:intros dst v Addr Value;refine(YaQl caller s _ _ _ _ _ _ _ _ dst v ev a
C Name Enter Active(Yjv _ _ _ _ _ _ _ At)Fr(or_introl Below)_ Addr Value);reflexivity.
- intros b be p s f actual bd als art At Called _ Invoke.
pose proof(direct _ _ _ _ _ _ At)as R.
pose proof(YcV pre_sha en _ _ C R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I.
cbn[pre_sha Yh guestFn_pre_sha256 body subs app]in I.
repeat(destruct I as[<-|I];[cbn[YJ]in Called;try contradiction|]);[..|destruct I].
all:pose proof Called as Site;destruct Called as[<- <-].
+ intros res last Eval _;destruct Invoke as(vs & _ & L & _);rewrite Cs in L.
exact(f_equal(fun x=>fst x a)(YbP 3(strlit "words_of")
ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals als(dec_clock s))last res Cs Eval)).
+ pose proof(YBm _ _ _ _ _ _ ev C Name Enter Active _ _
(Yjv _ _ _ _ _ _ _ At))as Current.
intros res last Eval Kind.
refine(Ya2W s last _ bd als art res ev Cs Current Invoke Eval Kind a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq
by(destruct Fr as(_ & Roof & _);unfold scratchEnd in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+ intros res last Eval _;exact(Yani s last(strlit "alloc")_ _ _ _ _ Cs
ltac:(vm_compute;reflexivity)Invoke Eval a).
+ destruct(YlaC en s low _ _ C Floor R(conj eq_refl eq_refl))as(out & L & Low & Fit).
refine(Yg6d s _ _ _ bd als art out a(path_mapped pre_sha en _ _ M(Yac _ _ _ _ R))
_ Invoke L Fit Above ltac:(lia)).
destruct G as(Gs & Gp);split.
* rewrite(YbJU(strlit "sha_st")12 pre_sha en _ _ C ltac:(vm_compute;reflexivity)R);exact Gs.
* rewrite(YbJU(strlit "sha_pad")12 pre_sha en _ _ C ltac:(vm_compute;reflexivity)R);exact Gp.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End Qbdo.

Module QdqJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QcXf QaPK Qc2 QU Qa0 QxL QaB QaX QaY Qav Qdf Qnv QbN QdB Qbc Qne Qfk QgM QCY QZ Qah Qpj Qee.
Import QcET.
Local Opaque Yi guestAst evaluate dispatcher.
Import QGH.
 
Theorem YkS2 {F}(s t:state 64 F)o i:
code s=Yi ->Ya s(strlit "out")o ->Ya s(strlit "i")(n2w i) ->i<=5 ->w2n o+20<=dimword 64 ->
evaluate(Ybx6,s)=(None,t) ->forall a:word 64,(w2n a+8<=w2n o \/ w2n o+20<=w2n a) ->memory t a=memory s a.
Proof.
remember(5-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i -> C O I Le Fit E.
assert(G:eval s(Cmp asm.Less(loc "i")(Const(n2w 5)))=Some(ValWord(if i<?5 then n2w 1 else n2w 0))).
{ cbn[eval loc];unfold Ya in I;rewrite I;cbn[asm.word_cmp ValWord];rewrite Yg8B by lia;destruct(i<?5);reflexivity. }
unfold Ybx6 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(N.ltb_spec i 5)as[More|Done].
2:{ injection E as <-;intros a _;reflexivity. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc6V,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfQ Yc6V eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya3 _ _ _ _ Row)as(v & Call & Inc).
assert(D:eval s(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w)).
{ unfold Ya in O,I;cbn[eval loc extra.OPT_MMAP];rewrite O,I;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(W4:w2n(o+(n2w i*n2w 4))%w=w2n o+4*i).
{ assert(Mi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd;rewrite YVo;rewrite ?Mi;change(w2n(n2w 4:word 64))with 4;try lia. }
destruct(Ycai _ _ _ _ _ little_word_decl ltac:(discriminate)Ye9O F(dec_clock s)v _ _ _ C(D:eval(dec_clock s)(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w))ltac:(rewrite W4;lia)Call)as(L & Wv).
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcU _ _ _ _ Inc)as(y & Add & ->);rewrite(Ybc _ _ _ _ Iv),word_add_n2w in Add;injection Add as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))v)in *.
assert(On:Ya next(strlit "out")o)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _)as[Q|_];[discriminate Q|exact O]).
pose proof(IH(5-(i+1))ltac:(lia)next(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)On eq_refl ltac:(lia)Fit E)as Wt.
intros a Ba;change(memory t a=memory s a);rewrite(Wt a Ba);change(memory v a=memory(dec_clock s)a);apply Wv;rewrite W4;lia.
Qed.
Definition YdTn(a h x pad o:word 64):=w2n h+40<=w2n a /\w2n x+128<=w2n a /\w2n pad+128<=w2n a /\(w2n a+8<=w2n o \/ w2n o+20<=w2n a).

Lemma YkSY {F}(s t:state 64 F)h x pad o total ret:
code s=Yi ->YCV s h x pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")o ->
(total=64 \/total=128) ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(Yc6U,s)=(Some(panSem.Return ret),t) ->forall a,YdTn a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Tot O Size PadFit OutFit Run a(Ah & Ax & Ap & Ao).
pose proof RG as(Gh & Gx & Gp).
destruct(YaB(discard "st_le64" _)_ s t ret eq_refl Run)as(u & St & R).
assert(D:eval s(Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)])=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold Ya in Tot;cbn[eval extra.OPT_MMAP loc rg];rewrite Gp,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yq;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(Ycai _ _ _ _ _ st64_decl ltac:(discriminate)YdYJ F s u _ _ _ C D ltac:(rewrite P;lia)St)as(Lu & Wu).
assert(RGu:YCV u h x pad)by exact(keep3(discard "st_le64"[Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)];panLang.Shift ast.Lsl(loc "n")(Const(n2w 3))])
s u None h x pad C ltac:(vm_compute;reflexivity)St RG).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ St);exact C).
destruct(YaB(Ybkf(rg "rmd_pad"))_ u t ret eq_refl R)as(v & First & More).
destruct(Yc6T u v _ h x Cu(proj1 RGu)(proj1(proj2 RGu))First)as(Lv & Wv).
assert(RGv:YCV v h x pad)by exact(keep3(Ybkf(rg "rmd_pad"))u v None h x pad Cu ltac:(vm_compute;reflexivity)First RGu).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
destruct(YaB(If(Cmp asm.Equal(loc "total")(Const(n2w 128)))(Ybkf(Op asm.Add[rg "rmd_pad";Const(n2w 64)]))panLang.Skip)_ v t ret eq_refl More)
as(z & Second & Tail).
assert(SF:locals z=locals v /\code z=Yi /\memory z a=memory v a).
{ destruct(YpI _ _ _ _ Second)as[(w & _ & _ & Call)| ->];[|split;[reflexivity|split;[exact Cv|reflexivity]]].
destruct(Yc6T v z _ h x Cv(proj1 RGv)(proj1(proj2 RGv))Call)as(Lz & Wz).
split;[exact Lz|split;[rewrite(evaluate_code_invariant _ _ _ _ Call);exact Cv|exact(Wz a Ah Ax)]]. }
destruct SF as(Lz & Cz & Wz).
destruct(YaB(Assign Local(strlit "i")(Const(n2w 0)))_ z t ret eq_refl Tail)as(y & As & Tail2).
destruct(YcU _ _ _ _ As)as(val & Ev & ->);cbn[eval]in Ev;injection Ev as <-.
destruct(Qav.Ydl Ybx6 _ _ t ret(fun x0 y0 v0 X=>YfQ Ybx6 eq_refl x0 y0 _ X)Tail2)as(w & Out & Ret).
assert(Oy:Ya(set_var(strlit "i")(ValWord(n2w 0))z)(strlit "out")o).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Lz,Lv,Lu;exact O. }
pose proof(YkS2(set_var(strlit "i")(ValWord(n2w 0))z)w o 0 Cz Oy eq_refl ltac:(lia)OutFit Out a Ao)as Ww.
rewrite(YoG _ _ _ Ret);change(memory w a=memory s a);rewrite Ww;change(memory z a=memory s a);rewrite Wz,(Wv a Ah Ax).
apply Wu;rewrite P;lia.
Qed.
Lemma YkS6 {F}(s t:state 64 F)h x pad o r ret:
code s=Yi ->YCV s h x pad ->Ya s(strlit "rem")(n2w r) ->r<64 ->Ya s(strlit "out")o ->
w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(Ye2y,s)=(Some(panSem.Return ret),t) ->forall a,YdTn a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Rem Small O PadFit OutFit E a Ab.
pose proof RG as(Gh & Gx & Gp).
destruct(YaB(discard "memzero" _)_ s t ret eq_refl E)as(u & Zero & R).
destruct(YNX s u(rg "rmd_pad")(Const(n2w 128))pad 128 C Gp eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu & Gu & Wu).
set(copy:=discard "memcpy"[rg "rmd_pad";Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaB copy _ u t ret eq_refl R)as(v & Copy & R2).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact C).
assert(RGu:YCV u h x pad)by(unfold YCV;rewrite Gu;exact RG).
assert(Pu:eval u(rg "rmd_pad")=Some(ValWord pad))by exact(proj2(proj2 RGu)).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w r)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w r)));rewrite Lu;exact Rem).
pose proof(Qee.copy_call_range u v(rg "rmd_pad")(Op asm.Add[loc "p";loc "i"])(loc "rem")pad r Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(RGv:YCV v h x pad)by exact(keep3 copy u v None h x pad Cu ltac:(vm_compute;reflexivity)Copy RGu).
pose proof(Yhv _ _ _ _ Copy)as Lv.
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
destruct(Y9I _ _ _ _ _ _ R2)as(z & Tag & R3).
assert(TagAddr:eval v(Op asm.Add[rg "rmd_pad";loc "rem"])=Some(ValWord(pad+n2w r)%w)).
{ cbn[eval extra.OPT_MMAP rg loc];rewrite(proj2(proj2 RGv));change(FLOOKUP(locals v)(strlit "rem"))with(FLOOKUP(locals v)(strlit "rem"));rewrite Lv,Lu,Rem.
change(Some(ValWord(pad+(n2w r+n2w 0))%w)=Some(ValWord(pad+n2w r)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w r)%w=w2n pad+r)by(apply Yq;lia).
destruct(YDQ _(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz & Gz & Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value & fin & [= <-] & R4 & ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaB(If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))(Assign Local(strlit "total")(Const(n2w 128)))panLang.Skip)Yc6U head fin ret eq_refl R4)as(q & Test & End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z /\memory q=memory z /\Ya q(strlit "out")o).
{ destruct(YpI _ _ _ _ Test)as[(w & _ & _ & A)| ->].
- destruct(YcU _ _ _ _ A)as(y & [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total & Sz & Tq & Gq & Mq & Oq).
assert(Cq:code q=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Tag);exact Cv).
assert(RGq:YCV q h x pad)by(unfold YCV;rewrite Gq,Gz;exact RGv).
pose proof(YkSY q fin h x pad o total ret Cq RGq Tq Oq Sz PadFit OutFit End a Ab)as Wf.
destruct Ab as(_ & _ & Ap & _).
change(memory fin a=memory s a);rewrite Wf,Mq.
rewrite Wz by lia;rewrite Wv by lia;apply Wu;lia.
Qed.
Theorem YkSB {F}(s t:state 64 F)h x pad o n ret:
code s=Yi ->YCV s h x pad ->Ya s(strlit "out")o ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->
w2n h+40<=dimword 64 ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(Yh guestFn_ripemd160,s)=(Some(panSem.Return ret),t) ->forall a,YdTn a h x pad o ->memory t a=memory s a.
Proof.
intros C RG O N Width HFit PadFit OutFit E a Ab.
pose proof RG as(Gh & Gx & Gp).
destruct rmd_shape as(c0 & c1 & c2 & c3 & c4 & Sh);rewrite Sh in E.
pose proof Ab as(Ah & _ & _ & _).
assert(Wk:forall k,k+8<=40 ->w2n(h+n2w k)%w=w2n h+k)by(intros k K;apply Yq;lia).
destruct(Ybf3 s _(rg "rmd_h")_ _ _ h(w2n h+40)C(Gh:eval s(rg "rmd_h")=Some(ValWord h))ltac:(lia)E)as(u1 & E1 & L1 & G1 & C1 & W1).
destruct(Ybf3 u1 _ _ _ _ _ _(w2n h+40)C1(YbBT u1(rg "rmd_h")h(n2w 8)ltac:(change(FLOOKUP(globals u1)(strlit "rmd_h")=Some(ValWord h));rewrite G1;exact Gh))
ltac:(rewrite(Wk 8)by lia;lia)E1)as(u2 & E2 & L2 & G2 & C2 & W2).
destruct(Ybf3 u2 _ _ _ _ _ _(w2n h+40)C2(YbBT u2(rg "rmd_h")h(n2w 16)ltac:(change(FLOOKUP(globals u2)(strlit "rmd_h")=Some(ValWord h));rewrite G2,G1;exact Gh))
ltac:(rewrite(Wk 16)by lia;lia)E2)as(u3 & E3 & L3 & G3 & C3 & W3).
destruct(Ybf3 u3 _ _ _ _ _ _(w2n h+40)C3(YbBT u3(rg "rmd_h")h(n2w 24)ltac:(change(FLOOKUP(globals u3)(strlit "rmd_h")=Some(ValWord h));rewrite G3,G2,G1;exact Gh))
ltac:(rewrite(Wk 24)by lia;lia)E3)as(u4 & E4 & L4 & G4 & C4 & W4).
destruct(Ybf3 u4 _ _ _ _ _ _(w2n h+40)C4(YbBT u4(rg "rmd_h")h(n2w 32)ltac:(change(FLOOKUP(globals u4)(strlit "rmd_h")=Some(ValWord h));rewrite G4,G3,G2,G1;exact Gh))
ltac:(rewrite(Wk 32)by lia;lia)E4)as(u5 & E5 & L5 & G5 & C5 & W5).
assert(RG5:YCV u5 h x pad)by(unfold YCV;rewrite G5,G4,G3,G2,G1;exact RG).
assert(Lk:forall k,FLOOKUP(locals u5)k=FLOOKUP(locals s)k)by(intro k;rewrite L5,L4,L3,L2,L1;reflexivity).
assert(M5:memory u5 a=memory s a)by(rewrite W5,W4,W3,W2,W1 by lia;reflexivity).
unfold Ye2w in E5.
destruct(returned_decl _ _ _ _ _ _ _ E5)as(v0 & fin & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qav.Ydl Yb9w _ head fin ret(fun x0 y v X=>YfQ Yb9w eq_refl x0 y _ X)Phase)as(z & Blocks & After).
assert(Nh:Ya head(strlit "n")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact N).
pose proof(Ye1S head z(strlit "n")(strlit "ripemd160_block")
[rg "rmd_h";Op asm.Add[loc "p";loc "i"]](n2w n)0 ltac:(discriminate)Nh eq_refl Blocks)as Small.
rewrite w2n_n2w,N.mod_small in Small by exact Width.
destruct(YgXL head z h x pad n 0 C5 RG5 Nh eq_refl ltac:(lia)Small Blocks)as(j & Iz & Le & R & RGz & Keys & Wz).
assert(Nz:Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact Nh).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value & last & V & Body & ->).
unfold Ya in Iz,Nz;cbn[eval extra.OPT_MMAP loc]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;
rewrite <-n2w_sub in V by lia;injection V as <-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Ob:Ya b(strlit "out")o).
{ unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact O. }
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Blocks);exact C5).
pose proof(YkS6 b last h x pad o(n-j)ret Cz RGz eq_refl R Ob PadFit OutFit Body a Ab)as Wt.
destruct Ab as(_ & Ax & _ & _).
change(memory last a=memory s a);rewrite Wt;change(memory z a=memory s a);rewrite Wz by lia;exact M5.
Qed.
End QdqJ.

Module QdqK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk Qua QY0 QzU QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Import Qzo QCj LinRel Qa8n QaAC Qcr QdP QgM Qa3 QnU Qa2 QDn Qadn Qblw Qpj.

Open Scope N_scope.
 












Local Opaque Yi guestAst evaluate dispatcher.






Definition rS:=[strlit "rmd_f";strlit "rmd_k";strlit "rmd_kp"].






 


 
Definition rh:exp 64:=Var Global(strlit "rmd_h").
Definition rpad:exp 64:=Var Global(strlit "rmd_pad").
Definition rg1:exp 64:=Cmp asm.NotLower(kv "n")(Op asm.Add[kv "i";panLang.Const(n2w 64)]).
Definition rLb:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;Op asm.Add[kv "p";kv "i"]])
(Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 64)])).
Definition rW1:prog 64:=While rg1 rLb.
Definition rg2:exp 64:=Cmp asm.Less(kv "i")(panLang.Const(n2w 5)).
Definition rL2:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "st_le32")[Op asm.Add[kv "out";Panop Mul[kv "i";panLang.Const(n2w 4)]];
panLang.Load One(Op asm.Add[rh;Panop Mul[kv "i";panLang.Const(n2w 8)]])])
(Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 1)])).
Definition rW2:prog 64:=While rg2 rL2.
Definition rIt:prog 64:=If(Cmp asm.NotLower(kv "rem")(panLang.Const(n2w 56)))(Assign Local(strlit "total")(panLang.Const(n2w 128)))panLang.Skip.
Definition rT:prog 64:=Seq rIt
(Seq(panLang.Call(Some(None,None))(strlit "st_le64")[Op asm.Sub[Op asm.Add[rpad;kv "total"];panLang.Const(n2w 8)];panLang.Shift ast.Lsl(kv "n")(panLang.Const(n2w 3))])
(Seq(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;rpad])
(Seq(If(Cmp asm.Equal(kv "total")(panLang.Const(n2w 128)))(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;Op asm.Add[rpad;panLang.Const(n2w 64)]])panLang.Skip)
(Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq rW2(panLang.Return(panLang.Const(n2w 0)))))))).
Definition rR:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "memzero")[rpad;panLang.Const(n2w 128)])
(Seq(panLang.Call(Some(None,None))(strlit "memcpy")[rpad;Op asm.Add[kv "p";kv "i"];kv "rem"])
(Seq(StoreByte(Op asm.Add[rpad;kv "rem"])(panLang.Const(n2w 128)))(Dec(strlit "total")One(panLang.Const(n2w 64))rT))).
Definition rB:prog 64:=Seq(panLang.Store rh(panLang.Const(n2w 1732584193)))
(Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 8)])(panLang.Const(n2w 4023233417)))
(Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 16)])(panLang.Const(n2w 2562383102)))
(Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 24)])(panLang.Const(n2w 271733878)))
(Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 32)])(panLang.Const(n2w 3285377520)))
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq rW1(Dec(strlit "rem")One(Op asm.Sub[kv "n";kv "i"])rR))))))).


Definition RP {F}(nw:word 64)(u:state 64 F):=
(forall v,FLOOKUP(locals u)(strlit "rem")=Some v ->exists w,v=ValWord w /\w2n w<64) /\
(forall v,FLOOKUP(locals u)(strlit "total")=Some v ->v=ValWord(n2w 64) \/v=ValWord(n2w 128)) /\
FLOOKUP(locals u)(strlit "n")=Some(ValWord nw).
Definition Pi {F}(nw:word 64)(u:state 64 F):=forall v,FLOOKUP(locals u)(strlit "i")=Some v ->exists w,v=ValWord w /\w2n w<=w2n nw.
Definition rcls(q:prog 64):nat:=match q with
| Seq(While(Cmp asm.Less _ _)_)_=>1 | While(Cmp asm.Less _ _)_=>1
| Seq(panLang.Call _ f _)(Assign _ _ _)=>if bool_decide(f=strlit "st_le32")then 2 else 0
| panLang.Call _ f _=>if bool_decide(f=strlit "st_le32")then 2 else 0
| Assign _ _(Op asm.Add[_;panLang.Const k])=>if w2n k=?1 then 3 else 0
| panLang.Return _=>3 |_=>0 end.
Definition RI {F} nw(q:prog 64)(u:state 64 F):=RP nw u /\(rcls q=0%nat ->Pi nw u) /\
(rcls q=1%nat ->exists w,FLOOKUP(locals u)(strlit "i")=Some(ValWord w) /\w2n w<=5) /\
(rcls q=2%nat ->exists w,FLOOKUP(locals u)(strlit "i")=Some(ValWord w) /\w2n w<5) /\
(is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+64).


















































Lemma w2n_mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
Example r_decl:FLOOKUP Yi(strlit "ripemd160")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_ripemd160,One)).
Proof. vm_compute;reflexivity. Qed.


 
End QdqK.

Module QdqL.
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
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaE QdN Qcj QD4 QcK QbA.
Import Qac QoB.
Import Qlo Qaa Qag Qab QQ Qaj Qbga Qcf Qeg QaG QkT.

Import Qbt2 Q7H QaL QhN Qnp QtL QaV Qao Qhn QGS QaS Qaf Qad Qcr.


Import Qbk4 Qb9o QxL Qx4 Qan Qblw Qadn QeV QU Qae Qbw Qa3 QEh Qh7 QAP Ql5 QCg QZ Qak.
Local Opaque evaluate Yi.

Import QGH QdqJ QdqK QapV.
Local Example quiet_rmd:Yeu(strlit "ripemd160")=true.
Proof. vm_compute;reflexivity. Qed.


Theorem YkS0 {F}(s:state 64 F)src len dst body ls rt out a h x pad:
code s=Yi ->YCV s h x pad ->
QJ.entry_call s(strlit "ripemd160")[src;len;dst]body ls rt ->
eval s dst=Some(ValWord out) ->w2n out+20<=dimword 64 ->
w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=w2n out ->
YnE a s body ls.
Proof.
intros M G Call D Fit H X P Below r t Run Flow.
pose proof(Yrw _ _ _ _ _ _ M Call quiet_rmd)as Free.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(Yjh(body,set_locals ls(dec_clock s))M Free _ _ Run payload eq_refl). }
pose proof Call as(vs & Args & _).
destruct(Qadn.entry3 s _ _ _ _ _ _ _ _ _ _ M r_decl Args Call)
as(p & n & o & -> & -> & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval s src)in Args;[|discriminate Args];destruct(eval s len)in Args;[|discriminate Args].
injection Args as _ _ Eq;subst o.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
assert(L:Ya en(strlit "n")n)by reflexivity.
assert(N:Ya en(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;exact L).
refine(YkSB en t h x pad out(w2n n)ret M G eq_refl N(w2n_lt n)
_ _ Fit Run a _);[lia|lia|].
unfold YdTn;auto.
Qed.

Lemma YlTZ {F}(s:state 64 F)body ls rt out a:
code s=Yi ->Ya s(strlit "out")out ->
QJ.entry_call s(strlit "memzero")[Var Local(strlit "out");panLang.Const(n2w 12)]body ls rt ->
w2n out+32<=dimword 64 ->w2n a+8<=w2n out ->YnE a s body ls.
Proof.
intros C O Entry Fit Before r t Run _.
pose proof(checked_callee _ _ _ _ _ _ C Entry)as Ch.
destruct Entry as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in O;rewrite O in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
exact(YgH _ en a C
(Ya6l en out 12 a eq_refl eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)(or_introl Before))
(_,en)(reached_root _ _)Ch r t Run).
Qed.
End QdqL.

Module QbCY.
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
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaE QdN Qcj QD4 QcK QbA.
Import Qac QoB.
Import Qlo Qaa Qag Qab QQ Qaj Qbga Qcf Qeg QaG QkT.

Import Qbt2 Q7H QaL QhN Qnp QtL QaV Qao Qhn QGS QaS Qaf Qad Qcr.


Import Qbk4 Qb9o QxL Qx4 Qan Qblw Qadn QeV QU Qae Qbw Qa3 QEh Qh7 QAP Ql5 QCg QZ Qak.
Local Opaque evaluate Yi.

Import Qi8 QjK QdP QnU Qbe Qbwr QcX9.
Import QGH QdqL.
Local Definition YaYd:=Yh guestFn_pre_ripemd160.

Definition YgXK {F}(en:state 64 F)low:Prop:=
forall z y sh xs tail,
reached YaYd en(DecCall y sh(strlit "alloc")xs tail)z ->
exists hp,Yo z hp /\ low<=w2n hp<=scratchStart.

Theorem YgXM {F}(en s:state 64 F)low site args name:
code en=Yi ->YgXK en low ->lreach YaYd en site s ->
YJ site name args ->(name=strlit "memzero" \/ name=strlit "ripemd160") ->
exists out,Ya s(strlit "out")out /\low<=w2n out /\w2n out+32<=dimword 64.
Proof.
intros C Floor R Here Kind.
destruct(Yl1 _ _ _ _ _ _ _ R)as[(-> & _)|(v & E & Sh & A)];[contradiction|].
destruct(Yl1 _ _ _ _ _ _ _ A)as[(-> & _)|(v1 & E1 & Sh1 & B)];[contradiction|].
destruct(Yhi _ _ _ _ _ _ _ _ B)as[(-> & _)|(bd & ls & rt & val & u & Enter & Run & Sv & Sr & SeqAt)];[destruct Here as[Bad _];destruct Kind;congruence|].
destruct(Yew _ _ _ _ _ SeqAt)as[(-> & _)|[Left|(m & Pay & Alloc)]];[contradiction| |].
{ pose proof(lreach_sub _ _ _ _ Left)as[<-|[]];destruct Here as[Bad _];destruct Kind;congruence. }
assert(Seen:reached YaYd en(DecCall(strlit "out")One(strlit "alloc")[panLang.Const(n2w 32)]
(match Yh guestFn_pre_ripemd160 with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ rest))))=>rest|_=>panLang.Skip end))m).
{ apply Yac;eapply lrs;[|apply l_seqr;exact Pay].
eapply lrs;[|eapply l_cont;[exact Enter|exact Run|exact Sv|exact Sr]].
eapply lrs;[|eapply l_dec;[exact E1|exact Sh1]].
eapply lrs;[apply lr0|eapply l_dec;[exact E|exact Sh]]. }
destruct(Floor _ _ _ _ _ Seen)as(hp & Ptr & Low & High).
destruct(Yhi _ _ _ _ _ _ _ _ Alloc)as[(-> & _)|(ab & al & ar & ret & fin & Ent & Eval & _ & _ & Tail)].
{ destruct Here as[Bad _];destruct Kind;congruence. }
destruct(Yg59 m fin ab al ar ret hp(YN _ _ C _ _ Seen)Ptr High Ent Eval)as(-> & Fit).
exists hp;split;[|auto].
unfold Ya;lazymatch type of Tail with lreach ?root _ _ _=>rewrite(YiQ(strlit "out")root _ _ _ ltac:(vm_compute;reflexivity)Tail)end;reflexivity.
Qed.
Local Lemma direct {F} root(start:state 64 F)b en p s:
act(fun _=>true)root start b en p s ->lreach root start p s.
Proof. induction 1;[assumption|discriminate]. Qed.

Theorem Ybv9 {F}(caller:state 64 F)args ls rt ev a low h x pad:
code caller=Yi ->YCV caller h x pad ->
QJ.entry_call caller(strlit "pre_ripemd160")args YaYd ls rt ->
YD caller ev ->YG ev ->w2n a<w2n ev ->
w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=low ->
YgXK(set_locals ls(dec_clock caller))low ->
YnE a caller YaYd ls.
Proof.
intros C G Enter Active Fr Below H X P Bound Floor r t Run Flow.

assert(Name:Yoh(strlit "pre_ripemd160")=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller))in *.
refine(YaFb(fun _=>true)YaYd en a C
(checked_callee _ _ _ _ _ _ C Enter)
(YaC2 _ _ _ _ _ _ C Name Enter)_ _ r t Run _).
- intros b be p s At.
pose proof(lreach_sub _ _ _ _(direct _ _ _ _ _ _ At))as I.
cbn[YaYd Yh guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[try exact Logic.I|]);[..|destruct I].
all:intros dst v Addr Value;refine(YaQl caller s _ _ _ _ _ _ _ _ dst v ev a
C Name Enter Active(Yjv _ _ _ _ _ _ _ At)Fr(or_introl Below)_ Addr Value);reflexivity.
- intros b be p s f actual bd als art At Called _ Invoke.
pose proof(direct _ _ _ _ _ _ At)as R.
pose proof(YcV YaYd en _ _ C R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I.
cbn[YaYd Yh guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[cbn[YJ]in Called;try contradiction|]);[..|destruct I].
all:pose proof Called as Site;destruct Called as[<- <-].
+ intros res last Eval _;destruct Invoke as(vs & _ & L & _);rewrite Cs in L.
exact(f_equal(fun x=>fst x a)(YbP 3(strlit "words_of")
ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals als(dec_clock s))last res Cs Eval)).
+ pose proof(YBm _ _ _ _ _ _ ev C Name Enter Active _ _
(Yjv _ _ _ _ _ _ _ At))as Current.
intros res last Eval Kind.
refine(Ya2W s last _ bd als art res ev Cs Current Invoke Eval Kind a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq
by(destruct Fr as(_ & Roof & _);unfold scratchEnd in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+ intros res last Eval _;exact(Yani s last(strlit "alloc")_ _ _ _ _ Cs
ltac:(vm_compute;reflexivity)Invoke Eval a).
+ destruct(YgXM en s low _ _(strlit "memzero")C Floor R(conj eq_refl eq_refl)(or_introl eq_refl))as(out & L & Low & Fit).
exact(YlTZ s bd als art out a Cs L Invoke Fit ltac:(lia)).
+ destruct(YgXM en s low _ _(strlit "ripemd160")C Floor R(conj eq_refl eq_refl)(or_intror eq_refl))as(out & L & Low & Fit).
assert(Add:w2n(out+n2w 12)%w=w2n out+12)by(apply Yq;lia).
refine(YkS0 s _ _ _ bd als art(out+n2w 12)%w a h x pad Cs _ Invoke _ ltac:(lia)H X P ltac:(lia)).
* destruct G as(Gh & Gx & Gp);split;[|split].
-- rewrite(YbJU(strlit "rmd_h")12 YaYd en _ _ C ltac:(vm_compute;reflexivity)R);exact Gh.
-- rewrite(YbJU(strlit "rmd_x")12 YaYd en _ _ C ltac:(vm_compute;reflexivity)R);exact Gx.
-- rewrite(YbJU(strlit "rmd_pad")12 YaYd en _ _ C ltac:(vm_compute;reflexivity)R);exact Gp.
* unfold Ya in L;cbn[eval extra.OPT_MMAP];rewrite L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbCY.

Module QaSv.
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
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaE QdN Qcj QD4 QcK QbA QZ.
Import Qac QoB.
Import Qlo Qaa Qag Qab QQ Qaj Qbga Qcf Qeg QaG QkT.

Import Qbt2 Q7H QaL QhN Qnp QtL QaV Qao Qhn QGS QaS Qaf Qad Qcr.


Import Qbdo Qan Qh7 QGH QbCY QHJ.
Local Opaque evaluate.
Import Qpj Qah.

 
Definition YFO {F}(s:state 64 F)(limit:N):Prop:=
forall g c v,List.In(g,c)
[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->
FLOOKUP(globals s)g=Some(ValWord v) ->w2n v+c<=limit.

Local Lemma Ylkw g c:
List.In(g,c)[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->
List.In(g,c)statT.
Proof. unfold statT;cbn[List.In];tauto. Qed.

Theorem YbtH {F} root(start:state 64 F)p s lo hi:
code start=Yi ->root_keeps root=true ->reached root start p s ->
YFO start lo ->lo<=hi ->YFO s hi.
Proof.
intros C Keeps R Buffers Le g c v I G.
pose proof(Ylkw g c I)as Member.
unfold root_keeps in Keeps;rewrite forallb_forall in Keeps.
rewrite(proj2(Yam _ _(YFC g c Member)_ _ _ _ C
(Keeps(g,c)Member)R))in G.
exact(N.le_trans _ _ _(Buffers g c v I G)Le).
Qed.










Lemma YbtI {F}(s:state 64 F) (a:word 64)h x pad:
YFO s(w2n a) ->YCV s h x pad ->
w2n h+40<=w2n a /\ w2n x+128<=w2n a /\ w2n pad+128<=w2n a.
Proof.
intros Rooms(H & X & P);split;[|split].
- exact(Rooms _ 40 _(or_intror(or_introl eq_refl))H).
- exact(Rooms _ 128 _(or_introl eq_refl)X).
- exact(Rooms _ 128 _(or_intror(or_intror(or_introl eq_refl)))P).
Qed.
End QaSv.

Module QdqM.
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
Import Qpj QAN Qh7 Qah Qd1 Qbv Qag Qbr Qao QJ Qaf QN QT QbY QaS Qae Qad QeV QaV.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma allocated_statement_has_no_return {F}(s t:state 64 F)key span value:
evaluate(Yk2 key span,s)<>(Some(panSem.Return value),t).
Proof.
intro Run;unfold Yk2 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[out|]z]in Run;[destruct out|];try discriminate Run.
destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);discriminate Run.
Qed.


 
Definition Yb9G {F}(s:state 64 F)key span floor:Prop:=
exists hp,Yo s hp /\floor<=w2n hp<=w2n Yy /\
forall v,FLOOKUP(globals s)key=Some(ValWord v) ->w2n v+span<=w2n hp.

Local Definition no_calls(_:funname):=false.
Local Lemma YgrD key:forallb(entry_ok key no_calls)(functions guestAst)=true.
Proof. apply forallb_forall;intros x _;reflexivity. Qed.

Definition cursor_leaf key span(q:prog 64):bool:=
(keeps_key key no_calls q && keeps_key(strlit "heap_ptr")no_calls q) ||
match gapat q with
|Some(g,Const n)=>bool_decide(g<>strlit "heap_ptr") &&
(bool_decide(g<>key) || (span<=?w2n n))
|_=>false end.

Theorem YikU {F} p(s t:state 64 F)key span floor ret:
key<>strlit "heap_ptr" ->code s=Yi ->
YeM(cursor_leaf key span)no_calls p=true ->
Yb9G s key span floor ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
Yb9G t key span floor.
Proof.
intros Diff C Check Init Run.
assert(Same:forall(x y:state 64 F),Yx y=Yx x ->
Yb9G x key span floor ->Yb9G y key span floor).
{ intros x y Eq;unfold Yb9G,Yo;rewrite(f_equal snd Eq:globals y=globals x);auto. }
refine(YxF p s(fun st=>Yb9G st key span floor)Same
(cursor_leaf key span)no_calls _ _ p Check s _ t(reached_root _ _)Init Run Logic.I).
2:{ intros q f args Bad;discriminate Bad. }
intros q Leaf x o y At(hp & Ptr & (Low & High) & Old)E Flow.
pose proof(YN _ _ C _ _ At)as Cx.
unfold cursor_leaf in Leaf;apply orb_true_iff in Leaf as[Keep|Alloc].
- apply andb_true_iff in Keep as(K & H).
exists hp;unfold Yo;rewrite(Yao _ _(YgrD _) (q,x)Cx H _ _ E),
(Yao _ _(YgrD _) (q,x)Cx K _ _ E);auto.
- destruct(gapat q)as[[g arg]|]eqn:A;[|discriminate Alloc].
destruct arg;try discriminate Alloc.
apply andb_true_iff in Alloc as(Fresh & Size);apply bool_decide_spec in Fresh.
pose proof(Yf2R q g(Const w)A)as ->.
replace w with(n2w(w2n w):word 64)in E by apply n2w_w2n.
destruct o as[[| | | |value|tag exc|evt]|];cbn[YaU QaV.Yaf]in Flow;try contradiction.
+ exact(False_rect _(allocated_statement_has_no_return x y g(w2n w)value E)).
+ subst tag;exfalso;exact(Yjh(Yk2 g(w2n w),x)Cx
ltac:(vm_compute;reflexivity)_ _ E exc eq_refl).
+ destruct(Yr6 x y g(w2n w)hp Cx Ptr High(w2n_lt w)E)
as(Grow & Max & _ & G).
exists(Yaa hp(n2w(w2n w)));split.
* unfold Yo;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
* split;[lia|];intros v Bind;rewrite G,!FLOOKUP_UPDATE in Bind.
destruct(decide(g=key))as[Eq|Ne].
-- injection Bind as <-;apply orb_true_iff in Size as[Bad|Fits].
++ apply bool_decide_spec in Bad;congruence.
++ apply N.leb_le in Fits;lia.
-- destruct(decide _);[congruence|];specialize(Old v Bind);lia.
Qed.
End QdqM.

Module QbGu.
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
Import Qpj QAN Qh7 Qah Qd1 Qbv Qag Qbr Qao QJ Qaf QN QT QbY QaS Qae Qad QeV QaV.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QdqM QaSv Qav.

Definition YUK:=
[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)].
Definition Yc6O:prog 64:=Call(Some(None,None))(strlit "ripemd160_init")[].
Definition YcI2:prog 64:=Call(Some(None,None))(strlit "blake2_init")[].

Local Definition checks p:=forallb(fun gc=>bool_decide(fst gc<>strlit "heap_ptr") &&
YeM(cursor_leaf(fst gc)(snd gc))(fun _=>false)p)YUK.

Local Example init_checks:
checks(Yh guestFn_ripemd160_init)=true /\
checks(Yh guestFn_blake2_init)=true /\
FLOOKUP Yi(strlit "ripemd160_init")=Some([],(Yh guestFn_ripemd160_init,One)) /\
FLOOKUP Yi(strlit "blake2_init")=Some([],(Yh guestFn_blake2_init,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition YdkT {F}(s:state 64 F)floor:Prop:=
exists hp,Yo s hp /\floor<=w2n hp<=w2n Yy /\YFO s(w2n hp).

Lemma YikR {F}(s:state 64 F)floor:
(forall key span,In(key,span)YUK ->Yb9G s key span floor) ->
YdkT s floor.
Proof.
intros All.
destruct(All _ _(or_introl eq_refl))as(hp & Ptr & Bound & _).
exists hp;split;[exact Ptr|split;[exact Bound|]].
intros key span v I G;destruct(All key span I)as(q & Hq & _ & Keep).
unfold Yo in Ptr,Hq;rewrite Ptr in Hq;injection Hq as <-;exact(Keep v G).
Qed.

Local Lemma Yf90 {F}(s t:state 64 F)f p floor:
code s=Yi ->checks p=true ->FLOOKUP Yi f=Some([],(p,One)) ->
YdkT s floor ->evaluate(Call(Some(None,None))f[],s)=(None,t) ->
YdkT t floor.
Proof.
intros C Check D(hp & Ptr & Bound & Rooms)Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & ret & u & [= <-] & Look & Body & _ & ->).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
apply YikR;intros key span I.
pose proof(proj1(forallb_forall _ _)Check(key,span)I)as Checked.
cbn[fst snd]in Checked;apply andb_true_iff in Checked as(Diff & K);apply bool_decide_spec in Diff.
lazymatch type of Body with evaluate(_,?entry)=_=>refine(YikU p entry u key span floor ret Diff C K _ Body)end.
exists hp;split;[exact Ptr|split;[exact Bound|intros v;exact(Rooms key span v I)]].
Qed.

Theorem YdCP {F}(s u t:state 64 F)hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
YFO s(w2n hp) ->
evaluate(Yc6O,s)=(None,u) ->evaluate(YcI2,u)=(None,t) ->
YdkT t(w2n hp).
Proof.
intros C Ptr High Old R B;destruct init_checks as(Cr & Cb & Dr & Db).
refine(Yf90 u t _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)Cb Db _ B).
refine(Yf90 s u _ _ _ C Cr Dr _ R).
exists hp;split;[exact Ptr|split;[split;[apply N.le_refl|exact High]|exact Old]].
Qed.
End QbGu.

Module QcYa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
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
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.

Import QBu QbGu QaSv QpR Qpj QoM Qfa QiM Qnp.
Local Definition before_ripe:=fst(split_sequence 6 YC9).
Local Definition from_ripe:=snd(split_sequence 6 YC9).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=
match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.

Local Example late_checks:
forallb(YaE YGY YN5)(functions guestAst)=true /\
init_spine YGY YN5 6 YC9=true /\
init_spine YGY YN5 2 from_ripe=true /\
forallb(YaE ripe_mark writer_family)(functions guestAst)=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YUK=true /\
excludes_site YlV Yl9 after_blake=true /\
YjK[]after_blake=true /\YhO after_blake=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 YoD)) &&
(snd gc<=?w2n YF))YUK=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QaY.
Local Opaque evaluate Yi guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem Yjop {F}(s u:state 64 F)p:
mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)YUK ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->
YGY p=true ->reached YoD s p u ->
exists hp,Yo u hp /\YFO u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed & First & Next & Ripe & Keeps & NoInit & Marks & Pure & Old).
change(reached(Yh guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(YbnV Yf2 _ s u p(proj1 M)eq_refl eq_refl Mark Path)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M)as Ma.
destruct(YbnV Ymg _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YbnV YmB _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Y8z s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YP _ _ _ _ Sponge Mb))as Cc.
destruct(YahO _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d & Before & T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YaEp 6 YC9 c d Before)as ToD.
pose proof(YN _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem & Early & Mk & Wr).
assert(Heap:YaG(w2n YF)(globals d)).
{ refine(Ym0 YC9 c(w2n YF)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaT _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Heap as(hd & Ptr & Low & High).
assert(Members:forall key span,In(key,span)YUK ->In(key,span)statT).
{ unfold YUK,statT;cbn[In];tauto. }
assert(Initial:YFO d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K & Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 YoD),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yao _ _(YFC _ _(Members _ _ I)) (fst(split_sequence 9 YoD),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as <-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(YahO _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e & Both & Tail).
change(evaluate(Seq Yc6O(Seq YcI2 panLang.Skip),d)=(None,e))in Both.
destruct(Ya3 _ _ _ _ Both)as(mid & R & Rest).
destruct(Ya3 _ _ _ _ Rest)as(last & B & Stop).
rewrite evaluate_eqn in Stop;injection Stop as <-.
destruct(YdCP d mid last hd CodeD Ptr High Initial R B)as(he & Pe & (_ & Max) & Rooms).
pose proof(YN from_ripe d CodeD _ _(YaEp 2 from_ripe d last Both))as Ce.
assert(End:YaG(w2n he)(globals u)).
{ refine(Ym0 after_blake last(w2n he)Ce _ YGY
(proj2 block_record_floor_checks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaT _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp & Q & Le & _);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yam _ _(YFC _ _(Members _ _ I))after_blake last p u Ce
(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
exact(N.le_trans _ _ _(Rooms key span v I G)Le).
Qed.
End QcYa.

Module Qcia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.

Import QcYa QbGu QaSv Qpj Qnp QiM Qau QoM QBu QbY Qan Qmv QaB Qe7 Qgt Qci QLM Qd5 Qbu.
Local Opaque guestAst Yi evaluate.
Theorem YjcC input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)YMT u ->
exists hp,Yo u hp /\w2n YF<=w2n hp<=w2n Yy /\YFO u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in *.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(YfvM s u YMT M Base eq_refl Path)as(hp & Ptr & Bound).
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YUK ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YUK in I;unfold statT;cbn[List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(Ybqb key(n2w 0)guestAst _ _ false
(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(Yjop entry u YMT M Base Zero eq_refl Tail)as(q & Hq & Room).
unfold Yo in Hq;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr.
rewrite Ptr in Hq;injection Hq as <-;exists hp;auto.
Qed.

Theorem Ygbe input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Yec st ->
exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
w2n YF<=w2n bs /\YFO st(w2n bs).
Proof.
intros D Site;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root _ _ last v(reached_root _ _)Run)
as(u & stop & Path & At & _ & Whole).
pose proof(Yn _ _ _ _ _ _ E At)as Creation.
destruct(YjcC input ctxt s0 k u D Creation)as(bs & Ptr & (Low & High) & Rooms).
pose proof(YN _ _(proj1 M)_ _ Creation)as Cu.
destruct(YaB(Yk2(strlit "bs")80)YAa u stop v eq_refl Whole)
as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_ & _ & _ & Gl).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(Yao _ _(proj1 Qmv.block_pointer_after_init)
(YAa,mid)Cm ltac:(vm_compute;reflexivity)_ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- split;[exact Low|].
intros key span ptr I K;change(FLOOKUP(globals last)key=Some(ValWord ptr))in K;rewrite G in K.
assert(Member:List.In(key,span)statT)by(unfold statT;cbn[List.In]in I|-*;tauto).
assert(Checked:root_keeps YMT=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(Yao _ _(YFC _ _ Member)(YMT,u)Cu
(Checked(key,span)Member)_ _ Whole)in K.
exact(Rooms key span ptr I K).
Qed.
End Qcia.

Module Qa6T.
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
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaE QdN Qcj QD4 QcK QbA QZ.
Import Qac QoB.
Import Qlo Qaa Qag Qab QQ Qaj Qbga Qcf Qeg QaG QkT.

Import Qbt2 Q7H QaL QhN Qnp QtL QaV Qao Qhn QGS QaS Qaf Qad Qcr.


Import Qbdo Qan Qh7 QGH QbCY QHJ.
Local Opaque evaluate.
Import Qpj Qah.
Import QaSv.

Import Qcia Qbk Qba Qmv QaU.
Local Definition Ybr4(p:prog 64):bool:=
match p with DecCall k _ f _ _=>bool_decide(k=strlit "gasv" /\ f=strlit "stack_pop")|_=>false end.
Local Definition YbnX:=outside_names(List.map strlit
["execute_block";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";
"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Local Example quiet_after_init:
forallb(cut_entry Yd6 Ybr4 YbnX)(functions guestAst)=true /\
Ye0 Yd6 Ybr4 YbnX QG.entry_call=true /\
Ye0 Yd6 Ybr4 YbnX(Yh guestFn_op_staticcall)=false /\
Ye0 Yd6 Ybr4 YbnX(Yh guestFn_op_delegatecall)=false /\
root_keeps Yec=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qa6T.

Module QaJO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5.
Import QzU QbL Qat Qae.
Local Opaque Yi guestAst evaluate dispatcher.

 
Section Separated.
Variable cell:word 64.
Definition Ykl(H:N)(p:word 64)(n:N):Prop:=
w2n p+n<=H /\ (w2n p+n<=w2n cell \/ w2n cell+8<=w2n p).


Definition sepH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->Ykl H p c.
Definition sepG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->Ykl H p c.
Lemma Yabz {F} H env pr(s u:state 64 F):sepH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma Yc2Q {F} H env(s:state 64 F)e n a:H<dimword 64 ->sepH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->Ykl H a n.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ya22 _ _ _ P)as(r & I & Le);destruct(YcvD s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold Ykl in *;rewrite Wa by lia;lia.
Qed.
Lemma YiWA {F} H stat(s:state 64 F)e n a:H<dimword 64 ->sepG H stat s ->YbZY stat e n=true ->eval s e=Some(ValWord a) ->Ykl H a n.
Proof.
intros Hd O P E;unfold YbZY in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ya22 _ _ _ P)as(r & I & Le);destruct(Ycn6 s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold Ykl in *;rewrite Wa by lia;lia.
Qed.
Theorem Yi7y {F}(s:state 64 F)x i(p iv k a:word 64)b n H:H<dimword 64 ->
FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->Ykl H p(b*w2n k) ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/
eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->Ykl H a n.
Proof.
intros Hd Lx Li Lt Ln Room E;unfold Ykl in *;destruct(YeKv s i iv k Li)as(M1 & M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(YHu _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->;
cbn[eval]in A1;rewrite Lx in A1;injection A1 as <-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as <-.
- rewrite wadd by(rewrite YVo by exact Mk;nia);rewrite YVo by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite YVo by exact Mk;nia);rewrite YVo by exact Mk;nia.
Qed.
Lemma Yi7D {F}(s:state 64 F)H b E k ie val lo hi r pb:H<dimword 64 ->iok ie s ->aev ie[]E=Some(lo,hi) ->hi*w2n k<=r ->
eval s b=Some(ValWord pb) ->Ykl H pb r ->eval s(Op asm.Add[b;Panop Mul[E;Const k]])=Some val ->
exists w,val=ValWord w /\Ykl H w(r-hi*w2n k).
Proof.
intros Hd Ii Ae Le Eb Rb Ev;unfold Ykl in *.
destruct(YHu _ _ _ _ Ev)as(pa & mb & Ea & Mb & ->);rewrite Eb in Ea;injection Ea as <-.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Y7c ie[]s Ii(Yr1 s)E lo hi ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
exists(pb+xe*k)%w;split;[reflexivity|].
assert(Mk:w2n xe*w2n k<=hi*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YVo by exact Mk';lia);rewrite YVo by exact Mk';lia.
Qed.
Theorem YbTG {F}(x z:state 64 F)args b ls rt(nv:word 64)v:code x=Yi ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\Ykl scratchStart p(w2n nv).
Proof.
intros C(vs & A' & L & _)A(hp & Hp & Low & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in L;destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
destruct(YdK(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|].
unfold Ykl;change(w2n Yy)with 2952790016 in *;change scratchStart with 2952790016 in *;specialize(Room Hle);lia.
Qed.
End Separated.
End QaJO.

Module Qbgb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5.
Import QzU QbL Qat Qae.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaJO.

 
Section SepI.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
 
Variable ispec:funname->list(nat*(N*N)).
Lemma YaRG {F} H env ix(s:state 64 F)e n a:H<dimword 64 ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->YNq stat env ix e n=true ->
eval s e=Some(ValWord a) ->Ykl cell H a n.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(YiWA cell H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(Yc2Q cell H env s e n a Hd O P E)|].
unfold YdBA in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln & Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] & Ib & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(Ya22 _ _ _ Q2)as(r & Ir & Le).
pose proof(YeB1 e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(YHu _ _ _ _ E)as(aa & bb & A1 & B1 & _);cbn[eval]in A1;
cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p & iv & Lx & Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(Yi7y cell s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(unfold Ykl in *;nia)_).
destruct o;[left|right];exact E.
Qed.
Lemma Yk7k {F} H env(s:state 64 F)x e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->eval s e0=Some val ->sepH cell H(decenv stat x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:sepH cell H(ck(neqv x)env)(set_var x val s))by(apply(Yabz cell H env _ s _ O);intros k K;apply YgK;exact(Yru x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as ->.
destruct(YcvD s e0 y c p0 Pf Ev)as(p & Lp & Wa);pose proof(O _ _ _(YaFj _ _ _ Ag)Lp)as Bd.
unfold Ykl in *;rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as ->.
destruct(Ycn6 s e0 g c p0 Gf Ev)as(p & Lp & Wa);pose proof(Og _ _ _(YaFj _ _ _ Ag)Lp)as Bd.
unfold Ykl in *;rewrite Wa by lia;lia.
Qed.
Lemma sep_decI_ok {F} H env ie(s:state 64 F)y e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->eval s e0=Some val ->sepH cell H(decI stat y e0 env ie)(set_var y val s).
Proof.
intros Hd O Og Ii Ev.
assert(Kp:sepH cell H(ck(neqv y)env)(set_var y val s))by(apply(Yabz cell H env _ s _ O);intros k K;apply YgK;exact(Yru y k K)).
pose proof(Yk7k H env s y e0 val Hd O Og Ev)as Df.
unfold decI;destruct(dpat e0)as[[[[gl x]E]k]|]eqn:Dp;[|exact Df].
pose proof(YfRT e0 gl x E k Dp)as Sh.
destruct(if gl then aget stat x else aget env x)as[r|]eqn:Ag;[|exact Df];destruct(aev ie[]E)as[[lo hi]|]eqn:Ae;[|exact Df].
destruct(hi*w2n k<=?r)eqn:Le;[|exact Df];apply N.leb_le in Le.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as ->.
rewrite Sh in Ev;destruct(YHu _ _ _ _ Ev)as(pa & mb & Ea & _ & _).
assert(Rb:Ykl cell H pa r).
{ destruct gl;cbn[eval]in Ea;[exact(Og _ _ _(YaFj _ _ _ Ag)Ea)|exact(O _ _ _(YaFj _ _ _ Ag)Ea)]. }
destruct(Yi7D cell s H _ E k ie(ValWord p0)lo hi r pa Hd Ii Ae Le Ea Rb Ev)as(w & Q & B);injection Q as ->;exact B.
Qed.
Lemma Yk7o {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ykl cell H a n.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(YaRG H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma Yk7n {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=false ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->
inS f=true /\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ykl cell H a r.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si & A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(YaRG H env ix s x r a Hd O Oi Og P E).
Qed.
Section ActI.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkI_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkI isW wreq spec inS stat ispec se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[chkI]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassign ie[]x e0);split;[exact A|split;[|split;[|split]]].
+ exact(sep_decI_ok H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply YgK;exact(Yru x k K).
+ exact(Yco8[]s x e0 val ie Ii(Yr1 s)H0).
+ exact(YDD se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[tauto|split;[|split;[|split]]].
+ apply(Yabz cell H env _ s u O);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(YakG[](p,s)ie None u eq_refl Ii(Yr1 s)H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(YEb(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yr1 s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+ exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+ apply(Yabz cell H env _ s _ O);intros k K;reflexivity.
+ exact(Ya5z g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkI];rewrite(YaV8 _ 7 J Cl),!YaM1;exact A|split;[|split;[|split]]];
[apply(Yabz cell H env _ s u O);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|refine(Ya5w _ _ u Cl(YakG[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yr1 _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+ apply(Yabz cell H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(Y6G se s _ key So);intros x N;rewrite YgK by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(YDD se _ key sh val So' Hs)end. }
3:{ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(Yabz cell H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(YaAA s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(YbTG cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-;unfold Ykl in *;lia.
Qed.
Theorem sep_chkI_sound se env ix ie q(u:state 64 F):chkI isW wreq spec inS stat ispec se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' & env' & ix' & ie' & A' & O' & Oi' & Ii' & S');exact(sep_chkI_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActI.
Lemma sep_storeI_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(panLang.Store de dv)=true ->Yi5 de=None ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ykl cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkI]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Yaik se s dv v n So V Vs);exact(YaRG H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D).
Qed.
Lemma sep_byteI_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(StoreByte de dv)=true ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->Ykl cell H dst 1.
Proof. intros Hd A O Oi Ii Og D;cbn[chkI]in A;exact(YaRG H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D). Qed.
Lemma sep_entry_okI {F} H(s:state 64 F)f args bd ls rt:H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->
fcheckI isW wreq spec inS stat ispec f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ykl cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
chkI isW wreq spec inS stat ispec(params f)(env0 spec f)[] (ie0 ispec f)bd=true /\sepH cell H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0 ispec f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs & Av & L & _)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckI,ie0,env0,pname,params in *;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YaIC _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Yby3 ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YaxX _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(YNu _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YNu _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YaIC _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalI.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkI isW wreq spec inS stat ispec se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckI isW wreq spec inS stat ispec f=true.
Lemma Yk7m {G}(x:state 64 G):iok[]x.
Proof. intros y lo hi[]. Qed.
Theorem sep_actI_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkI isW wreq spec inS stat ispec se env ix ie q=true /\sepH cell H env u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkI_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(Yk7m _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(YakS rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(YakS rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
pose proof(cokI_of isW wreq spec inS stat ispec se env ix ie p f args Ap Here)as Cok;unfold cokI in Cok;apply andb_true_iff in Cok as(Cok & Ci);rewrite Wf in Ci;cbn[orb]in Ci.
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold Yco7 in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(Y7c ie[]s Iip(Yr1 s)x l h v Ae Ev)as(w & -> & Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs & Av & _);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
destruct(Yk7n H env _ f args s Hd Cok Wf Op Oix(HGall p s(Yjv isW rb start _ _ _ _ A)))as(Si & Bds).
pose proof(YN _ _ C _ _(Yjv isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okI H s f args bd ls rt Hd Cs En(Fall f Si)Bds Iarg)as(Ab & Ob & Sb & Ib).
refine(sep_chkI_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yjv isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(Yjv isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actI_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yi5 de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ykl cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_storeI_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actI_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->Ykl cell H dst 1.
Proof.
intros A D;destruct(sep_actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_byteI_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))D).
Qed.
Theorem sep_actI_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YJ q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ykl cell H a n.
Proof.
intros A Here Wf;destruct(sep_actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(Yk7o H env _ f args s Hd(proj1(proj1(andb_true_iff _ _)(cokI_of isW wreq spec inS stat ispec se env ix ie q f args Ap Here)))Wf Op(okIx_app _ _ s(okIx_ixi ie s Iip)Oip)(HGall _ _(Yjv isW rb start _ _ _ _ A))).
Qed.
End GlobalI.
End SepI.
End Qbgb.

Module Qbh3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
 
Definition hard4_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f && negb(YaCv f) |_=>false end.
Definition Yi1b:=filter(fun it=>negb(YaCv(fst it)))YbHL.
Fixpoint hc_grow4(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow4 n(bad++map fst(filter(fun it=>negb(YacZ(fst it)bad) &&existsb(fun g=>YacZ g bad)(snd it))Yi1b))end.
Definition YiZ0:=Eval vm_compute in hc_grow4 40(filter(fun f=>isW3 f && negb(YaCv f))(map fst(functions guestAst))).
Definition hard4_allowed f:=negb(YacZ f YiZ0).
Local Example b4_marked_ok:forallb(YaE hard4_call hard4_allowed)(functions guestAst)=true /\
excludes_site hard4_call hard4_allowed(bodyof b2R)=true /\Yoh b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yhr9 args:wreq3(strlit "memcpy")args=wreq1(strlit "memcpy")args.
Proof.
assert(B1:bool_decide(strlit "memcpy"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memcpy"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma YlSq args:wreq3(strlit "memzero")args=wreq1(strlit "memzero")args.
Proof.
assert(B1:bool_decide(strlit "memzero"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memzero"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma Yfku f args:bool_decide(f=strlit "sha256")=false ->bool_decide(f=strlit "ripemd160")=false ->wreq3 f args=wreq1 f args.
Proof. intros B1 B2;unfold wreq3;rewrite B1,B2;reflexivity. Qed.
Local Opaque Yi guestAst evaluate dispatcher.
End Qbh3.

Module Qa6U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Definition YbUF:renv:=[(strlit "b2_v",128)].
Import Q4s Qbh3.
Lemma Ycjs {F}(s:state 64 F)args bd ls rt rs c:code s=Yi ->QJ.entry_call s(strlit "memcpy")args bd ls rt ->
wreq1(strlit "memcpy")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ykl c scratchStart a n) ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YlSu args rs W)as(d & sr & n & w & -> & Cv & ->);destruct ProofBatch0084.Qatk.helper_decls as(_ & _ & Dc).
destruct(Ydi s _[d;sr;n]bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
destruct(Ydi s _[d;sr;n]_ ls rt _ _ _ 2%nat(strlit "n")n C En Dc eq_refl eq_refl)as(len & _ & El & Hl).
rewrite(YaAA s n w Cv)in El;injection El as <-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit & Gap);pose proof ProofBatch0084.Qatk.scratch_room2.
refine(Yb3B _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.

Definition Yfvi f:=YaGS f ||bool_decide(f=strlit "memcpy").
Definition hard4_allowed f:=existsb(fun k=>bool_decide(f=strlit k)) ["pre_blake2f";"blake2b_f";"blake2_g";"alloc";"heap_mark";"heap_release";"trap_with";"charge_gas";"memcpy";"st_le64";"st_le32"].
Definition hard4_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f && negb(Yfvi f) |_=>false end.
Local Example separated_blake_checks:
chkI isW3 wreq3 b2sp inB YbUF b2isp[] [] [] [] (bodyof b2R)=true /\
forallb(fcheckI isW3 wreq3 b2sp inB YbUF b2isp)b2S=true /\
root_keeps(bodyof b2R)=true /\Yoh b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example b4_marked_ok:forallb(YaE hard4_call hard4_allowed)(functions guestAst)=true /\
excludes_site hard4_call hard4_allowed(bodyof b2R)=true /\Yoh b2R=true.

Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma b2HG {F}(en:state 64 F)cell: code en=Yi ->YFO en(w2n cell) ->w2n cell<=scratchStart ->forall q s,reached(bodyof b2R)en q s ->sepG cell scratchStart YbUF s.
Proof.
intros C Rooms Low q s At g c v[Eq|[]]G;injection Eq as <- <-.
assert(Member:List.In(strlit "b2_v",128)statT)by(unfold statT;cbn[List.In];tauto).
pose proof(proj2(proj2 b2_ok))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(Yam _ _(YFC _ _ Member)_ _ _ _ C(K _ Member)At))in G.
pose proof(Rooms(strlit "b2_v")128 v(or_intror(or_intror(or_intror(or_introl eq_refl))))G)as Bound;unfold Ykl;lia.
Qed.
Local Lemma b2fall f:inB f=true ->fcheckI isW3 wreq3 b2sp inB YbUF b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 separated_blake_checks))as A;rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.

Theorem Ybn5 {F}(caller:state 64 F)args ls rt ev c:
code caller=Yi ->
QJ.entry_call caller b2R args(bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->w2n c<w2n ev ->w2n c<=scratchStart ->
let en:=set_locals ls(dec_clock caller)in YFO en(w2n c) ->
(forall y sh args' tl(s:state 64 F),reached(bodyof b2R)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
YeI(bodyof b2R)en c.
Proof.
intros C Entry Ev Fr Below Low en Rooms HAall;destruct b4_marked_ok as(Cl & X & Port).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Empty:sepH c scratchStart[]en)by(intros x k p I;destruct I).
pose proof(proj1 separated_blake_checks)as Root.
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(Yaus isW3(bodyof b2R)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Yi5 de)as[k|]eqn:K.
+ exact(YaQl caller s b2R args(bodyof b2R)ls rt de dv k dst v ev c C Port Entry Ev
(Yjv _ _ _ _ _ _ _ A)Fr Out K D V).
+ pose proof(sep_actI_store c isW3 wreq3 b2sp inB YbUF b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root
(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit & [Under|Over]);[apply YWe;exact Under|apply YaaM;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actI_byte c isW3 wreq3 b2sp inB YbUF b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root
(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 de dv s dst A D)as Le.
destruct Le as(_ & [Under|Over]);[subst c;pose proof(YaMF dst);lia|exact(YbDn c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YN _ _ Ce _ _(Yjv _ _ _ _ _ _ _ A))as Cs.
destruct(YaGS f)eqn:Ez.
+ apply orb_true_iff in Ez as[Cg|Hh].
* apply bool_decide_spec in Cg;subst f.
pose proof(YBm caller b2R args(bodyof b2R)ls rt ev C Port Entry Ev _ _(Yjv _ _ _ _ _ _ _ A))as Evs.
exact(YbDV s args' bd ls' rt' ev c Cs Evs En Fr Out).
* exact(Ybss s f args' bd ls' rt' Cs Hh En c).
+ destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
* apply bool_decide_spec in Copy;subst f.
destruct(sep_actI_wcall c isW3 wreq3 b2sp inB YbUF b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root
(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 p s _ args' A Here Wf)as(rs & Wq & Rg).
rewrite Yhr9 in Wq;exact(Ycjs s args' bd ls' rt' rs c Cs En Wq Rg).
* exfalso;pose proof(YaT hard4_call hard4_allowed Cl _ _ _ _ Ce X(Yjv _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[hard4_call]in M;unfold Yfvi in M;rewrite Wf,Ez,Copy in M;discriminate M.
Qed.
End Qa6U.

Module Qbzm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Lemma YcGe {F}(s:state 64 F)args bd ls rt rs c:code s=Yi ->QJ.entry_call s(strlit "memzero")args bd ls rt ->
wreq1(strlit "memzero")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ykl c scratchStart a n) ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YlSv args rs W)as(d & n & w & -> & Cv & ->);destruct ProofBatch0084.Qatk.helper_decls as(_ & Dz & _).
destruct(Ydi s _[d;n]bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
destruct(Ydi s _[d;n]_ ls rt _ _ _ 1%nat(strlit "n")n C En Dz eq_refl eq_refl)as(len & _ & El & Hl).
rewrite(YaAA s n w Cv)in El;injection El as <-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit & Gap);pose proof ProofBatch0084.Qatk.scratch_room2.
refine(Ya6l _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.
Theorem Ye9N {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "st_be64")args bd ls rt ->
forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+8<=scratchStart ->w2n c+8<=w2n e0 ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.Qatk.sb_ok as(Root & Fl & Cl & X);destruct ProofBatch0084.Qatk.helper_decls as(Ds & _).
destruct(Ydi s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ce:code en=Yi)by exact C.
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be64"))en(DecCall y sh(strlit "alloc")args' tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp /\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaT sb_mark sbS Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",8)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as <- <-;unfold Ya in Hp;rewrite Hp in L;injection L as <-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okGLo(w2n c+8) []u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo(w2n c+8) [(strlit "p",8)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as <- <-;unfold Ya in Hp;rewrite Hp in L;injection L as <-;exact Hc. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS f=true ->fcheck sbW sbreq sbspec sbS[]f=true).
{ intros f M;apply existsb_exists in M as(g & I & E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(Yaus sbW(bodyof(strlit "st_be64"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Yi5 de)as[k|]eqn:K.
+ exfalso;pose proof(YaT sb_mark sbS Cl _ _ _ _ Ce X(Yjv _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+ exact(YcGE sbW sbreq sbspec sbS[]scratchStart(w2n c+8)_ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YcGD sbW sbreq sbspec sbS[]scratchStart(w2n c+8)_ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
Theorem Yg9P {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "st_be32")args bd ls rt ->
forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+4<=scratchStart ->w2n c+8<=w2n e0 ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.Qatk.sb32_ok as(Root & Fl & Cl & X);pose proof ProofBatch0084.Qatk.sb32_decl as Ds.
destruct(Ydi s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ce:code en=Yi)by exact C.
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be32"))en(DecCall y sh(strlit "alloc")args' tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp /\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaT sb_mark sbS32 Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",4)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as <- <-;unfold Ya in Hp;rewrite Hp in L;injection L as <-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okGLo(w2n c+8) []u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo(w2n c+8) [(strlit "p",4)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as <- <-;unfold Ya in Hp;rewrite Hp in L;injection L as <-;exact Hc. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS32 f=true ->fcheck sbW sbreq sbspec sbS32[]f=true).
{ intros f M;apply existsb_exists in M as(g & I & E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(Yaus sbW(bodyof(strlit "st_be32"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Yi5 de)as[k|]eqn:K.
+ exfalso;pose proof(YaT sb_mark sbS32 Cl _ _ _ _ Ce X(Yjv _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+ exact(YcGE sbW sbreq sbspec sbS32[]scratchStart(w2n c+8)_ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YcGD sbW sbreq sbspec sbS32[]scratchStart(w2n c+8)_ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
End Qbzm.

Module Qbzn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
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
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0[]rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
Theorem YebX b0 e0 q(s:state 64 F)f args:
act isW rb start b0 e0 q s ->YJ q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->L<=w2n a /\w2n a+n<=H.
Proof.
intros A Here Wf.
destruct(Yd8j isW wreq spec inS stat H L rb start se0 en0 C Hd HS HAall Root HGall HGlall Ro Rl Rs Fall _ _ _ _ A)
as(se & env & ix & Ap & Op & Olp & Oip & Sp).
pose proof(Ychu isW wreq spec inS stat se env ix q f args Ap Here)as Check.
unfold callok in Check;rewrite Wf in Check;destruct(wreq f args)as[rs|];[|discriminate Check].
exists rs;split;[reflexivity|];intros x n a Member E;rewrite forallb_forall in Check.
pose proof(Yjv isW rb start _ _ _ _ A)as R.
split.
- exact(YdNR stat H L env ix s x n a Hd Op Olp Oip(HGall _ _ R)(HGlall _ _ R)(Check(x,n)Member)E).
- exact(Yaxy isW wreq spec inS stat H env ix s x n a Hd Op Oip(HGall _ _ R)(Check(x,n)Member)E).
Qed.
End BGlobal.
End Qbzn.

Module QbJN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzm Qbzn.

 
Theorem Ybph {F}(caller:state 64 F)r args ls rt ev c:
In r closed ->Yoh r=true ->code caller=Yi ->
QJ.entry_call caller r args(bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
YeI(bodyof r)en c.
Proof.
intros Ir Port C Entry Ev Fr Below en HAall.
destruct ProofBatch0084.Qatk.hard2_closed as(Hc2 & Xs).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof r)en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rl:okLo(w2n c+8) []en)by(intros g k p[]).
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(Yaus isW1(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Yi5 de)as[k|]eqn:K.
+ exact(YaQl caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev
(Yjv _ _ _ _ _ _ _ A)Fr Out K D V).
+ exact(YcGE isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(Ya20 r Ir)
(okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (Ya21 r Ir)b0 e0 de dv s dst v A K D V c(N.le_refl _)).
- intros b0 e0 de dv s dst A D E.
exact(YcGD isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(Ya20 r Ir)
(okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (Ya21 r Ir)b0 e0 de dv s dst A D c(N.le_refl _)E).
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YN _ _ Ce _ _(Yjv _ _ _ _ _ _ _ A))as Cs.
destruct(YaGS f)eqn:Ez.
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YBm caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(Yjv _ _ _ _ _ _ _ A))as Evs.
exact(YbDV s args' bd ls' rt' ev c Cs Evs En Fr Out).
- exact(Ybss s f args' bd ls' rt' Cs Hh En c). }
destruct(YebX isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(Ya20 r Ir)
(okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (Ya21 r Ir)b0 e0 p s f args' A Here Wf)as(rs & Wq & Rg).
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ykl c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold Ykl;auto. }
destruct(bool_decide(f=strlit "memzero"))eqn:Bz;[apply bool_decide_spec in Bz;subst f;exact(YcGe s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "memcpy"))eqn:Bc;[apply bool_decide_spec in Bc;subst f;exact(Ycjs s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "st_be32"))eqn:B4.
{ apply bool_decide_spec in B4;subst f.
destruct(Yd6e args' rs Wq)as(d & v & -> & ->);pose proof ProofBatch0084.Qatk.sb32_decl as Ds.
destruct(Ydi s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w & _ & Ew & _).
exact(Yg9P s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))). }
destruct(bool_decide(f=strlit "st_be64"))eqn:Bs.
+ apply bool_decide_spec in Bs;subst f.
destruct(YcF2 args' rs Wq)as(d & v & -> & ->);destruct ProofBatch0084.Qatk.helper_decls as(Ds & _).
destruct(Ydi s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w & _ & Ew & _).
exact(Ye9N s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
+ exfalso.
pose proof(proj1(forallb_forall _ _)Xs r Ir)as X.
pose proof(YaT Ydyl Yexh Hc2 _ _ _ _ Ce X(Yjv _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Ydyl]in M;
unfold YaCv in M;rewrite Wf,Ez,Bz,Bc,Bs,B4 in M;discriminate M.
Qed.
End QbJN.

Module QbOd.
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
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaE QdN Qcj QD4 QcK QbA QZ.
Import Qac QoB.
Import Qlo Qaa Qag Qab QQ Qaj Qbga Qcf Qeg QaG QkT.

Import Qbt2 Q7H QaL QhN Qnp QtL QaV Qao Qhn QGS QaS Qaf Qad Qcr.


Import Qbdo Qan Qh7 QGH QbCY QHJ.
Local Opaque evaluate.
Import Qpj Qah.
Import QaSv.

Import Qcia Qbk Qba Qmv QaU.
Import Qa6T Qa6U QY0 QbU.
Import QbJN.
Definition Ybbf:=List.map strlit
["pre_ecrecover";"pre_modexp";"pre_alt_bn128_add";"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";"pre_kzg_point_evaluation";"pre_p256verify"].
Local Example classify_handlers:forallb
(fun f=>existsb(fun k=>bool_decide(f=k))
(Qhn.closed ++ Ybbf ++ List.map strlit["pre_blake2f";"pre_ripemd160";"pre_sha256"]))
YaYa=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Ybnh f:Yoh f=true ->
f<>strlit "pre_blake2f" ->f<>strlit "pre_ripemd160" ->f<>strlit "pre_sha256" ->
List.In f Qhn.closed \/ List.In f Ybbf.
Proof.
intros P B R S;apply existsb_exists in P as(k & I & E);apply bool_decide_spec in E;subst k.
pose proof(proj1(forallb_forall _ _)classify_handlers f I)as H.
apply existsb_exists in H as(k & J & E);apply bool_decide_spec in E;subst k.
rewrite !in_app_iff in J;cbn[List.map List.In]in J;destruct J as[J|[J|J]];[now left|now right|];destruct J as[J|[J|[J|[]]]];congruence.
Qed.
End QbOd.

Module Qblx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qyq QtW QHh Qcr Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
 






Definition mid2(f:funname):bool:=YaCv f ||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "u256_to_be32").


Definition Yi09:=filter(fun it=>negb(mid2(fst it)))YbHL.
Fixpoint hc_grow3(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow3 n(bad++map fst(filter(fun it=>negb(YacZ(fst it)bad) &&existsb(fun g=>YacZ g bad)(snd it))Yi09))end.








Local Example u256_decl:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(bodyof(strlit "u256_to_be32"),One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yd6f args rs:wreq1(strlit "u256_to_be32")args=Some rs ->exists a d,args=[a;d] /\rs=[(d,32)].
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
Hypothesis Fr:YG ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YJj rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis Mst:mapped(set_locals ls(dec_clock caller)).



End B2.

 
End Qblx.

Module Qbzo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Import Qua Qbh3 Qblx Qblw Qadn QdP.
Open Scope N_scope.
 
Definition handled3(f:funname):bool:=YaCv f ||bool_decide(f=strlit "sha256") ||bool_decide(f=strlit "u256_to_be32").
Definition Ydym(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f && negb(handled3 f) |_=>false end.
Definition Yi1a:=filter(fun it=>negb(handled3(fst it)))YbHL.
Fixpoint hc_grow3b(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow3b n(bad++map fst(filter(fun it=>negb(YacZ(fst it)bad) &&existsb(fun g=>YacZ g bad)(snd it))Yi1a))end.
Definition YiZZ:=Eval vm_compute in hc_grow3b 40(filter(fun f=>isW3 f && negb(handled3 f))(map fst(functions guestAst))).
Definition Yexi f:=negb(YacZ f YiZZ).
Definition Yg6b:=map strlit["pre_sha256";"pre_kzg_point_evaluation"].
Local Example b3m_ok:forallb Yoh closed3=true /\forallb(YaE Ydym Yexi)(functions guestAst)=true /\
forallb(fun r=>excludes_site Ydym Yexi(bodyof r))Yg6b=true /\(forall r,In r Yg6b ->In r closed3).
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|intros r I;vm_compute in I|-*;tauto]]]. Qed.
Lemma YlSr args rs:wreq3(strlit "sha256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq3;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Lemma YlEY args:wreq3(strlit "u256_to_be32")args=wreq1(strlit "u256_to_be32")args.
Proof. exact(Yfku(strlit "u256_to_be32")args ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)). Qed.
Local Opaque Yi guestAst evaluate dispatcher.

Section B3.
Context {F:Type}(caller:state 64 F)(r:funname)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis Ir:In r closed3.
Hypothesis C:code caller=Yi.
Hypothesis Entry:QJ.entry_call caller r args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YG ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YJj rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis ShaSt:forall q(u:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))q u ->
exists st pad,FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad) /\
w2n st+64<=scratchStart /\w2n pad+128<=scratchStart.



End B3.

 
End Qbzo.

Module QaWP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzm Qbzn.
Theorem YhZT {F} isW wreq spec inS(rb:prog 64)(en:state 64 F)en0 c:
code en=Yi ->chk isW wreq spec inS[] []en0[]rb=true ->(forall f,inS f=true ->fcheck isW wreq spec inS[]f=true) ->
okH scratchStart en0 en ->okLo(w2n c+8)en0 en ->
(forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
(forall de dv(u:state 64 F),reached rb en(panLang.Store de dv)u ->Yi5 de=None) ->
(forall b0 e0 p s f args bd ls rt,act isW rb en b0 e0 p s ->YJ p f args ->isW f=true ->QJ.entry_call s f args bd ls rt ->
(exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a /\w2n a+n<=scratchStart) ->
YeI bd(set_locals ls(dec_clock s))c) ->
YeI rb en c.
Proof.
intros Ce Root Fall Ro Rl HAall NoEv Calls.
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached rb en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(GL:forall q(u:state 64 F),reached rb en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
apply(Yaus isW rb en c).
- intros b0 e1 de dv u dst v A D V.
pose proof(NoEv de dv u(Yjv _ _ _ _ _ _ _ A))as K.
exact(YcGE isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YcGD isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s f args bd ls rt A Here Wf En.
exact(Calls b0 e1 p s f args bd ls rt A Here Wf En
(YebX isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 p s f args A Here Wf)).
Qed.

Theorem YlEW {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "u256_to_be32")args bd ls rt ->
forall d e0,nth_error args 1=Some d ->eval s d=Some(ValWord e0) ->w2n e0+32<=scratchStart ->w2n c+8<=w2n e0 ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QaAC.u_ok as(Root & Fl & Cl & X & Du).
destruct(Ydi s _ args bd ls rt _ _ _ 1%nat(strlit "out")d C En Du eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ce:code en=Yi)by exact C.
apply(YhZT isWu wreq1(fun _=>[])inSu _ en[(strlit "out",32)]c Ce Root).
- intros f M;apply existsb_exists in M as(g & I & E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I).
- intros x c0 p0[Eq|[]]L;injection Eq as <- <-;unfold Ya in Hp;rewrite Hp in L;injection L as <-;exact Room.
- intros x c0 p0[Eq|[]]L;injection Eq as <- <-;unfold Ya in Hp;rewrite Hp in L;injection L as <-;exact Hc.
- intros y sh args' tl u R;exfalso;pose proof(YaT sb_mark YcEx Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M.
- intros de dv u R;pose proof(YaT sb_mark YcEx Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;
destruct(Yi5 de);[discriminate M|reflexivity].
- intros b0 e1 p0 s0 f args' bd' ls' rt' A Here Wf En'(rs & Wq & Rg).
unfold isWu in Wf;apply bool_decide_spec in Wf;subst f.
pose proof(YN _ _ Ce _ _(Yjv _ _ _ _ _ _ _ A))as Cs.
destruct(YcF2 args' rs Wq)as(d' & v & -> & ->).
destruct(Ydi s0 _[d';v]bd' ls' rt' _ _ _ 0%nat(strlit "p")d' Cs En'(proj1 ProofBatch0084.Qatk.helper_decls)eq_refl eq_refl)as(w & _ & Ew & _).
exact(Ye9N s0 _ bd' ls' rt' c Cs En' d' w eq_refl Ew(proj2(Rg d' 8 w(or_introl eq_refl)Ew))(proj1(Rg d' 8 w(or_introl eq_refl)Ew))).
Qed.
End QaWP.

Module QdqN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.

Theorem YjnL {F}(s:state 64 F)f args' bd ls' rt' c:
mapped s ->YIS s YNx YPS ->w2n YF<=w2n c ->
QJ.entry_call s f args' bd ls' rt' ->handled3 f=true ->YaGS f=false ->
forall rs,wreq3 f args'=Some rs ->
(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a /\w2n a+n<=scratchStart) ->
YnE c s bd ls'.
Proof.
intros M G Front En H3 Ez rs Wq Rg.
pose proof(proj1 M)as Cs.
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd.
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ykl c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold Ykl;auto. }
assert(Whole:YeI bd(set_locals ls'(dec_clock s))c ->YnE c s bd ls').
{ intros Writes r t Run _;exact(YgH bd(set_locals ls'(dec_clock s))c Cs Writes(bd,set_locals ls'(dec_clock s)) (reached_root _ _)
(checked_callee _ _ _ _ _ _ Cs En)r t Run). }
pose proof H3 as Hf';unfold handled3,YaCv in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bh]|Bu].
* apply bool_decide_spec in Bz;subst f;rewrite YlSq in Wq;apply Whole;exact(YcGe s args' bd ls' rt' rs c Cs En Wq Sep).
* apply bool_decide_spec in Bc;subst f;rewrite Yhr9 in Wq;apply Whole;exact(Ycjs s args' bd ls' rt' rs c Cs En Wq Sep).
* apply bool_decide_spec in Bs;subst f.
rewrite(Yfku(strlit "st_be64")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(YcF2 args' rs Wq)as(d & v & -> & ->).
destruct(Ydi s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En(proj1 ProofBatch0084.Qatk.helper_decls)eq_refl eq_refl)as(w & _ & Ew & _).
apply Whole;exact(Ye9N s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
* apply bool_decide_spec in Bs;subst f.
rewrite(Yfku(strlit "st_be32")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(Yd6e args' rs Wq)as(d & v & -> & ->).
destruct(Ydi s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En ProofBatch0084.Qatk.sb32_decl eq_refl eq_refl)as(w & _ & Ew & _).
apply Whole;exact(Yg9P s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))).
* apply bool_decide_spec in Bh;subst f.
destruct(YlSr args' rs Wq)as(a & b & d & -> & ->).
destruct(Ydi s _ _ bd ls' rt' _ _ _ 2%nat(strlit "out")d Cs En s_decl eq_refl eq_refl)as(o & _ & Eo & _).
destruct(Rg d 32 o(or_introl eq_refl)Eo)as(Lo & Hi).
exact(Yg6d s a b d bd ls' rt' o c M G En Eo ltac:(lia)Front Lo).
* apply bool_decide_spec in Bu;subst f;rewrite YlEY in Wq.
destruct(Yd6f args' rs Wq)as(a0 & d & -> & ->).
destruct(Ydi s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En Qblx.u256_decl eq_refl eq_refl)as(w & _ & Ew & _).
apply Whole;exact(YlEW s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 32 w(or_introl eq_refl)Ew))(proj1(Rg d 32 w(or_introl eq_refl)Ew))).
Qed.
End QdqN.

Module QbOe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.
Import QdqN.
Local Definition kr:=strlit "pre_kzg_point_evaluation".
Local Example sha_kept:
keeps_key(strlit "sha_st")Ycfe(bodyof kr)=true /\
keeps_key(strlit "sha_pad")Ycfe(bodyof kr)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YbtD {F} (contracts:funname->list(nat*N)) (inside:funname->bool)(caller:state 64 F)args ls rt ev c:
chk isW3 wreq3 contracts inside[] [] [] [] (bodyof kr)=true ->
(forall f,inside f=true ->fcheck isW3 wreq3 contracts inside[]f=true) ->
mapped caller ->YIS caller YNx YPS ->
w2n YF<=w2n c ->
QJ.entry_call caller kr args(bodyof kr)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof kr)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
YnE c caller(bodyof kr)ls.
Proof.
intros Root Fall M G Front Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:Yoh kr=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof kr)en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rl:okLo(w2n c+8) []en)by(intros g k p[]).
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YaFb isW3(bodyof kr)en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(YaC2 _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yi5 de)as[k|]eqn:K end.
* exact(YaQl caller s kr args(bodyof kr)ls rt _ _ k dst v ev c C Port Entry Ev
(Yjv _ _ _ _ _ _ _ A)Fr Out K D V).
* exact(YcGE isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root
(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 _ _ s dst v A K D V c(N.le_refl _)).
+ intros dst D;exact(YcGD isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root
(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 _ _ s dst A D c(N.le_refl _)).
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(Yjv _ _ _ _ _ _ _ A)as R.
pose proof(YN _ _ Ce _ _ R)as Cs.
destruct(YaGS f)eqn:Ez.
{ assert(Writes:YeI bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YBm caller kr args(bodyof kr)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YbDV s actual bd als art ev c Cs Evs En Fr Out).
- exact(Ybss s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(YgH bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
assert(H3:handled3 f=true).
{ destruct(handled3 f)eqn:H3;[reflexivity|].
destruct Qbzo.b3m_ok as(_ & Cl & Xs & _).
pose proof(proj1(forallb_forall _ _)Xs kr(or_intror(or_introl eq_refl)))as X.
pose proof(YaT Ydym Yexi Cl _ _ _ _ Ce X R)as Bad.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Ydym]in Bad;rewrite Wf,H3 in Bad;discriminate Bad. }
destruct(YebX isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root
(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 p s f actual A Here Wf)as(rs & Wq & Rg).
refine(YjnL s f actual bd als art c(path_mapped _ en _ _ M R)_ Front En H3 Ez rs Wq Rg).
destruct sha_runtime_checks as(S & P & _).
unfold YIS;rewrite(proj2(Yam _ _ S _ _ _ _ Ce(proj1 sha_kept)R)),
(proj2(Yam _ _ P _ _ _ _ Ce(proj2 sha_kept)R));exact G.
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbOe.

Module QbOf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo.
Definition Ybgx:=strlit "pre_kzg_point_evaluation".
Definition YeDL:=Eval vm_compute in rootS3 Ybgx.
Definition YjnM:=Eval vm_compute in iter3 16 YeDL[].
Definition YaWA:=tlook YjnM.
Definition kzg_in f:=memb f(YeDL).
Example kzg_check:chk isW3 wreq3 YaWA kzg_in[] [] [] [] (bodyof Ybgx)=true /\
forallb(fcheck isW3 wreq3 YaWA kzg_in[])(YeDL)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbtC f:kzg_in f=true ->fcheck isW3 wreq3 YaWA kzg_in[]f=true.
Proof. intro M;pose proof(proj2 kzg_check)as A;rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
End QbOf.

Module QbXF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import QB1 Q7o.
Definition Ya2t:=List.map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Definition Yed3:=Eval vm_compute in flat_map rootS3 Ya2t.
Definition YhM6:=Eval vm_compute in iter3 16 Yed3[].
Definition bn_req(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else
if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook YhM6 f.
Definition bn_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(bn_req f,[])].

Definition bn_in f:=memb f Yed3.
Example bn_check:forallb(fun r=>chkA isW3 wreq3 bn_contract bn_in[] [] [] [] [] (bodyof r))Ya2t=true /\
forallb(fcheckA isW3 wreq3 bn_contract bn_in[])Yed3=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yed2 f:bn_in f=true ->fcheckA isW3 wreq3 bn_contract bn_in[]f=true.
Proof. intro M;pose proof(proj2 bn_check)as A;rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
End QbXF.

Module Qcib.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU Qab QaC QDe QaY.
Local Opaque Yi guestAst evaluate.
 
Import QB1 Qbgb QaJO.
Section SepA.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Lemma Yc8W rl {F} H env ie(s:state 64 F)e n a:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->rok rl s ->iptr rl stat env ie e n=true ->eval s e=Some(ValWord a) ->Ykl cell H a n.
Proof.
intros Hd O G Oi R P E;unfold iptr in P.
destruct(ipat2 e)as[[[b E0]k]|]eqn:Ip.
2:{ destruct(gpat2 e)as[[[g E0]k]|]eqn:Gp;[|exact(Yc2Q cell H env s _ n a Hd O P E)].
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(Yc2Q cell H env s _ n a Hd O P E)].
destruct(aget stat g)as[r|]eqn:Ag;[|exact(Yc2Q cell H env s _ n a Hd O P E)].
apply N.leb_le in P;pose proof(Yf3V e g E0 k Gp)as ->.
destruct(YHu _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(G _ _ _(YaFj _ _ _ Ag)Ea)as Rm;unfold Ykl in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Y7c ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YVo by exact Mk';lia);rewrite YVo by exact Mk';lia. }
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(Yc2Q cell H env s _ n a Hd O P E)].
pose proof(Ygc5 e b E0 k Ip)as ->.
destruct(Ya22 _ _ _ P)as(r & Ir & Le).
destruct(YHu _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(O _ _ _ Ir Ea)as Rm;unfold Ykl in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Y7c ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YVo by exact Mk';lia);rewrite YVo by exact Mk';lia.
Qed.
Section ActA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkA_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkA isW wreq alts inS stat se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[chkA]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassignA ie x e0);split;[exact A|split;[|split;[|split]]].
+ exact(sep_decI_ok cell isW wreq(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply YgK;exact(Yru x k K).
+ exact(iassignA_ok isW wreq alts inS s x e0 val ie Ii H0).
+ exact(YDD se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exits_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[exact A|split;[|split;[|split]]].
+ apply(Yabz cell H env _ s u O);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(YakG[](p,s)ie None u eq_refl Ii(Yr1 s)H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(YEb(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(Yam4 ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,ix,(refT[]g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
exact(refT_ok[]g ie s w Ii(Yr1 s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(Yam4 ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,ix,(refF g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
subst w;exact(refF_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yr1 s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+ apply(Yabz cell H env _ s _ O);intros k K;reflexivity.
+ exact(Ya5z g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkA];rewrite(YaV8 _ 7 J Cl),!YaM1;exact A|split;[|split;[|split]]];
[apply(Yabz cell H env _ s u O);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|refine(Ya5w _ _ u Cl(YakG[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yr1 _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+ apply(Yabz cell H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(Y6G se s _ key So);intros x N;rewrite YgK by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(YDD se _ key sh val So' Hs)end. }
3:{ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(Yabz cell H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YbTl ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(YbTG cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-;unfold Ykl in *;lia.
Qed.
Theorem sep_chkA_sound se env ix ie q(u:state 64 F):chkA isW wreq alts inS stat se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' & env' & ix' & ie' & A' & O' & Oi' & Ii' & S');exact(sep_chkA_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActA.
Lemma sep_storeA_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(panLang.Store de dv)=true ->Yi5 de=None ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ykl cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkA]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Yaik se s dv v n So V Vs);unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(YaRG cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Yc8W[]H env ie s de(8*n)dst Hd O Og Ii(Yr1 s)A D)].
Qed.
Lemma sep_byteA_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(StoreByte de dv)=true ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->Ykl cell H dst 1.
Proof.
intros Hd A O Oi Ii Og D;cbn[chkA]in A;unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(YaRG cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Yc8W[]H env ie s de 1 dst Hd O Og Ii(Yr1 s)A D)].
Qed.
Lemma sep_wcallA_site {F} H env ix ie f args(s:state 64 F):H<dimword 64 ->cokA isW wreq alts inS stat env ix ie f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->
exists rs,wreq f(map(csub ie)args)=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ykl cell H a n.
Proof.
intros Hd A Wf O Oi Ii Og;unfold cokA in A;rewrite Wf in A;destruct(wreq f(map(csub ie)args))as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A.
exact(YaRG cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s x n a Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og(A(x,n)I)E).
Qed.
Lemma sep_entry_okA {F} H(s:state 64 F)f args bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->
fcheckA isW wreq alts inS stat f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ykl cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
chkA isW wreq alts inS stat(params f)(env0(fun _=>fst al)f)[] (ie0A al f)bd=true /\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0A al f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C(vs & Av & L & _)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckA,ie0A,env0,pname,params in *;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
rewrite forallb_forall in Fc;specialize(Fc al Ial).
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YaIC _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Yby3 ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YaxX _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(YNu _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YNu _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YaIC _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalA.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkA isW wreq alts inS stat se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckA isW wreq alts inS stat f=true.
Theorem sep_actA_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkA isW wreq alts inS stat se env ix ie q=true /\sepH cell H env u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkA_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(Ybtf _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(YakS rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(YakS rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
pose proof(cokA_of isW wreq alts inS stat se env ix ie p f args Ap Here)as Cok;unfold cokA in Cok;rewrite Wf in Cok.
apply andb_true_iff in Cok as(Si & Ex);apply existsb_exists in Ex as(al & Ial & Alok);unfold altok in Alok;apply andb_true_iff in Alok as(Rooms & Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
pose proof(HGall p s(Yjv isW rb start _ _ _ _ A))as Og.
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ykl cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(YaRG cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s _ r a Hd Op Oix Og P(YbFa ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold Yco7 in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(Y7c ie[]s Iip(Yr1 s)x l h v Ae Ev)as(w & -> & Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs & Av & _);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
pose proof(YN _ _ C _ _(Yjv isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okA H s f args bd ls rt al Ial Hd Cs En(Fall f Si)Bds Iarg)as(Ab & Ob & Sb & Ib).
refine(sep_chkA_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yjv isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(Yjv isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actA_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yi5 de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ykl cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_storeA_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actA_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->Ykl cell H dst 1.
Proof.
intros A D;destruct(sep_actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_byteA_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))D).
Qed.
 
Theorem sep_actA_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YJ q f args ->isW f=true ->
exists ie rs,iok ie s /\wreq f(map(csub ie)args)=Some rs /\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ykl cell H a n) /\
forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros A Here Wf;destruct(sep_actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
destruct(sep_wcallA_site H env ix ie f args s Hd(cokA_of isW wreq alts inS stat se env ix ie q f args Ap Here)Wf Op Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A)))as(rs & Rq & Bd).
exists ie,rs;split;[exact Iip|split;[exact Rq|split;[exact Bd|]]].
intros e v E;exact(YbFa ie s e v Iip E).
Qed.
End GlobalA.
End SepA.
End Qcib.

Module Qcic.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Import Q7o QB1 Qa8n Qbh3 Qblx.
Open Scope N_scope.
 
Definition handled5(f:funname):bool:=YaCv f ||bool_decide(f=strlit "buffer_read") ||bool_decide(f=strlit "u256_to_be32").
Definition Ydyn(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isWB f && negb(handled5 f) |_=>false end.
Definition Yi1c:=filter(fun it=>negb(handled5(fst it)))YbHL.
Fixpoint hc_grow5(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow5 n(bad++map fst(filter(fun it=>negb(YacZ(fst it)bad) &&existsb(fun g=>YacZ g bad)(snd it))Yi1c))end.
Definition YiZ1:=Eval vm_compute in hc_grow5 40(filter(fun f=>isWB f && negb(handled5 f))(map fst(functions guestAst))).
Definition Yexj f:=negb(YacZ f YiZ1).
Definition closed5m:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Local Example b5m_ok:forallb(fun r=>chkA isWB wreqB nalts(fun g=>memb g nSB)statT[] [] [] [] (bodyof r))closed5m=true /\
forallb(fcheckA isWB wreqB nalts(fun g=>memb g nSB)statT)nSB=true /\
forallb(fun r=>root_keeps(bodyof r) && Yoh r && excludes_site Ydyn Yexj(bodyof r))closed5m=true /\
forallb(YaE Ydyn Yexj)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wreqB_handled f a:handled5 f=true ->YaGS f=false ->wreqB f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,YaCv in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Lemma YjIX {F}(s:state 64 F)g args vs:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->
extra.OPT_MMAP(eval s)args=Some vs ->extra.OPT_MMAP(eval s)(map g args)=Some vs.
Proof.
intros Same;revert vs;induction args as[|a r IH];intros vs E;[exact E|].
cbn[map extra.OPT_MMAP]in E|-*.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[vr|]eqn:Er;[|discriminate E].
rewrite(Same a va Ea),(IH vr eq_refl);exact E.
Qed.
Lemma entry_same {F}(s:state 64 F)g f args bd ls rt:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->
QJ.entry_call s f args bd ls rt ->QJ.entry_call s f(map g args)bd ls rt.
Proof. intros Same(vs & Av & L & Ck);exists vs;split;[exact(YjIX s g args vs Same Av)|split;[exact L|exact Ck]]. Qed.
Local Opaque Yi guestAst evaluate dispatcher.
End Qcic.

Module Qcid.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.
Import Qcr Qa8n.
Import asm.
Theorem YhP9 {F}(en:state 64 F)(o sz c:word 64):code en=Yi ->
FLOOKUP(locals en)(strlit "out")=Some(ValWord o) ->FLOOKUP(locals en)(strlit "size")=Some(ValWord sz) ->
w2n sz+32<dimword 64 ->Ykl c scratchStart o(w2n sz) ->YeI(Yh guestFn_buffer_read)en c.
Proof.
intros Ce Lo Ls Fit(Room & Gap);rewrite brB_eq.
pose proof ProofBatch0084.Qatk.scratch_room2 as Cl.
apply(Yaus brW brB en c).
- intros b0 e0 de dv s dst v A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;
cbv[brB brI1 brI2 brA1 brMc brMz Qcr.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 de dv s dst A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;
cbv[brB brI1 brI2 brA1 brMc brMz Qcr.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(br_act en _ _ _ _ A)as R.
pose proof(YN _ _ Ce _ _(Yjv _ _ _ _ _ _ _ A))as Cs.
pose proof(Yeer(strlit "out")en p s ltac:(vm_compute;reflexivity)R)as Los;rewrite Lo in Los.
pose proof(Yeer(strlit "size")en p s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I.
assert(Nd:Ydkz p=true)by(destruct p;cbn[YJ]in Here;try contradiction;reflexivity).
destruct(br_inv en sz p s Ls R Nd)as(av & La & Lav).
cbv[brB brI1 brI2 brA1 brMc brMz Qcr.subs app]in I.
repeat(destruct I as[<-|I];[cbn[YJ]in Here;try contradiction|]);[| |destruct I];destruct Here as[<- <-].
+ destruct(ProofBatch0084.Qatk.helper_decls)as(_ & _ & Dc).
destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "out"))Cs En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Los in Eb;injection Eb as <-.
destruct(Ydi s _ _ _ ls rt _ _ _ 2%nat(strlit "n")(Var Local(strlit "avail"))Cs En Dc eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;rewrite La in El;injection El as <-.
refine(Yb3B _ o(w2n av)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
+ destruct(ProofBatch0084.Qatk.helper_decls)as(_ & Dz & _).
assert(Ea:eval s(Op asm.Add[Var Local(strlit "out");Var Local(strlit "avail")])=Some(ValWord(o+av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Los,La;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
assert(Es:eval s(Op asm.Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Lss,La;cbn;reflexivity. }
destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
rewrite Ea in Eb;injection Eb as <-.
destruct(Ydi s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ Cs En Dz eq_refl eq_refl)as(len & _ & El & Hl).
rewrite Es in El;injection El as <-.
assert(Sub:w2n(sz-av)%w=w2n sz-w2n av)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Lav]).
assert(Add:w2n(o+av)%w=w2n o+w2n av)by(apply wadd;lia).
refine(Ya6l _(o+av)%w(w2n(sz-av)%w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|rewrite Sub;lia|rewrite Sub,Add;lia|rewrite Sub,Add;lia].
Qed.
 
Theorem YfxG {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args bd ls rt ->
forall n d o sz,nth_error args 3=Some n ->nth_error args 4=Some d ->eval s n=Some(ValWord sz) ->eval s d=Some(ValWord o) ->
Ykl c scratchStart o(w2n sz) ->YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En n d o sz Nn Nd En' Ed Room.
destruct(Ydi s _ args bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
destruct(Ydi s _ args _ ls rt _ _ _ 3%nat(strlit "size")n C En br_decl eq_refl Nn)as(q & _ & Eq & Hq).
rewrite En' in Eq;injection Eq as <-.
pose proof ProofBatch0084.Qatk.scratch_room2 as R2.
exact(YhP9(set_locals ls(dec_clock s))o sz c(C:code(set_locals ls(dec_clock s))=Yi)Hp Hq ltac:(destruct Room;lia)Room).
Qed.
Lemma YeeH {F}(s:state 64 F)args bd ls rt rs c:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args bd ls rt ->
wreq1(strlit "buffer_read")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ykl c scratchStart a n) ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YlSs args rs W)as(b & l & st & n & d & w & -> & Cv & ->).
destruct(Ydi s _ _ bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl eq_refl)as(o & _ & Eo & _).
exact(YfxG s _ bd ls rt c C En n d o w eq_refl eq_refl(YaAA s n w Cv)Eo(Rg d(w2n w)o(or_introl eq_refl)Eo)).
Qed.
End Qcid.

Module Qb9S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.
Import QB1 Qcib Qcic Qcid.
Definition serial_names:=List.map strlit["st_be64";"st_be32";"bswap64"].
Definition YaZ3 f:=memb f serial_names.
Definition YcA7 f:=[(sbspec f,[]:list(nat*(N*N)))].
Definition YbkS f x n:=chkA sbW sbreq YcA7 YaZ3[] [] [(strlit x,n)] [] [] (bodyof(strlit f)) &&
excludes_site sb_mark YaZ3(bodyof(strlit f)).
Example serial_ok:
forallb(fcheckA sbW sbreq YcA7 YaZ3[])serial_names=true /\
forallb(YaE sb_mark YaZ3)(functions guestAst)=true /\
YbkS "st_be64" "p" 8=true /\YbkS "st_be32" "p" 4=true /\
YbkS "u256_to_be32" "out" 32=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YcaG {F}(en:state 64 F) (rb:prog 64)x n p c:code en=Yi ->
chkA sbW sbreq YcA7 YaZ3[] [] [(strlit x,n)] [] []rb=true ->
excludes_site sb_mark YaZ3 rb=true ->Ya en(strlit x)p ->Ykl c scratchStart p n ->
YeI rb en c.
Proof.
intros Ce Root X Hp Room.
pose proof(proj1 serial_ok)as Fl;pose proof(proj1(proj2 serial_ok))as Cl.
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HA:forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart).
{ intros y sh args tl u R;exfalso;pose proof(YaT sb_mark YaZ3 Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached rb en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[(strlit x,n)]en).
{ intros y k v[Eq|[]]L;injection Eq as <- <-;unfold Ya in Hp;rewrite Hp in L;injection L as <-;exact Room. }
assert(Fall:forall g,YaZ3 g=true ->fcheckA sbW sbreq YcA7 YaZ3[]g=true).
{ intros g I;rewrite forallb_forall in Fl;exact(Fl g(YqT _ _ I)). }
apply(Yaus sbW rb en c).
- intros b e de dv s dst v A D V.
destruct(Yi5 de)as[k|]eqn:K.
+ exfalso;pose proof(YaT sb_mark YaZ3 Cl _ _ _ _ Ce X(Yjv _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+ destruct(sep_actA_store c sbW sbreq YcA7 YaZ3[]scratchStart _ en[] [(strlit x,n)]Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst v A K D V)as(Fit & [Under|Over]);[apply YWe;exact Under|apply YaaM;lia].
- intros b e de dv s dst A D E.
destruct(sep_actA_byte c sbW sbreq YcA7 YaZ3[]scratchStart _ en[] [(strlit x,n)]Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst A D)as(_ & [Under|Over]);[subst c;pose proof(YaMF dst);lia|exact(YbDn c dst Over E)].
- intros b e q s g args bd ls rt _ _ W;discriminate W.
Qed.
End Qb9S.

Module QbOg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.
Import QB1 Qcib Qcic Qcid Qb9S QbXF Q7o.
Lemma YhM5 f a:handled5 f=true ->YaGS f=false ->wreq3 f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,YaCv in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Theorem Yboc {F}(caller:state 64 F)r args ls rt ev c:
In r Ya2t ->code caller=Yi ->
QJ.entry_call caller r args(bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
YeI(bodyof r)en c.
Proof.
intros Ir C Entry Ev Fr Below en HAall.
destruct Qcic.b5m_ok as(_ & _ & Rk & Cl).
pose proof(proj1(forallb_forall _ _)(proj1 bn_check)r Ir)as Root;cbv beta in Root.
pose proof(proj1(forallb_forall _ _)Rk r Ir)as Kp;cbv beta in Kp.
apply andb_true_iff in Kp as(Kp & X);apply andb_true_iff in Kp as(Keep & Port).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof r)en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[]en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
destruct Qb9S.serial_ok as(_ & _ & S64 & S32 & U256).
apply(Yaus isW3(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Yi5 de)as[k|]eqn:K.
+ exact(YaQl caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev
(Yjv _ _ _ _ _ _ _ A)Fr Out K D V).
+ pose proof(sep_actA_store c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs Yed2 b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit & [Under|Over]);[apply YWe;exact Under|apply YaaM;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actA_byte c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs Yed2 b0 e0 de dv s dst A D)as Le.
destruct Le as(_ & [Under|Over]);[subst c;pose proof(YaMF dst);lia|exact(YbDn c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YN _ _ Ce _ _(Yjv _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs Yed2 b0 e0 p s f args' A Here Wf)as(ie & rs & Ii & Wq & Rg & Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(YaGS f)eqn:Ez.
+ apply orb_true_iff in Ez as[Cg|Hh].
* apply bool_decide_spec in Cg;subst f.
pose proof(YBm caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(Yjv _ _ _ _ _ _ _ A))as Evs.
exact(YbDV s args' bd ls' rt' ev c Cs Evs En Fr Out).
* exact(Ybss s f args' bd ls' rt' Cs Hh En c).
+ destruct(handled5 f)eqn:Hf.
2:{ exfalso;pose proof(YaT Ydyn Yexj Cl _ _ _ _ Ce X(Yjv _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Ydyn]in M;unfold isWB in M;rewrite Wf,Hf in M;discriminate M. }
rewrite(YhM5 f _ Hf Ez)in Wq.
set(a2:=map(csub ie)args')in *;clearbody a2.
pose proof Hf as Hf';unfold handled5,YaCv in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(YcGe s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(Ycjs s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YcF2 a2 rs Wq)as(d & v & -> & ->).
destruct(Ydi s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0084.Qatk.helper_decls)eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold YbkS in S64;apply andb_true_iff in S64 as(Rt & Xs).
exact(YcaG(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw(Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(Yd6e a2 rs Wq)as(d & v & -> & ->).
destruct(Ydi s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0084.Qatk.sb32_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold YbkS in S32;apply andb_true_iff in S32 as(Rt & Xs).
exact(YcaG(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw(Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(YeeH s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(Yd6f a2 rs Wq)as(a0 & d & -> & ->).
destruct(Ydi s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 Qblx.u256_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold YbkS in U256;apply andb_true_iff in U256 as(Rt & Xs).
exact(YcaG(set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Rg d 32 w(or_introl eq_refl)Ew)).
Qed.
End QbOg.

Module Qb26.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.
Import Qyq Qcr.
Definition YWh:=strlit "pre_p256verify".
Definition YbLy f:=isW1 f ||bool_decide(f=strlit "digits_divmod").
Definition Yb5x(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "digits_divmod") ||YaGS f then Some[]
else if bool_decide(f=strlit "memzero")then wreq1 f args else None.
Definition Yb5y:renv:=[(strlit "u256_ws",640)].
Definition Ygya:=Eval vm_compute in filter(fun f=>negb(YbLy f))(rootS YWh).
Definition Yj0r:=Eval vm_compute in iter 16(rootS YWh) [].
Definition Ycur:=tlook Yj0r.
Definition Yb5w f:=memb f Ygya.
Definition Yctc(_:funname):list(nat*(N*N)):=[].
Example p256_checks:
chkI YbLy Yb5x Ycur Yb5w Yb5y Yctc[] [] [] [] (Qhn.bodyof YWh)=true /\
forallb(fcheckI YbLy Yb5x Ycur Yb5w Yb5y Yctc)Ygya=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YeOz f:Yb5w f=true ->fcheckI YbLy Yb5x Ycur Yb5w Yb5y Yctc f=true.
Proof. intro M;pose proof(proj2 p256_checks)as A;rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
End Qb26.

Module QcYb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.
Import QbD Qyq QJj QtW QAq QJd Qij.
Local Opaque Yi guestAst evaluate.
Local Example digit_facts:
sget(Qh7.params(strlit "digits_divmod")) (strlit "u")=Some One /\
Yeu(strlit "digits_divmod")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yg68 {F} root(start s:state 64 F)args bd ls rt ws c:
In root closed2 ->mapped s ->
QJ.entry_call s(strlit "digits_divmod")args bd ls rt ->
reached(Qhn.bodyof root)start bd(set_locals ls(dec_clock s)) ->
code start=Yi ->
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->
YnE c s bd ls.
Proof.
intros Ir M En At C Ws Fit res last Run Kind.
pose proof(proj1 M)as Cs.
destruct res as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Kind;try contradiction.
2:{ subst tag;exfalso;exact(Yjh(bd,set_locals ls(dec_clock s))Cs
(Yrw _ _ _ _ _ _ Cs En(proj2 digit_facts))_ _ Run payload eq_refl). }
destruct QJd.YilT as(ps & Lk).
pose proof(Qij.lookup_body s _ _ _ _ _ _ _ _ Cs En Lk)as Body;rewrite Body in At,Run.
destruct(QtW.YfMd root start _ Ir C At)as(k & Ks & Hm & Nz).
assert(K16:w2n k<=16)by(destruct Ks as[->|[->|[->| ->]]];vm_compute;discriminate).
destruct(QtW.entry_sok _ _ _ _ _ _ Cs En _ _(proj1 digit_facts))as(vu & U & Sh);destruct(Ye4 vu Sh)as(up & ->).
exact(Yiue(set_locals ls(dec_clock s))last ws k up c ret M U Ws Hm K16 Nz
ltac:(pose proof(w2n_lt c);lia)ltac:(lia)Run).
Qed.
End QcYb.

Module QbOh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.
Import Qb26 QcYb Qyq.
Local Opaque Yi guestAst evaluate.
Local Lemma Ygx8:In YWh closed2.
Proof. right;left;reflexivity. Qed.

Theorem Ybvx {F}(caller:state 64 F)args ls rt ev c ws:
mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->
w2n ws+640<=w2n c ->w2n c<=scratchStart ->
QJ.entry_call caller YWh args(bodyof YWh)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof YWh)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
YnE c caller(bodyof YWh)ls.
Proof.
intros M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:Yoh YWh=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof YWh)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(YcKe YWh Ygx8)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(Yam _ _(YFC _ _ I)_ _ _ _ Ce(K _ I)R));exact Ws. }
assert(HG:forall p s,reached(bodyof YWh)en p s ->sepG c scratchStart Yb5y s).
{ intros p s R g k v[E|[]]V;injection E as <- <-;rewrite(Keep _ _ R)in V;injection V as <-;unfold Ykl;lia. }
assert(Ro:sepH c scratchStart[]en)by(intros g k p[]).
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YaFb YbLy(bodyof YWh)en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(YaC2 _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yi5 de)as[k|]eqn:K end.
* exact(YaQl caller s YWh args(bodyof YWh)ls rt _ _ k dst v ev c C Port Entry Ev
(Yjv _ _ _ _ _ _ _ A)Fr Out K D V).
* destruct(sep_actI_store c YbLy Yb5x Ycur Yb5w Yb5y Yctc scratchStart(bodyof YWh)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)YeOz b0 e0 _ _ s dst v A K D V)as(FitD & [Under|Over]);[apply YWe;exact Under|apply YaaM;lia].
+ intros dst D;destruct(sep_actI_byte c YbLy Yb5x Ycur Yb5w Yb5y Yctc scratchStart(bodyof YWh)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)YeOz b0 e0 _ _ s dst A D)as(_ & [Under|Over]);[intro E;subst c;pose proof(YaMF dst);lia|exact(YbDn c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(Yjv _ _ _ _ _ _ _ A)as R.
pose proof(YN _ _ Ce _ _ R)as Cs.
destruct(YaGS f)eqn:Ez.
{ assert(Writes:YeI bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YBm caller YWh args(bodyof YWh)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YbDV s actual bd als art ev c Cs Evs En Fr Out).
- exact(Ybss s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(YgH bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(Yg68 YWh en s actual bd als art ws c Ygx8
(path_mapped _ en _ _ M R)En _ Ce(Keep _ _ R)Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c YbLy Yb5x Ycur Yb5w Yb5y Yctc scratchStart(bodyof YWh)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)YeOz b0 e0 p s f actual A Here Wf)as(rs & Req & Range).
unfold Yb5x in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(bool_decide(f=strlit "memzero"))eqn:Zero;[|discriminate Req].
apply bool_decide_spec in Zero;subst f.
pose proof(YcGe s actual bd als art rs c Cs En Req Range)as Writes.
intros r t Eval _;exact(YgH bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbOh.

Module Qb27.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.
Import Qyq Qcr.
Definition YU3:=strlit "pre_ecrecover".
Definition YbND f:=isW1 f ||bool_decide(f=strlit "digits_divmod").
Definition Yb8q(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "digits_divmod") ||YaGS f then Some[]
else if bool_decide(f=strlit "memzero") || bool_decide(f=strlit "memcpy") ||
bool_decide(f=strlit "buffer_read") || bool_decide(f=strlit "u256_to_be32") ||
bool_decide(f=strlit "keccak256")then wreq1 f args else None.
Definition Yb8r:renv:=[(strlit "u256_ws",640)].
Definition YgPF:=Eval vm_compute in filter(fun f=>negb(YbND f))(rootS YU3).
Definition YkAI:=Eval vm_compute in iter 16(rootS YU3) [].
Definition Ycyl:=tlook YkAI.
Definition Yb8o f:=memb f YgPF.
Definition Ycyk(_:funname):list(nat*(N*N)):=[].
Example recovery_checks:
chkI YbND Yb8q Ycyl Yb8o Yb8r Ycyk[] [] [] [] (Qhn.bodyof YU3)=true /\
forallb(fcheckI YbND Yb8q Ycyl Yb8o Yb8r Ycyk)YgPF=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YeYa f:Yb8o f=true ->fcheckI YbND Yb8q Ycyl Yb8o Yb8r Ycyk f=true.
Proof. intro M;pose proof(proj2 recovery_checks)as A;rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
End Qb27.

Module QdqO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Import Qyq Qblx Qadn Qa8n Qcr QdP.
Open Scope N_scope.
 




Fixpoint hc_growE(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_growE n(bad++map fst(filter(fun it=>negb(YacZ(fst it)bad) &&existsb(fun g=>YacZ g bad)(snd it))YbHL))end.






Lemma YlSt args rs:wreq1(strlit "keccak256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq1;rewrite !(proj2(bool_decide_spec _)eq_refl).
assert(B:forall g,In g[strlit "memzero";strlit "memcpy";strlit "st_be64";strlit "st_be32";strlit "u256_to_be32";strlit "buffer_read"] ->
bool_decide(strlit "keccak256"=g)=false)by(intros g I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I).
rewrite !B by(cbn;tauto).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Local Opaque Yi guestAst evaluate dispatcher.
End QdqO.

Module QdqP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.
Import QbY QbJJ Qw3 Qrn Qff Qee Qa0 QdqO.
Local Opaque evaluate Yi guestAst.

Theorem YkAy {F}(s:state 64 F)args bd ls rt c rs:
code s=Yi ->
YbY s Yc3 Yc2 YF ->
w2n YF<=w2n c ->
QJ.entry_call s(strlit "keccak256")args bd ls rt ->
wreq1(strlit "keccak256")args=Some rs ->
(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ykl c scratchStart a n) ->
YnE c s bd ls.
Proof.
intros C(St & Pad & As & Ap & Rs & Rp)Front Enter Req Range r t Run Flow.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(Yjh(bd,set_locals ls(dec_clock s))C
(Yrw _ _ _ _ _ _ C Enter ltac:(vm_compute;reflexivity))_ _ Run payload eq_refl). }
destruct(YlSt args rs Req)as(src & len & dst & -> & ->).
destruct(Ydi s _[src;len;dst]bd ls rt _ _ _ 2%nat(strlit "out")dst C Enter
ProofBatch0082.QbJJ.observed_keccak_decl eq_refl eq_refl)as(out & -> & Eout & Out).
destruct(Ydi s _[src;len;dst]_ ls rt _ _ _ 1%nat(strlit "n")len C Enter
ProofBatch0082.QbJJ.observed_keccak_decl eq_refl eq_refl)as(n & _ & _ & Len).
destruct(Range dst 32 out(or_introl eq_refl)Eout)as(Fit & Gap).
pose proof(w2n_lt c)as Limit;pose proof ProofBatch0084.Qatk.scratch_room2 as Hd.
refine(Yazs(set_locals ls(dec_clock s))t Yc3 Yc2
out(w2n n)ret C St Pad Out _(w2n_lt n)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run
(Yij c(memory s c))_ _).
- rewrite n2w_w2n;exact Len.
- unfold YxZ,Yh8,YnM;cbn[Yij cells];destruct Gap;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QdqP.

Module QbOi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.
Import Qb27 QdqP QbY Qjr QbJJ Qb9S Qcid QcYb Qyq.
Local Opaque Yi guestAst evaluate.
Local Lemma recovery_member:In YU3 closed2.
Proof. left;reflexivity. Qed.

Theorem Ybxh {F}(caller:state 64 F)args ls rt ev c ws:
YbY caller Yc3 Yc2 YF ->
w2n YF<=w2n c ->
mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->
w2n ws+640<=w2n c ->w2n c<=scratchStart ->
QJ.entry_call caller YU3 args(bodyof YU3)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof YU3)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
YnE c caller(bodyof YU3)ls.
Proof.
intros Layout Front M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:Yoh YU3=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof YU3)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(YcKe YU3 recovery_member)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(Yam _ _(YFC _ _ I)_ _ _ _ Ce(K _ I)R));exact Ws. }
assert(HG:forall p s,reached(bodyof YU3)en p s ->sepG c scratchStart Yb8r s).
{ intros p s R g k v[E|[]]V;injection E as <- <-;rewrite(Keep _ _ R)in V;injection V as <-;unfold Ykl;lia. }
assert(Ro:sepH c scratchStart[]en)by(intros g k p[]).
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YaFb YbND(bodyof YU3)en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(YaC2 _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yi5 de)as[k|]eqn:K end.
* exact(YaQl caller s YU3 args(bodyof YU3)ls rt _ _ k dst v ev c C Port Entry Ev
(Yjv _ _ _ _ _ _ _ A)Fr Out K D V).
* destruct(sep_actI_store c YbND Yb8q Ycyl Yb8o Yb8r Ycyk scratchStart(bodyof YU3)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)YeYa b0 e0 _ _ s dst v A K D V)as(FitD & [Under|Over]);[apply YWe;exact Under|apply YaaM;lia].
+ intros dst D;destruct(sep_actI_byte c YbND Yb8q Ycyl Yb8o Yb8r Ycyk scratchStart(bodyof YU3)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)YeYa b0 e0 _ _ s dst A D)as(_ & [Under|Over]);[intro E;subst c;pose proof(YaMF dst);lia|exact(YbDn c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(Yjv _ _ _ _ _ _ _ A)as R.
pose proof(YN _ _ Ce _ _ R)as Cs.
destruct(YaGS f)eqn:Ez.
{ assert(Writes:YeI bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YBm caller YU3 args(bodyof YU3)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YbDV s actual bd als art ev c Cs Evs En Fr Out).
- exact(Ybss s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(YgH bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(Yg68 YU3 en s actual bd als art ws c recovery_member
(path_mapped _ en _ _ M R)En _ Ce(Keep _ _ R)Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c YbND Yb8q Ycyl Yb8o Yb8r Ycyk scratchStart(bodyof YU3)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)YeYa b0 e0 p s f actual A Here Wf)as(rs & Req & Range).
unfold Yb8q in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(_ || _)%bool eqn:Cases in Req;[|discriminate Req].
repeat rewrite orb_true_iff in Cases.
destruct Cases as[NonHash|Hash].
2:{ apply bool_decide_spec in Hash;subst f.
refine(YkAy s actual bd als art c rs Cs _ Front En Req Range).
pose proof(proj1(forallb_forall _ _)ProofBatch0082.QbJJ.signature_keccak_keys YU3 recovery_member)as Keeps.
apply andb_true_iff in Keeps as(Ks & Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Sc & Pc).
unfold YbY;rewrite(proj2(Yam _ _ Sc _ en _ _ Ce Ks R)),
(proj2(Yam _ _ Pc _ en _ _ Ce Kp R));exact Layout. }
assert(Writes:YeI bd(set_locals als(dec_clock s))c).
{ destruct NonHash as[[[Zero|Copy]|Read]|Serial].
- apply bool_decide_spec in Zero;subst f;exact(YcGe s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Copy;subst f;exact(Ycjs s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Read;subst f;exact(YeeH s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Serial;subst f.
destruct(Yd6f actual rs Req)as(a0 & d & -> & ->).
destruct(Ydi s _[a0;d]bd als art _ _ _ 1%nat(strlit "out")d Cs En Qblx.u256_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
destruct Qb9S.serial_ok as(_ & _ & _ & _ & U256).
unfold YbkS in U256;apply andb_true_iff in U256 as(Rt & Xs).
exact(YcaG(set_locals als(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Range d 32 w(or_introl eq_refl)Ew)). }
intros r t Eval _;exact(YgH bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbOi.

Module QdqQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import QB1 Q7o.
Definition YgBi:=List.map strlit["pre_alt_bn128_pairing_check"].
Definition YePL:=Eval vm_compute in flat_map rootSB YgBi.
Definition Yj5r:=Eval vm_compute in iter3 16 YePL[].
Definition Yj5m(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else
if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook Yj5r f.
Definition pair_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(Yj5m f,[])].

Definition pair_in f:=memb f YePL.
Example pair_check:forallb(fun r=>chkA isWB wreqB pair_contract pair_in[] [] [] [] [] (bodyof r))YgBi=true /\
forallb(fcheckA isWB wreqB pair_contract pair_in[])YePL=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YePK f:pair_in f=true ->fcheckA isWB wreqB pair_contract pair_in[]f=true.
Proof. intro M;pose proof(proj2 pair_check)as A;rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
End QdqQ.

Module QcsB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Import Q7o Qzo QB1 QCj LinRel Qcr QdP QgM Qa3 QnU Qa2 QDn Qadn Qblw Qpj Qa8n QaX Qcw Qfk Qln.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma YemA {F} k sh f args q(s t:state 64 F)r:evaluate(DecCall k sh f args q,s)=(r,t) ->
(r=None \/r=Some Continue \/exists v,r=Some(Return v)) ->
exists val u last,evaluate(q,set_var k val(set_locals(locals s)u))=(r,last) /\t=set_locals(res_var(locals last)(k,FLOOKUP(locals s)k))last.
Proof.
intros E Nr;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D].
destruct(clock s=?0)eqn:C;[injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r0|]z]eqn:Run;[destruct r0|];
try solve[injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- _;destruct Nr as[D|[D|(v' & D)]];discriminate D].
destruct(evaluate(q,_))as[r' last]eqn:Body;injection E as <- <-.
exists v,z,last;split;[exact Body|reflexivity].
Qed.
Definition pdB:prog 64:=Seq(Assign Local(strlit "i")(Op asm.Sub[kv "i";panLang.Const(n2w 1)]))
(DecCall(strlit "z")One(strlit "is_zero_bytes")[Op asm.Add[kv "a";Panop Mul[kv "i";panLang.Const(n2w 32)]];panLang.Const(n2w 32)]
(If(Cmp asm.Equal(kv "z")(panLang.Const(n2w 0)))(panLang.Return(kv "i"))panLang.Skip)).
Definition pdW:prog 64:=While(Cmp asm.Lower(panLang.Const(n2w 0))(kv "i"))pdB.
Definition pdBody:prog 64:=Dec(strlit "i")One(kv "n")(Seq pdW(panLang.Return(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)]))).
Lemma pd_eq:Yh guestFn_fq_poly_deg=pdBody.
Proof. reflexivity. Qed.
Lemma pdB_run {F}(s u:state 64 F)r iw:evaluate(pdB,s)=(r,u) ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->
(r=None /\FLOOKUP(locals u)(strlit "i")=Some(ValWord(iw-n2w 1)%w)) \/r=Some(Return(ValWord(iw-n2w 1)%w)) \/
(r<>None /\r<>Some Continue /\forall v,r<>Some(Return v)).
Proof.
intros E Li;unfold pdB in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(Assign _ _ _,s))as[[r1|]m]eqn:Ea.
- injection E as <- <-;right;right.
rewrite evaluate_eqn in Ea;cbn[evaluate_body]in Ea.
destruct(eval s _);[destruct(is_valid_value _ _ _ _);[discriminate Ea|]|];injection Ea as <- _;
(split;[discriminate|split;[discriminate|intros v9 D;discriminate D]]).
- destruct(YIl _ _ _ _ Ea)as(v1 & Ev1 & ->).
unfold kv in Ev1;cbn[eval extra.OPT_MMAP]in Ev1;rewrite Li in Ev1;cbn in Ev1;injection Ev1 as <-.
set(m:=set_var(strlit "i")(ValWord(iw-n2w 1)%w)s)in E.
assert(Lm:FLOOKUP(locals m)(strlit "i")=Some(ValWord(iw-n2w 1)%w))by exact(Yni _ _ _).
destruct r as[[| | | |v|tag exn|ev']|];
try(right;right;split;[discriminate|split;[discriminate|intros v' D;discriminate D]];fail).
+ exfalso;destruct(YemA _ _ _ _ _ _ _ _ E(or_intror(or_introl eq_refl)))as(val & u0 & last & Eq & _).
destruct(YbfV _ _ _ _ _ _ Eq)as[(w & _ & Eb)|(Q & _)];[|discriminate Q].
destruct(negb _);rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;[destruct(eval _ _);[destruct(_<=?_)|]|];discriminate Eb.
+ right;left;destruct(YemA _ _ _ _ _ _ _ _ E(or_intror(or_intror(ex_intro _ v eq_refl))))as(val & u0 & last & Eq & _).
destruct(YbfV _ _ _ _ _ _ Eq)as[(w & _ & Eb)|(Q & _)];[|discriminate Q].
destruct(negb _).
* assert(Ei:eval(set_var(strlit "z")val(set_locals(locals m)u0))(kv "i")=Some(ValWord(iw-n2w 1)%w)).
{ unfold kv;cbn[eval];rewrite Ysw by discriminate;exact Lm. }
destruct(Yly _ _ _ _ _ Ei Eb)as(-> & _);reflexivity.
* rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;discriminate Eb.
+ left;destruct(YemA _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val & u0 & last & Eq & ->).
destruct(YbfV _ _ _ _ _ _ Eq)as[(w & _ & Eb)|(Q & _)];[|discriminate Q].
destruct(negb _).
* exfalso;rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;destruct(eval _ _);[destruct(_<=?_)|];discriminate Eb.
* rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;injection Eb as <-.
split;[reflexivity|cbn[set_locals locals];rewrite Ya8p;destruct(decide _)as[Q|_];[discriminate Q|]].
rewrite Ysw by discriminate;exact Lm.
Qed.
Lemma pdW_ret {F}(nw:word 64):forall(s t:state 64 F)iw r,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->
r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None /\forall v,r<>Some(Return v)).
Proof.
assert(G:forall k(s t:state 64 F)iw r,clock s=k ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->
r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None /\forall v,r<>Some(Return v))).
{ intro k;induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s t iw r Ck Li Bi E.
destruct(while_step _ _ _ _ _ E)as[(w & Gv & W0 & -> & _)|[(w & Gv & Nz & Cl & r1 & u1 & B & Rest)|(Nn & Nr)]];[left;reflexivity| |right;right;exact(conj Nn Nr)].
unfold kv in Gv;cbn[eval]in Gv;rewrite Li in Gv;cbn in Gv;injection Gv as Gv.
pose proof(YbEi asm.Lower(n2w 0)iw w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;change(w2n(n2w 0:word 64))with 0 in Tr.
assert(Sub:w2n(iw-n2w 1)%w=w2n iw-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia]).
destruct(pdB_run(dec_clock s)u1 r1 iw B Li)as[(-> & Lu)|[->|(N1 & N2 & N3)]].
- destruct Rest as[(_ & E1)|[(Rb & _)|(N1 & _)]];[|discriminate Rb|exfalso;exact(N1 eq_refl)].
assert(Lt:clock u1<k).
{ pose proof(panSem.evaluate_clock _ _ _ _ B)as Cb;change(clock(dec_clock s))with(clock s-1)in Cb;lia. }
exact(IH(clock u1)Lt u1 t _ r eq_refl Lu ltac:(lia)E1).
- destruct Rest as[([Q|Q] & _)|[(Rb & _)|(_ & _ & _ & Rr & _)]];try discriminate Q;[discriminate Rb|].
right;left;exists(iw-n2w 1)%w;split;[exact Rr|lia].
- destruct Rest as[([Q|Q] & _)|[(_ & -> & _)|(_ & _ & _ & Rr & _)]].
+ exfalso;exact(N1 Q).
+ exfalso;exact(N2 Q).
+ left;reflexivity.
+ right;right;subst r;split;[exact N1|exact N3]. }
intros s t iw r;exact(G(clock s)s t iw r eq_refl).
Qed.
 
Theorem YfZ7 {F}(en t:state 64 F)nw v:FLOOKUP(locals en)(strlit "n")=Some(ValWord nw) ->
evaluate(Yh guestFn_fq_poly_deg,en)=(Some(Return v),t) ->exists w,v=ValWord w /\(w2n w<w2n nw \/w=(n2w 0-n2w 1)%w).
Proof.
intros Ln E;rewrite pd_eq in E;unfold pdBody in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0 & u1 & V0 & E1 & _);unfold kv in V0;cbn[eval]in V0;rewrite Ln in V0;injection V0 as <-.
destruct(YKd _ _ _ _ _ E1)as[El|(m & El & Er)].
- destruct(pdW_ret nw _ _ nw _(Yni _ _ _)(N.le_refl _)El)as[Q|[(w & Q & Bw)|(_ & N)]];[discriminate Q| |exfalso;exact(N v eq_refl)].
injection Q as ->;exists w;split;[reflexivity|left;exact Bw].
- assert(Ev:eval m(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)])=Some(ValWord(n2w 0-n2w 1)%w))by reflexivity.
destruct(Yly _ _ _ _ _ Ev Er)as(-> & _);exists(n2w 0-n2w 1)%w;split;[reflexivity|right;reflexivity].
Qed.
 
Definition nost(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>false |_=>true end.
Definition SF:=map strlit["fq_sub";"fq_mul";"u256_add";"mod_sub";"u256_sub";"u256_lt";"u256_add_carry";"mod_half";"u256_is_zero";"modinv_bin";
"fq_inv";"is_zero_bytes";"fq_poly_deg"].
Local Example SF_ok:forallb(fun h=>forallb(fun f=>memb f SF)(callees(bodyof h)))SF=true /\forallb(fun h=>forallb nost(subs(bodyof h)))SF=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ylpi {F} g(en:state 64 F)c:code en=Yi ->memb g SF=true ->YeI(bodyof g)en c.
Proof.
intros Code Ig;destruct SF_ok as(Cl & Ns).
assert(Ns':forall h p,In h SF ->In p(subs(bodyof h)) ->nost p=true)
by(intros h p Ih Ip;exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Ns h Ih)p Ip)).
assert(Cl':forall h f,In h SF ->In f(callees(bodyof h)) ->In f SF)
by(intros h f Ih If;exact(YqT f SF(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Cl h Ih)f If))).
pose proof(YqT g SF Ig)as Ig'.
assert(Scope:forall p(s:state 64 F),reached(bodyof g)en p s ->exists h,In h SF /\In p(subs(bodyof h))).
{ intros p s R;destruct(YaDn(bodyof g)en SF Code(fun f I=>Cl' g f Ig' I)Cl' p s R)as[L|X];[exists g;split;[exact Ig'|exact(lreach_sub _ _ _ _ L)]|exact X]. }
split.
- intros de dv s dst v R;destruct(Scope _ _ R)as(h & Ih & Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
- intros de dv s dst R;destruct(Scope _ _ R)as(h & Ih & Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
Qed.
Lemma YfbJ {F}(s:state 64 F)f args bd ls rt c:code s=Yi ->QJ.entry_call s f args bd ls rt ->memb f SF=true ->
YeI bd(set_locals ls(dec_clock s))c.
Proof. intros C En M;rewrite(entry_body s f args bd ls rt C En);exact(Ylpi f(set_locals ls(dec_clock s))c C M). Qed.
Lemma YhTz {F} k f args(s u:state 64 F):evaluate(panLang.Call(Some(Some(Local,k),None))f args,s)=(None,u) ->
exists v z,is_valid_value s Local k v=true /\u=set_var k v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z].
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _)eqn:Vv;[injection E as <-;exists v,z;split;[exact Vv|reflexivity]|discriminate E].
Qed.
Lemma YcLM(v:panSem.v 64):shape_of v=Comb[One;One;One;One] ->length(flatten v)=4%nat.
Proof.
destruct v as[wl|vs|nm vs];cbn;try discriminate;intro Q;injection Q as Q.
destruct vs as[|a[|b[|c[|d[|e r]]]]];cbn in Q;try discriminate Q;injection Q as Qa Qb Qc Qd.
cbn;rewrite !length_app,(YdIu a Qa),(YdIu b Qb),(YdIu c Qc),(YdIu d Qd);reflexivity.
Qed.
Lemma w2n_mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
 
Definition c4:shape:=Comb[One;One;One;One].
Definition smAddr:exp 64:=Op asm.Add[kv "a";Panop Mul[Op asm.Add[kv "s";kv "i"];panLang.Const(n2w 32)]].
Definition smWB:prog 64:=Dec(strlit "bi")c4(panLang.Load c4(Op asm.Add[kv "b";Panop Mul[kv "i";panLang.Const(n2w 32)]]))
(DecCall(strlit "p")c4(strlit "fq_mul")[kv "q";kv "bi"]
(Dec(strlit "ai")c4(panLang.Load c4 smAddr)
(Seq(panLang.Call(Some(Some(Local,strlit "ai"),None))(strlit "fq_sub")[kv "ai";kv "p"])
(Seq(panLang.Store smAddr(kv "ai"))(Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 1)])))))).
Definition smW:prog 64:=While(Cmp asm.NotLower(kv "db")(kv "i"))smWB.
Definition smB:prog 64:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq smW(panLang.Return(panLang.Const(n2w 0)))).
Lemma sm_eq:Yh guestFn_fq_poly_submul=smB.
Proof. reflexivity. Qed.
Definition inbody(q:prog 64):bool:=match q with While _ _|panLang.Return _=>false |Dec x _ _ _=>negb(bool_decide(x=strlit "i")) |Seq(While _ _)_=>false |_=>true end.
Definition inai(q:prog 64):bool:=match q with Seq(panLang.Call _ _ _)_|panLang.Call _ _ _|Seq(panLang.Store _ _)_|panLang.Store _ _|Assign _ _ _=>true |_=>false end.
Definition SMI {F}(dbw:word 64)(q:prog 64)(u:state 64 F):=
(inbody q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n iw<=w2n dbw) /\
(inai q=true ->forall v,FLOOKUP(locals u)(strlit "ai")=Some v ->shape_of v=c4).
Lemma SMI_tr {F} dbw p q(s u:state 64 F):implb(inbody q)(inbody p)=true ->implb(inai q)(inai p)=true ->
FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals s)(strlit "i") ->FLOOKUP(locals u)(strlit "ai")=FLOOKUP(locals s)(strlit "ai") ->SMI dbw p s ->SMI dbw q u.
Proof.
intros B1 B2 Ei Ea(H1 & H2);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite Ei;exact(H1 B1).
- intro Q;rewrite Q in B2;cbn in B2;rewrite Ea;exact(H2 B2).
Qed.
Lemma SMI_vac {F} dbw q(u:state 64 F):inbody q=false ->inai q=false ->SMI dbw q u.
Proof. intros B1 B2;split;intro Q;congruence. Qed.
Lemma SMI_wbody {F} dbw q(s:state 64 F)w:eval s(Cmp asm.NotLower(kv "db")(kv "i"))=Some(ValWord w) ->w<>n2w 0 ->
FLOOKUP(locals s)(strlit "db")=Some(ValWord dbw) ->inai q=false ->SMI dbw q(dec_clock s).
Proof.
intros Gv Nz Ld Ai;split;[|intro Q;congruence];intros _.
destruct(cmp_words _ _ _ _ _ Gv)as(a & b & La & Lb);rewrite Ld in La;injection La as <-.
rewrite(cmp_eval _ _ _ _ dbw b Ld Lb)in Gv;injection Gv as Gv.
pose proof(YbEi asm.NotLower dbw b w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
exists b;split;[exact Lb|].
destruct(N.le_gt_cases(w2n b)(w2n dbw))as[L|L];[exact L|apply(proj2(WORD_LO dbw b))in L;rewrite L in Tr;discriminate Tr].
Qed.
Lemma SMI_decai {F} dbw p q(s:state 64 F)val:c4=shape_of val ->implb(inbody q)(inbody p)=true ->SMI dbw p s ->SMI dbw q(set_var(strlit "ai")val s).
Proof.
intros Sh B1(H1 & _);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite Ysw by discriminate;exact(H1 B1).
- intros _;rewrite Yni;intros v E;injection E as <-;symmetry;exact Sh.
Qed.
Lemma SMI_subret {F} dbw p q(s u:state 64 F)f args:evaluate(panLang.Call(Some(Some(Local,strlit "ai"),None))f args,s)=(None,u) ->
implb(inbody q)(inbody p)=true ->implb(inai q)(inai p)=true ->SMI dbw p s ->SMI dbw q u.
Proof.
intros E B1 B2(H1 & H2);destruct(YhTz _ _ _ _ _ E)as(v & z & Vv & ->);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite Ysw by discriminate;exact(H1 B1).
- intro Q;rewrite Q in B2;cbn in B2;rewrite Yni;intros v' E';injection E' as <-.
unfold is_valid_value,lookup_kvar in Vv;destruct(FLOOKUP(locals s)(strlit "ai"))as[w|]eqn:La;[|discriminate Vv].
apply bool_decide_spec in Vv;rewrite Vv;exact(H2 B2 w eq_refl).
Qed.
Lemma sm_inv {F}(en:state 64 F)dbw q u:FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->lreach smB en q u ->SMI dbw q u.
Proof.
intros Ld R;induction R as[|p s q u R IH L];[exact(SMI_vac dbw smB en ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))|].
pose proof(YiQ(strlit "db")smB en p s ltac:(vm_compute;reflexivity)R)as Lds;rewrite Ld in Lds.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qcr.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[
refine(SMI_vac dbw _ _ _ _);vm_compute;reflexivity
|match goal with Hx:evaluate(panLang.Call(Some(Some _,None))_ _,_)=(None,_) |- _=>refine(SMI_subret dbw _ _ _ _ _ _ Hx _ _ IH);vm_compute;reflexivity end
|match goal with Gx:eval _(Cmp asm.NotLower _ _)=Some(ValWord _),Nx:_<>n2w 0 |- _=>refine(SMI_wbody dbw _ _ _ Gx Nx Lds _);vm_compute;reflexivity end
|match goal with Sx:Comb _=shape_of _ |- SMI _ _(set_var(strlit "ai")_ _)=>refine(SMI_decai dbw _ _ _ _ Sx _ IH);vm_compute;reflexivity end
|match goal with Hx:evaluate(?pp,_)=(None,_) |- _=>
pose proof(YeV(strlit "i")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K1;
pose proof(YeV(strlit "ai")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K2;
refine(SMI_tr dbw _ _ _ _ _ _ K1 K2 IH);vm_compute;reflexivity end
|refine(SMI_tr dbw _ _ _ _ _ _ _ _ IH);[vm_compute;reflexivity|vm_compute;reflexivity|
first[reflexivity|rewrite Ysw by discriminate;reflexivity]|first[reflexivity|rewrite Ysw by discriminate;reflexivity]]].
Qed.
Definition isWsm(f:funname):bool:=bool_decide(f=strlit "fq_mul") ||bool_decide(f=strlit "fq_sub").
Lemma sm_act {F}(en:state 64 F)b0 e0 q u:act isWsm smB en b0 e0 q u ->lreach smB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YI6 _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWsm(Qcr.callees smB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Theorem Ylqd {F}(en:state 64 F)(aw sw dbw c:word 64):code en=Yi ->
FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->YeI(Yh guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12 Ra Hc;rewrite sm_eq.
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0.
apply(Yaus isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1 & H2).
pose proof(YiQ(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(YiQ(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qcr.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as <- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw & Li & Bi).
cbn[eval]in V;pose proof(YcLM v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32;
[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply YaCJ;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]);
[unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia|right;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;
cbv[smB smW smWB smAddr c4 kv Qcr.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(YN _ _ Ce _ _(Yjv _ _ _ _ _ _ _ A))as Cs.
refine(YfbJ s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)],
(Yh guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem Yhd7 {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "fq_poly_submul")args bd ls rt ->
forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->
eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra Hc.
destruct(Ydi s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p & -> & Ep & Hp).
rewrite Ea in Ep;injection Ep as <-.
destruct(Ydi s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3 & _ & Ep3 & Hp3).
rewrite Es in Ep3;injection Ep3 as <-.
destruct(Ydi s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4 & _ & Ep4 & Hp4).
rewrite Ed in Ep4;injection Ep4 as <-.
exact(Ylqd(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=Yi)Hp Hp3 Hp4 B12 Ra Hc).
Qed.
End QcsB.

Module QdqR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Import Q7o Qzo QB1 Qcr QdP QgM Qa3 QnU Qa2 QDn Qadn Qpj QaX Qcw Qfk Qln QaP QcsB Qa8n Qrr.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaJO.
Theorem Ylqc {F}(en:state 64 F)(aw sw dbw c:word 64):code en=Yi ->
FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->Ykl c scratchStart aw 416 ->YeI(Yh guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12(Ra & Gap);rewrite sm_eq.
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0.
apply(Yaus isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1 & H2).
pose proof(YiQ(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(YiQ(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qcr.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as <- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw & Li & Bi).
cbn[eval]in V;pose proof(YcLM v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32;
[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply YaCJ;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]);
[unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;
cbv[smB smW smWB smAddr c4 kv Qcr.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(YN _ _ Ce _ _(Yjv _ _ _ _ _ _ _ A))as Cs.
refine(YfbJ s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)],
(Yh guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem Yhd3 {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "fq_poly_submul")args bd ls rt ->
forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->
eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->Ykl c scratchStart aw 416 ->YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra.
destruct(Ydi s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p & -> & Ep & Hp).
rewrite Ea in Ep;injection Ep as <-.
destruct(Ydi s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3 & _ & Ep3 & Hp3).
rewrite Es in Ep3;injection Ep3 as <-.
destruct(Ydi s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4 & _ & Ep4 & Hp4).
rewrite Ed in Ep4;injection Ep4 as <-.
exact(Ylqc(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=Yi)Hp Hp3 Hp4 B12 Ra).
Qed.
End QdqR.

Module QdqS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Import Q7o Qzo QB1 Qcr QdP QgM Qa3 QnU Qa2 QDn Qadn Qpj QaX Qcw Qfk Qln QaP QcsB Qa8n Qrr.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaJO QdqR Q4s QapV.
Section Protected.
Variable c:word 64.
 
 
Definition Gv:=map strlit["r0";"r1";"s0";"s1";"q";"tmp";"t"].
Definition Dv:=map strlit["d0";"d1"].
Definition inG(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Gv.
Definition inD(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Dv.
Definition Cv:=map strlit["cf";"ri"].
Definition inC(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Cv.
Definition is_c4(sh:shape):bool:=match sh with Comb[One;One;One;One]=>true |_=>false end.
Definition degv(v:panSem.v 64):=exists w,v=ValWord w /\(w2n w<=12 \/w=(n2w 0-n2w 1)%w).
Definition roomv(v:panSem.v 64):=exists p,v=ValWord p /\Ykl c scratchStart p 416.
Definition good(x:varname)(v:panSem.v 64):=(inG x=true ->roomv v) /\(inD x=true ->degv v) /\(inC x=true ->shape_of v=Comb[One;One;One;One]).
Definition VInv {F}(s:state 64 F):=forall x v,FLOOKUP(locals s)x=Some v ->good x v.
Definition vcons(x:varname):bool:=inG x||inD x||inC x.
Definition degcall(f:funname)(args:list(exp 64)):bool:=bool_decide(f=strlit "fq_poly_deg") &&
match args with[_;panLang.Const k]=>w2n k=?13 |_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x && inG y |_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with
| Assign Local x e=>if vcons x then copyok x e else true
| Dec x _ e b=>(if vcons x then copyok x e else true) && vframed b
| DecCall x sh f args b=>(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 sh)else true) && vframed b
| While _ b=>vframed b
| Seq a b|If _ a b=>vframed a && vframed b
| panLang.Call(Some(None,None))_ _=>true
| panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x && degcall f args else true
| panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true
| _=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N & N3);apply orb_false_iff in N as(N1 & N2);split;[|split];intro Q;congruence. Qed.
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
Lemma degcall_ret {F}(s:state 64 F)f args vs b ls sh v z:code s=Yi ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df & Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:QJ.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa & wb & -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _ <-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY |++ list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))
by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YfZ7 _ _ w v Ln E)as(w' & -> & B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F)r,code s=Yi ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;exact I0].
destruct(negb _);[|injection E as <- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;contradiction].
all:first[injection E as <- <-;exact(body(dec_clock s)_ _ Cs B Logic.I I0)|
exact(IH(clock u)ltac:(lia)u eq_refl t r Cu E ok(body(dec_clock s)_ _ Cs B Logic.I I0))].
Qed.
Lemma GD_disj x:inG x=true ->inD x=false /\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma D_disj x:inD x=true ->inG x=false /\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma C_disj x:inC x=true ->inG x=false /\inD x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma copy_good {F}(st:state 64 F)x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx & Gy).
cbn[eval]in E;destruct(I _ _ E)as(R & _);destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F)x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F)x f args vs b ls sh v z:code st=Yi ->(if vcons x then inD x && degcall f args else true)=true ->
extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->
evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx & Dc);destruct(D_disj _ Dx)as(Gx & Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F)x shd f args vs b ls sh v z:code st=Yi ->
(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 shd)else true)=true ->shape_of v=shd ->
extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->
evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Sh Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply orb_true_iff in C as[C|C].
- apply(ret_good st x f args vs b ls sh v z Cs);[rewrite V;exact C|exact Av|exact L|exact Ck|exact E].
- apply andb_true_iff in C as(Cx & S4);destruct(C_disj _ Cx)as(Gx & Dx).
split;[intro G;congruence|split;[intro D;congruence|intros _;rewrite Sh;exact(c4_eq shd S4)]].
Qed.
Lemma vframed_sound {F} p:vframed p=true ->@vkeeps F p.
Proof.
induction p;intro Cv;try discriminate Cv;try solve[apply while_vkeeps,IHp,Cv].
all:intros st t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;first[exact I0|contradiction]].
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Ce & Cb).
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
apply(VInv_restore st u m I0).
exact(IHp Cb(set_var m val st)u res Cs B ok(VInv_set st m val I0(assign_good st m e val I0 Ce V))).
-   destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[|discriminate Cv];cbn[set_kvar].
exact(VInv_set st m val I0(assign_good st m e val I0 Cv V)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A & B);destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+ injection E as <- <-;exact(IHp1 A _ _ _ Cs U ok I0).
+ assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
exact(IHp2 B _ _ _ Cu E ok(IHp1 A _ _ _ Cs U Logic.I I0)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A & B);destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ Cs E ok I0)|exact(IHp2 B _ _ _ Cs E ok I0)].
-   destruct o as[[[[kind x]|][handler|]]|];try destruct kind;try discriminate Cv.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction];
destruct(clock st=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as <- <-;contradiction];
destruct(negb _);[injection E as <- <-;contradiction|].
+ destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-;cbn[set_kvar].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(ret_good st _ _ _ vs b ls sh _ z Cs Cv Av L Ck Rb)).
+ injection E as <- <-;exact I0.
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Cx & Cb).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as <- <-;contradiction].
match type of E with context[if ?cc then _ else _]=>destruct cc eqn:Shc end;[|injection E as <- <-;contradiction];
assert(ShE:shape_of v=s)by(apply andb_true_iff in Shc as(S1 & _);apply bool_decide_spec in S1;exact S1);destruct(evaluate(p,_))as[o u]eqn:U;cbv beta iota zeta in E;injection E as <- <-.
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
apply(VInv_restore st u _ I0).
refine(IHp Cb _ u o _ U ok _);[exact Cz|].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(dret_good st _ _ _ _ vs b ls sh _ z Cs Cx ShE Av L Ck Rb)).
Qed.
 
Lemma msb_small(w:word 64):w2n w<=12 ->word_msb w=false.
Proof. intro B;rewrite word_msb_w2n;apply N.leb_gt;change(INT_MIN 64)with 9223372036854775808;lia. Qed.
Lemma lt_small(a b:word 64):w2n a<=12 ->w2n b<=12 ->(word_lt a b=true <->w2n a<w2n b).
Proof.
intros Ba Bb;rewrite(WORD_LT a b),(msb_small a Ba),(msb_small b Bb);split;[intros[(_ & L)|(Q & _)];[exact L|discriminate Q]|intro L;left;split;[reflexivity|exact L]].
Qed.
Lemma lt_m1_small(b:word 64):w2n b<=12 ->word_lt(n2w 0-n2w 1)b=true.
Proof. intro Bb;apply WORD_LT;right;rewrite(msb_small b Bb);split;[vm_compute;reflexivity|discriminate]. Qed.
Lemma nlt_small_m1(a:word 64):w2n a<=12 ->word_lt a(n2w 0-n2w 1)=false.
Proof.
intro Ba;destruct(word_lt a(n2w 0-n2w 1))eqn:L;[|reflexivity];exfalso.
apply WORD_LT in L;rewrite(msb_small a Ba)in L;destruct L as[(Q & _)|(Q & _)];[vm_compute in Q;discriminate Q|discriminate Q].
Qed.
 
Lemma deg_pos(w:word 64):degv(ValWord w) ->word_lt(n2w 0)w=true ->1<=w2n w<=12.
Proof.
intros(w' & Q & [B|M])L;injection Q as <-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia)B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
 
Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' & Q & [B|M])B1 L;injection Q as <-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
 
Definition fqB:prog 64:=Eval cbv[Yh guestFn_fq12_inv]in Yh guestFn_fq12_inv.
Lemma fqB_eq:Yh guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x |_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x |[]=>false end.
Definition fcls(q:prog 64):nat:=match q with
| DecCall x _ _ _ _=>if bool_decide(x=strlit "d0")then 1 else if bool_decide(x=strlit "linv")then 1 else
if bool_decide(x=strlit "cf")then 2 else if bool_decide(x=strlit "qz")then 3 else if bool_decide(x=strlit "ri")then 4 else 0
| Dec x _ _ _=>if bool_decide(x=strlit "lead")then 1 else if bool_decide(x=strlit "top")then 2 else
if bool_decide(x=strlit "qj")then 3 else if bool_decide(x=strlit "si")then 4 else 0
| Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0
| panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else
if callhead f args "fq_poly_submul" "tmp" then 3 else 0
| Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1
| Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0
| Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz")then 3 else 0
| _=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\
1<=w2n w1 /\w2n w1<=w2n w0 /\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u /\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[]end.
Lemma NI_zero {F} q(u:state 64 F):fcls q=0%nat ->VInv u ->NI q u.
Proof. intros Z Iu;split;[exact Iu|rewrite Z;split;[intro N;discriminate N|split;[intro N;discriminate N|split;intro N;discriminate N]]]. Qed.
Lemma NI_same {F} p q(s u:state 64 F):fcls q=fcls p ->
(forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros Eq K Iu(_ & HA & HB & HC & HD);unfold NI;rewrite Eq in K|-*.
split;[exact Iu|split;[|split;[|split]]];intro N;rewrite N in K;cbn[ckeys]in K.
- destruct(HA N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HB N)as(w0 & w1 & L0 & L1 & B);exists w0,w1;rewrite(K(strlit "d0")ltac:(cbn;tauto)),(K(strlit "d1")ltac:(cbn;tauto));auto.
- destruct(HC N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HD N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
Qed.
Lemma NI_tr {F} p q(s u:state 64 F)(kk:bool):((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && kk))=true ->
(kk=true ->forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros C K Iu H;apply orb_true_iff in C as[Z|C];[apply Nat.eqb_eq in Z;exact(NI_zero q u Z Iu)|].
apply andb_true_iff in C as(Eq & Kt);apply Nat.eqb_eq in Eq;exact(NI_same p q s u Eq(K Kt)Iu H).
Qed.
Lemma keys_kept_r {F} a(s u:state 64 F)r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->
forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(YeV k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=Yi ->evaluate(a,s)=(None,u) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F)r:vframed b=true ->code s=Yi ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F)x v:good x v ->((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->
NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite Ysw by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F)x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->
NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as <-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(YbWj asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F)w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->
NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I & HA & _).
destruct(HA Cp)as(w1 & L1 & B1).
destruct(cmp_words _ _ _ _ _ G)as(w0 & w1' & L0 & L1');rewrite L1 in L1';injection L1' as <-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(YbEi asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F)x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->
exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(YbEi asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F)x sh f args q body ls rt val u0:code s=Yi ->vframed(DecCall x sh f args q)=true ->
QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs & Av & L & Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V & _).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F)x k body ls rt val u0:inG x=true ->code s=Yi ->
QJ.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k ->
(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(YbTG c s u0 _ body ls rt k val C En eq_refl HA E)as(p & -> & B);unfold Ykl in B.
destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exists p;split;[reflexivity|unfold Ykl;lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F)q u:code en=Yi ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(YcV _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qcr.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[
match goal with Hx:eval _ ?e=Some ?v |- NI _(set_var ?x ?v _)=>
refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end
|match goal with En:QJ.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val = ?sh
|- NI ?qq(set_var ?x ?val(set_locals _ _))=>
first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]]end
|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>
first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity]end
|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue |- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end
|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0 |- NI _(dec_clock _)=>
first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity
|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity]end
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity
|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||
bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F)b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YI6 _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qcr.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F)x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p /\Ykl c scratchStart p 416.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
 
Lemma mem_call {F}(s:state 64 F)f args bd ls rt x p k:code s=Yi ->QJ.entry_call s f args bd ls rt ->
(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
FLOOKUP(locals s)x=Some(ValWord p) ->Ykl c scratchStart p(w2n k) ->YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room;unfold Ykl in Room;pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0.
destruct(ProofBatch0084.Qatk.helper_decls)as(_ & Dz & Dc).
destruct Cs as[(-> & ->)|(sr & -> & ->)].
- destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(Ydi s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(Ya6l _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
- destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(Ydi s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(Yb3B _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x && (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with
| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") && roomok x k
| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") && roomok x k
| _=>false end.
Lemma mem_site {F}(s:state 64 F)f args bd ls rt dw:code s=Yi ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->
Ykl c scratchStart dw 384 ->QJ.entry_call s f args bd ls rt ->memok f args=true ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M;destruct(ProofBatch0084.Qatk.helper_decls)as(_ & Dz & Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
YeI bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr & -> & ->)];
[destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & _ & Eb & _)
|destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & _ & Eb & _)];
cbn[eval]in Eb;exists base;exact Eb. }
destruct Ex as(p & Lx).
unfold roomok in Rk;apply orb_true_iff in Rk as[Rk|Rk];apply andb_true_iff in Rk as(Rx & Kk);apply N.leb_le in Kk.
- destruct(group_room s x _ I Rx Lx)as(p' & Q & Rp);injection Q as <-.
exact(mem_call s f args bd ls rt x p k C En Cs Lx ltac:(unfold Ykl in *;lia)).
- apply bool_decide_spec in Rx;subst x;rewrite Ld in Lx;injection Lx as <-.
exact(mem_call s f args bd ls rt _ dw k C En Cs Ld ltac:(unfold Ykl in *;lia)). }
unfold memok in M;
repeat match type of M with context[match ?y with _=>_ end]=>destruct y end;try discriminate M;
apply andb_true_iff in M as(Fz & Rk);apply bool_decide_spec in Fz;
first[exact(Gen _ _ Rk(or_introl(conj Fz eq_refl)))|exact(Gen _ _ Rk(or_intror(ex_intro _ _(conj Fz eq_refl))))].
Qed.
Lemma sub_B {F}(s:state 64 F)bd ls rt p:code s=Yi ->NI p s ->fcls p=2%nat ->
QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");
Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & HB & _)Cp En;destruct(HB Cp)as(w0 & w1 & L0 & L1 & B1 & B01 & B0).
destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(Yhd3 s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp).
Qed.
Lemma sub_C {F}(s:state 64 F)bd ls rt p:code s=Yi ->NI p s ->fcls p=3%nat ->
QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");
Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & _ & HC & _)Cp En;destruct(HC Cp)as(j & Lj & Bj).
destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(Yhd3 s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp).
Qed.
Theorem YiPs {F}(en:state 64 F)(dw:word 64):code en=Yi ->
FLOOKUP(locals en)(strlit "d")=Some(ValWord dw) ->Ykl c scratchStart dw 384 ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
YeI(Yh guestFn_fq12_inv)en c.
Proof.
intros Ce Ld Rd I0 HA;rewrite fqB_eq.
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0.
assert(Site:forall p(s:state 64 F),lreach fqB en p s ->code s=Yi /\FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) /\NI p s).
{ intros p s R;split;[exact(YcV _ _ _ _ Ce R)|split;[rewrite(YiQ(strlit "d")fqB en p s ltac:(vm_compute;reflexivity)R);exact Ld|exact(f_inv en p s Ce I0 HA R)]]. }
assert(W:forall dst v,Ykl c scratchStart dst(8*N.of_nat(length(flatten v))) ->misses_words c dst(flatten v)).
{ intros dst v B;unfold Ykl in B;apply YaCJ;lia. }
apply(Yaus isWF fqB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs & Lds & H);pose proof H as(I & _ & HB & _ & HD).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qcr.subs app]in I1.
apply W;unfold Ykl in Rd|-*.
repeat(destruct I1 as[E|I1];[first[discriminate E|injection E as <- <-]|]);[..|destruct I1].
+ cbn[eval]in D;destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)D)as(p & Q & Rp);unfold Ykl in Rp;injection Q as <-.
cbn in V;injection V as <-;cbn;lia.
+ cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p & -> & Rp);unfold Ykl in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-;cbn in V;injection V as <-;cbn.
rewrite N.mod_small;unfold scratchStart in *;lia.
+ cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p & -> & Rp);unfold Ykl in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-;cbn in V;injection V as <-;cbn.
rewrite N.mod_small;unfold scratchStart in *;lia.
+ cbn[eval]in D;destruct(group_room s(strlit "s1")_ I ltac:(vm_compute;reflexivity)D)as(p & Q & Rp);unfold Ykl in Rp;injection Q as <-.
cbn in V;injection V as <-;cbn;lia.
+ destruct(HB eq_refl)as(w0 & w1 & L0 & L1 & B1 & B01 & B0).
cbn[eval]in V;pose proof(YcLM v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Lq;[|discriminate D].
destruct(group_room s(strlit "q")_ I ltac:(vm_compute;reflexivity)Lq)as(p & -> & Rp);unfold Ykl in Rp.
rewrite L0,L1 in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
assert(Mu:w2n((w0-w1)*n2w 32)%w=(w2n w0-w2n w1)*32)
by(rewrite w2n_mul_small;rewrite Sub;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia].
+ destruct(HD eq_refl)as(iw & Li & Bi).
cbn[eval]in V;pose proof(YcLM v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Lds,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(Mu:w2n(iw*n2w 32)%w=w2n iw*32)
by(rewrite w2n_mul_small;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(f_act en _ _ _ _ A))as I1;
cbv[fqB Qcr.subs app]in I1;repeat(destruct I1 as[I1|I1];[discriminate I1|]);destruct I1.
- intros b0 e0 p s f args bd ls rt A Here Wf En;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs & Lds & H);pose proof H as(I & _).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qcr.subs app]in I1.
repeat(destruct I1 as[<-|I1];[cbn[YJ]in Here;try contradiction|]);[..|destruct I1];destruct Here as[<- <-].
all:first[
exact(YfbJ s _ _ bd ls rt c Cs En ltac:(vm_compute;reflexivity))
|match goal with En:QJ.entry_call _ ?f _ _ _ _ |- _=>exact(Ybss s f _ bd ls rt Cs ltac:(vm_compute;reflexivity)En c)end
|exact(mem_site s _ _ bd ls rt dw Cs I Lds Rd En ltac:(vm_compute;reflexivity))
|exact(sub_B s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En)
|exact(sub_C s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En)].
Qed.
Example fq_decl:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem YiPr {F}(s:state 64 F)args bd ls rt d dw:code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args bd ls rt ->
nth_error args 0=Some d ->eval s d=Some(ValWord dw) ->Ykl c scratchStart dw 384 ->
(forall y sh a tl(u:state 64 F),reached bd(set_locals ls(dec_clock s))(DecCall y sh(strlit "alloc")a tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Nd Ed Rd HA;pose proof En as(vs & Av & _).
destruct(entry2 s _ _ _ _ args vs bd ls rt C fq_decl Av En)as(wd & wa & -> & -> & ->).
destruct(mmap_nth _ _ _ 0 _ Av Nd)as(y & Ny & Ey);rewrite Ed in Ey;injection Ey as <-;cbn in Ny;injection Ny as <-.
match goal with |- YeI _ ?en c=>refine(YiPs en _ C _ Rd _ _)end;
[cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity| |intros y sh a tl u R;exact(HA y sh a tl u(Yac _ _ _ _ R))].
intros x v L;destruct(vcons x)eqn:V;[exfalso|exact(good_free x v V)].
cbn[set_locals locals]in L;rewrite FLOOKUP_FUPDATE_LIST in L.
unfold vcons,inG,inD,inC in V;repeat rewrite orb_true_iff in V;destruct V as[[V|V]|V];apply existsb_exists in V as(g & Ig & Eg);apply bool_decide_spec in Eg;subst g;
repeat(destruct Ig as[<-|Ig];[vm_compute in L;discriminate L|]);destruct Ig.
Qed.

End Protected.
End QdqS.

Module QdqT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Import Q7o Qzo QB1 Qcr QdP QgM Qa3 QnU Qa2 QDn Qadn Qpj QaX Qcw Qfk Qln QaP QcsB Qa8n Qrr.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition Gv:=map strlit["r0";"r1";"s0";"s1";"q";"tmp";"t"].
Definition Dv:=map strlit["d0";"d1"].
Definition inG(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Gv.
Definition inD(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Dv.
Definition Cv:=map strlit["cf";"ri"].
Definition inC(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Cv.
Definition is_c4(sh:shape):bool:=match sh with Comb[One;One;One;One]=>true |_=>false end.
Definition degv(v:panSem.v 64):=exists w,v=ValWord w /\(w2n w<=12 \/w=(n2w 0-n2w 1)%w).
Definition roomv(v:panSem.v 64):=exists p,v=ValWord p /\w2n p+416<=scratchStart.
Definition good(x:varname)(v:panSem.v 64):=(inG x=true ->roomv v) /\(inD x=true ->degv v) /\(inC x=true ->shape_of v=Comb[One;One;One;One]).
Definition VInv {F}(s:state 64 F):=forall x v,FLOOKUP(locals s)x=Some v ->good x v.
Definition vcons(x:varname):bool:=inG x||inD x||inC x.
Definition degcall(f:funname)(args:list(exp 64)):bool:=bool_decide(f=strlit "fq_poly_deg") &&
match args with[_;panLang.Const k]=>w2n k=?13 |_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x && inG y |_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with
| Assign Local x e=>if vcons x then copyok x e else true
| Dec x _ e b=>(if vcons x then copyok x e else true) && vframed b
| DecCall x sh f args b=>(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 sh)else true) && vframed b
| While _ b=>vframed b
| Seq a b|If _ a b=>vframed a && vframed b
| panLang.Call(Some(None,None))_ _=>true
| panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x && degcall f args else true
| panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true
| _=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N & N3);apply orb_false_iff in N as(N1 & N2);split;[|split];intro Q;congruence. Qed.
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
Lemma degcall_ret {F}(s:state 64 F)f args vs b ls sh v z:code s=Yi ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df & Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:QJ.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa & wb & -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _ <-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY |++ list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))
by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YfZ7 _ _ w v Ln E)as(w' & -> & B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F)r,code s=Yi ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;exact I0].
destruct(negb _);[|injection E as <- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;contradiction].
all:first[injection E as <- <-;exact(body(dec_clock s)_ _ Cs B Logic.I I0)|
exact(IH(clock u)ltac:(lia)u eq_refl t r Cu E ok(body(dec_clock s)_ _ Cs B Logic.I I0))].
Qed.
Lemma GD_disj x:inG x=true ->inD x=false /\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma D_disj x:inD x=true ->inG x=false /\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma C_disj x:inC x=true ->inG x=false /\inD x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma copy_good {F}(st:state 64 F)x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx & Gy).
cbn[eval]in E;destruct(I _ _ E)as(R & _);destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F)x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F)x f args vs b ls sh v z:code st=Yi ->(if vcons x then inD x && degcall f args else true)=true ->
extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->
evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx & Dc);destruct(D_disj _ Dx)as(Gx & Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F)x shd f args vs b ls sh v z:code st=Yi ->
(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 shd)else true)=true ->shape_of v=shd ->
extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->
evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Sh Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply orb_true_iff in C as[C|C].
- apply(ret_good st x f args vs b ls sh v z Cs);[rewrite V;exact C|exact Av|exact L|exact Ck|exact E].
- apply andb_true_iff in C as(Cx & S4);destruct(C_disj _ Cx)as(Gx & Dx).
split;[intro G;congruence|split;[intro D;congruence|intros _;rewrite Sh;exact(c4_eq shd S4)]].
Qed.
Lemma vframed_sound {F} p:vframed p=true ->@vkeeps F p.
Proof.
induction p;intro Cv;try discriminate Cv;try solve[apply while_vkeeps,IHp,Cv].
all:intros st t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;first[exact I0|contradiction]].
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Ce & Cb).
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
apply(VInv_restore st u m I0).
exact(IHp Cb(set_var m val st)u res Cs B ok(VInv_set st m val I0(assign_good st m e val I0 Ce V))).
-   destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[|discriminate Cv];cbn[set_kvar].
exact(VInv_set st m val I0(assign_good st m e val I0 Cv V)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A & B);destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+ injection E as <- <-;exact(IHp1 A _ _ _ Cs U ok I0).
+ assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
exact(IHp2 B _ _ _ Cu E ok(IHp1 A _ _ _ Cs U Logic.I I0)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A & B);destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ Cs E ok I0)|exact(IHp2 B _ _ _ Cs E ok I0)].
-   destruct o as[[[[kind x]|][handler|]]|];try destruct kind;try discriminate Cv.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction];
destruct(clock st=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as <- <-;contradiction];
destruct(negb _);[injection E as <- <-;contradiction|].
+ destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-;cbn[set_kvar].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(ret_good st _ _ _ vs b ls sh _ z Cs Cv Av L Ck Rb)).
+ injection E as <- <-;exact I0.
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Cx & Cb).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as <- <-;contradiction].
match type of E with context[if ?cc then _ else _]=>destruct cc eqn:Shc end;[|injection E as <- <-;contradiction];
assert(ShE:shape_of v=s)by(apply andb_true_iff in Shc as(S1 & _);apply bool_decide_spec in S1;exact S1);destruct(evaluate(p,_))as[o u]eqn:U;cbv beta iota zeta in E;injection E as <- <-.
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
apply(VInv_restore st u _ I0).
refine(IHp Cb _ u o _ U ok _);[exact Cz|].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(dret_good st _ _ _ _ vs b ls sh _ z Cs Cx ShE Av L Ck Rb)).
Qed.
 
Lemma msb_small(w:word 64):w2n w<=12 ->word_msb w=false.
Proof. intro B;rewrite word_msb_w2n;apply N.leb_gt;change(INT_MIN 64)with 9223372036854775808;lia. Qed.
Lemma lt_small(a b:word 64):w2n a<=12 ->w2n b<=12 ->(word_lt a b=true <->w2n a<w2n b).
Proof.
intros Ba Bb;rewrite(WORD_LT a b),(msb_small a Ba),(msb_small b Bb);split;[intros[(_ & L)|(Q & _)];[exact L|discriminate Q]|intro L;left;split;[reflexivity|exact L]].
Qed.
Lemma lt_m1_small(b:word 64):w2n b<=12 ->word_lt(n2w 0-n2w 1)b=true.
Proof. intro Bb;apply WORD_LT;right;rewrite(msb_small b Bb);split;[vm_compute;reflexivity|discriminate]. Qed.
Lemma nlt_small_m1(a:word 64):w2n a<=12 ->word_lt a(n2w 0-n2w 1)=false.
Proof.
intro Ba;destruct(word_lt a(n2w 0-n2w 1))eqn:L;[|reflexivity];exfalso.
apply WORD_LT in L;rewrite(msb_small a Ba)in L;destruct L as[(Q & _)|(Q & _)];[vm_compute in Q;discriminate Q|discriminate Q].
Qed.
 
Lemma deg_pos(w:word 64):degv(ValWord w) ->word_lt(n2w 0)w=true ->1<=w2n w<=12.
Proof.
intros(w' & Q & [B|M])L;injection Q as <-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia)B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
 
Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' & Q & [B|M])B1 L;injection Q as <-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
 
Definition fqB:prog 64:=Eval cbv[Yh guestFn_fq12_inv]in Yh guestFn_fq12_inv.
Lemma fqB_eq:Yh guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x |_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x |[]=>false end.
Definition fcls(q:prog 64):nat:=match q with
| DecCall x _ _ _ _=>if bool_decide(x=strlit "d0")then 1 else if bool_decide(x=strlit "linv")then 1 else
if bool_decide(x=strlit "cf")then 2 else if bool_decide(x=strlit "qz")then 3 else if bool_decide(x=strlit "ri")then 4 else 0
| Dec x _ _ _=>if bool_decide(x=strlit "lead")then 1 else if bool_decide(x=strlit "top")then 2 else
if bool_decide(x=strlit "qj")then 3 else if bool_decide(x=strlit "si")then 4 else 0
| Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0
| panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else
if callhead f args "fq_poly_submul" "tmp" then 3 else 0
| Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1
| Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0
| Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz")then 3 else 0
| _=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\
1<=w2n w1 /\w2n w1<=w2n w0 /\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u /\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[]end.
Lemma NI_zero {F} q(u:state 64 F):fcls q=0%nat ->VInv u ->NI q u.
Proof. intros Z Iu;split;[exact Iu|rewrite Z;split;[intro N;discriminate N|split;[intro N;discriminate N|split;intro N;discriminate N]]]. Qed.
Lemma NI_same {F} p q(s u:state 64 F):fcls q=fcls p ->
(forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros Eq K Iu(_ & HA & HB & HC & HD);unfold NI;rewrite Eq in K|-*.
split;[exact Iu|split;[|split;[|split]]];intro N;rewrite N in K;cbn[ckeys]in K.
- destruct(HA N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HB N)as(w0 & w1 & L0 & L1 & B);exists w0,w1;rewrite(K(strlit "d0")ltac:(cbn;tauto)),(K(strlit "d1")ltac:(cbn;tauto));auto.
- destruct(HC N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HD N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
Qed.
Lemma NI_tr {F} p q(s u:state 64 F)(kk:bool):((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && kk))=true ->
(kk=true ->forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros C K Iu H;apply orb_true_iff in C as[Z|C];[apply Nat.eqb_eq in Z;exact(NI_zero q u Z Iu)|].
apply andb_true_iff in C as(Eq & Kt);apply Nat.eqb_eq in Eq;exact(NI_same p q s u Eq(K Kt)Iu H).
Qed.
Lemma keys_kept_r {F} a(s u:state 64 F)r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->
forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(YeV k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=Yi ->evaluate(a,s)=(None,u) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F)r:vframed b=true ->code s=Yi ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F)x v:good x v ->((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->
NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite Ysw by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F)x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->
NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as <-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(YbWj asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F)w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->
NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I & HA & _).
destruct(HA Cp)as(w1 & L1 & B1).
destruct(cmp_words _ _ _ _ _ G)as(w0 & w1' & L0 & L1');rewrite L1 in L1';injection L1' as <-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(YbEi asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F)x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->
exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(YbEi asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F)x sh f args q body ls rt val u0:code s=Yi ->vframed(DecCall x sh f args q)=true ->
QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs & Av & L & Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V & _).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F)x k body ls rt val u0:inG x=true ->code s=Yi ->
QJ.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k ->
(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(Yauw s u0 _ body ls rt k val C En eq_refl HA E)as(p & -> & B).
destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exists p;split;[reflexivity|lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F)q u:code en=Yi ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(YcV _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qcr.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[
match goal with Hx:eval _ ?e=Some ?v |- NI _(set_var ?x ?v _)=>
refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end
|match goal with En:QJ.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val = ?sh
|- NI ?qq(set_var ?x ?val(set_locals _ _))=>
first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]]end
|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>
first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity]end
|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue |- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end
|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0 |- NI _(dec_clock _)=>
first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity
|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity]end
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity
|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||
bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F)b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YI6 _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qcr.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F)x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p /\w2n p+416<=scratchStart.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
 
Lemma mem_call {F}(s:state 64 F)f args bd ls rt c x p k:code s=Yi ->QJ.entry_call s f args bd ls rt ->
(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+w2n k<=scratchStart ->scratchStart<=w2n c ->YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room Hc;pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0.
destruct(ProofBatch0084.Qatk.helper_decls)as(_ & Dz & Dc).
destruct Cs as[(-> & ->)|(sr & -> & ->)].
- destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(Ydi s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(YaW7 _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
- destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(Ydi s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(YaCp _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x && (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with
| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") && roomok x k
| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") && roomok x k
| _=>false end.
Lemma mem_site {F}(s:state 64 F)f args bd ls rt c dw:code s=Yi ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->
w2n dw+384<=scratchStart ->QJ.entry_call s f args bd ls rt ->memok f args=true ->scratchStart<=w2n c ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M Hc;destruct(ProofBatch0084.Qatk.helper_decls)as(_ & Dz & Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
YeI bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr & -> & ->)];
[destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & _ & Eb & _)
|destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & _ & Eb & _)];
cbn[eval]in Eb;exists base;exact Eb. }
destruct Ex as(p & Lx).
unfold roomok in Rk;apply orb_true_iff in Rk as[Rk|Rk];apply andb_true_iff in Rk as(Rx & Kk);apply N.leb_le in Kk.
- destruct(group_room s x _ I Rx Lx)as(p' & Q & Rp);injection Q as <-.
exact(mem_call s f args bd ls rt c x p k C En Cs Lx ltac:(lia)Hc).
- apply bool_decide_spec in Rx;subst x;rewrite Ld in Lx;injection Lx as <-.
exact(mem_call s f args bd ls rt c _ dw k C En Cs Ld ltac:(lia)Hc). }
unfold memok in M;
repeat match type of M with context[match ?y with _=>_ end]=>destruct y end;try discriminate M;
apply andb_true_iff in M as(Fz & Rk);apply bool_decide_spec in Fz;
first[exact(Gen _ _ Rk(or_introl(conj Fz eq_refl)))|exact(Gen _ _ Rk(or_intror(ex_intro _ _(conj Fz eq_refl))))].
Qed.
Lemma sub_B {F}(s:state 64 F)bd ls rt c p:code s=Yi ->NI p s ->fcls p=2%nat ->
QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");
Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->scratchStart<=w2n c ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & HB & _)Cp En Hc;destruct(HB Cp)as(w0 & w1 & L0 & L1 & B1 & B01 & B0).
destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(Yhd7 s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp Hc).
Qed.
Lemma sub_C {F}(s:state 64 F)bd ls rt c p:code s=Yi ->NI p s ->fcls p=3%nat ->
QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");
Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->scratchStart<=w2n c ->
YeI bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & _ & HC & _)Cp En Hc;destruct(HC Cp)as(j & Lj & Bj).
destruct(Ydi s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(Yhd7 s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp Hc).
Qed.


Example fq_decl:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
 
End QdqT.

Module QbXG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Import Q7o QB1 Qcic Qc5 Qaa Qa8n Qblx.

Open Scope N_scope.
 
Definition pR:=strlit "pre_alt_bn128_pairing_check".
Definition handledP(f:funname):bool:=handled5 f ||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Definition hardP_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isWB f && negb(handledP f) |_=>false end.
Definition hc_tableP:=filter(fun it=>negb(handledP(fst it)))YbHL.
Fixpoint hc_growP(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_growP n(bad++map fst(filter(fun it=>negb(YacZ(fst it)bad) &&existsb(fun g=>YacZ g bad)(snd it))hc_tableP))end.
Definition hardP_reachers:=Eval vm_compute in hc_growP 40(filter(fun f=>isWB f && negb(handledP f))(map fst(functions guestAst))).
Definition hardP_allowed f:=negb(YacZ f hardP_reachers).
Definition bnI:=strlit "bn254_init".
Local Example pm_ok:forallb(YaE hardP_call hardP_allowed)(functions guestAst)=true /\excludes_site hardP_call hardP_allowed(bodyof pR)=true /\
In pR closed5 /\Yoh pR=true /\
chkA isW1 wreq1 nalts(fun g=>memb g[])statB[] [] [] [] (bodyof bnI)=true /\
forallb(fun f=>isW1 f)(Qcr.callees(bodyof bnI))=true /\
forallb(fun p=>match p with panLang.Store de _=>match Yi5 de with Some _=>false |None=>true end |_=>true end)(Qcr.subs(bodyof bnI))=true /\
wreqB(strlit "fq12_inv")=fun args=>match args with[d;_]=>Some[(d,384)] |_=>None end.
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;auto 10|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|reflexivity]]]]]]]. Qed.
Import QdqT.
Local Opaque Yi guestAst evaluate dispatcher.

Section Pairing.
Context {F:Type}(caller:state 64 F)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis C:code caller=Yi.
Hypothesis Entry:QJ.entry_call caller pR args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YG ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YJj rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
 
Hypothesis HGB:forall q(u:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))q u ->okG scratchStart statB u.




End Pairing.
End QbXG.

Module QbOj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qnx QyU.
Import Ql5 QaJN QlG Qzm Qvl.
Import Qatk QaAC Qua QY0 QzU Qpj QQ Qnp QAP QCg Qh7 Q42 Qah9 Q3q Qax QvK Qhn.
Open Scope N_scope.
Import QaJO Qbgb QDh QaSv.
Import Q4s Qbh3.
Import Qa6U QapV.
Import Qbzo Qblx Qblw Qadn QdP QaWP Qbzm Qbzn QtL QEh Qbwr QxL Qbk4 Qx4 Qan Qbdo.
Import QB1 Qcib Qcic Qcid Qb9S QbXF Q7o.
Import QdqQ QdqS QbXG QcFC QbGq Qcr.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YbvL {F}(caller:state 64 F)args ls rt ev c:
code caller=Yi ->
QJ.entry_call caller pR args(bodyof pR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof pR)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
(forall q u,reached(bodyof pR)en q u ->Ya2u u) ->
YnE c caller(bodyof pR)ls.
Proof.
intros C Entry Ev Fr Below en HAall Warm res last Run Flow.
destruct QbXG.pm_ok as(Cl & X & _ & Port & _ & _ & _ & Wfq).
pose proof(proj1(forallb_forall _ _)(proj1 pair_check)pR(or_introl eq_refl))as Root;cbv beta in Root.
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0084.Qatk.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof pR)en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[]en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
destruct Qb9S.serial_ok as(_ & _ & S64 & S32 & U256).
refine(YaFb isWB(bodyof pR)en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(YaC2 _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yi5 de)as[k|]eqn:K end.
* exact(YaQl caller s pR args(bodyof pR)ls rt _ _ k dst v ev c C Port Entry Ev
(Yjv _ _ _ _ _ _ _ A)Fr Out K D V).
* pose proof(sep_actA_store c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs YePK b0 e0 _ _ s dst v A K D V)as Le.
destruct Le as(Fit & [Under|Over]);[apply YWe;exact Under|apply YaaM;lia].
+ intros dst D E.
pose proof(sep_actA_byte c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs YePK b0 e0 _ _ s dst A D)as Le.
destruct Le as(_ & [Under|Over]);[subst c;pose proof(YaMF dst);lia|exact(YbDn c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YN _ _ Ce _ _(Yjv _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs YePK b0 e0 p s f args' A Here Wf)as(ie & rs & Ii & Wq & Rg & Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(handledP f)eqn:Hp.
2:{ exfalso;pose proof(YaT hardP_call hardP_allowed Cl _ _ _ _ Ce X(Yjv _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[hardP_call]in M;rewrite Wf,Hp in M;discriminate M. }
unfold handledP in Hp;apply orb_true_iff in Hp as[Hp|Bf];[apply orb_true_iff in Hp as[H5|Bb]|].
2:{ apply bool_decide_spec in Bb;subst f.
pose proof(Qcr.entry_body s _ args' bd ls' rt' Cs En)as Eb.
assert(Eb':bd=bodyof bnI)by(rewrite Eb;reflexivity);clear Eb;subst bd.
intros rr t Eval _.
pose proof(Yed6(set_locals ls'(dec_clock s)) (Warm _ _(Yjv _ _ _ _ _ _ _ A)))as G.
change(evaluate(bodyof bnI,set_locals ls'(dec_clock s))=(Some(panSem.Return(ValWord(n2w 0))),empty_locals(set_locals ls'(dec_clock s))))in G.
rewrite G in Eval;injection Eval as <- <-;reflexivity. }
all: assert(Whole:YeI bd(set_locals ls'(dec_clock s))c ->YnE c s bd ls')
by(intros Writes rr t Eval _;exact(YgH bd(set_locals ls'(dec_clock s))c Cs Writes(bd,set_locals ls'(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)rr t Eval)).
all: apply Whole.
2:{ apply bool_decide_spec in Bf;subst f;rewrite Wfq in Wq.
destruct args' as[|d[|a[|x r]]];cbn in Wq;try discriminate Wq;injection Wq as <-.
destruct(Ydi s _ _ bd ls' rt' _ _ _ 0%nat(strlit "d")d Cs En ltac:(vm_compute;reflexivity)eq_refl eq_refl)as(dw & _ & Ed & _).
refine(YiPr c s _ bd ls' rt' d dw Cs En eq_refl Ed
(Rg _ 384 dw(or_introl eq_refl)(Same _ _ Ed))_).
intros y sh a2 tl u R1;apply HAall with(y:=y)(sh:=sh)(args':=a2)(tl:=tl).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(Yjv _ _ _ _ _ _ _ A)(call_child p s _ _ _ _ _ Here En))R1).
}
destruct(YaGS f)eqn:Ez.
+ apply orb_true_iff in Ez as[Cg|Hh].
* apply bool_decide_spec in Cg;subst f.
pose proof(YBm caller pR args(bodyof pR)ls rt ev C Port Entry Ev _ _(Yjv _ _ _ _ _ _ _ A))as Evs.
exact(YbDV s args' bd ls' rt' ev c Cs Evs En Fr Out).
* exact(Ybss s f args' bd ls' rt' Cs Hh En c).
+ rewrite(wreqB_handled f _ H5 Ez)in Wq.
set(a2:=map(csub ie)args')in *;clearbody a2.
pose proof H5 as Hf';unfold handled5,YaCv in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(YcGe s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(Ycjs s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YcF2 a2 rs Wq)as(d & v & -> & ->).
destruct(Ydi s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0084.Qatk.helper_decls)eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold YbkS in S64;apply andb_true_iff in S64 as(Rt & Xs).
exact(YcaG(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw(Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(Yd6e a2 rs Wq)as(d & v & -> & ->).
destruct(Ydi s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0084.Qatk.sb32_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold YbkS in S32;apply andb_true_iff in S32 as(Rt & Xs).
exact(YcaG(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw(Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(YeeH s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(Yd6f a2 rs Wq)as(a0 & d & -> & ->).
destruct(Ydi s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 Qblx.u256_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold YbkS in U256;apply andb_true_iff in U256 as(Rt & Xs).
exact(YcaG(set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Rg d 32 w(or_introl eq_refl)Ew)).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbOj.

Module Qcie.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU QB1 QC1 LinDom QgM QCY QdP.
Local Opaque Yi guestAst evaluate.
Import LinRel QaJO.
Section SeparatedLinearRooms.
Variable cell:word 64.
 
Definition Y4t(H:N)(p:word 64)(n:Z):Prop:=
(Z.of_N(w2n p)+n<=Z.of_N H /\
(Z.of_N(w2n p)+n<=Z.of_N(w2n cell) \/ Z.of_N(w2n cell)+8<=Z.of_N(w2n p)))%Z.
Lemma Yg7h H p n:Y4t H p(Z.of_N n) <->Ykl cell H p n.
Proof. unfold Y4t,Ykl;lia. Qed.
Definition sepRm {F} H(rm:rmE)(s:state 64 F):=forall x L px,In(x,L)rm ->FLOOKUP(locals s)x=Some(ValWord px) ->
exists v,leval s L=Some v /\Y4t H px v.
Lemma Ye2P {F} H env rm(s:state 64 F)x L px:sepH cell H env s ->sepRm H rm s ->In L(Yb9H env rm x) ->FLOOKUP(locals s)x=Some(ValWord px) ->
exists v,leval s L=Some v /\Y4t H px v.
Proof.
intros O Om I Lx;unfold Yb9H in I;apply in_app_or in I as[I|I];apply in_map_iff in I as([x' c] & <- & I);apply filter_In in I as(I & B);
apply bool_decide_spec in B;cbn in B;subst x'.
- exists(Z.of_N c);rewrite Y75;split;[reflexivity|];apply Yg7h;exact(O x c px I Lx).
- exact(Om x c px I Lx).
Qed.
Section Rooms.
Variable env:renv.
Variable rm:rmE.
Variable ie:ienv.
Variable R:list lin.
Lemma pokR_apart {F} H(s:state 64 F)de n d:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->YYB R s ->pokR env rm ie R de n=true ->(0<=n)%Z ->
eval s de=Some(ValWord d) ->Y4t H d n.
Proof.
intros Hd O Om Ii Rk P Np E;unfold pokR in P;destruct(pdec de)as[[x o]|]eqn:Pd;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx & I & En).
destruct(Ycvz s de x o d Pd E)as(px & ov & Lx' & Eo & ->).
destruct(Ye2P H env rm s x Lx px O Om I Lx')as(vx & Ex & Bx).
destruct(YarO ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
pose proof(YaAX ie R s _ _ Ii Rk En(Yaj3 s _ _ _ _(YV8 s _ _ _ _ Ub Ex)(Y75 s n)))as W.
destruct(Ycm7 px ov H vx b n Hd(proj1 Bx)(proj2 Bo)ltac:(lia)Np)as(Ad & _);unfold Y4t in *;rewrite Ad;lia.
Qed.
Lemma Yiyt {F} H(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->YYB R s ->eval s e=Some val ->
sepRm H(drm env rm ie R y e)(set_var y val s).
Proof.
intros Hd O Om Ii Rk E x L px I Lx;unfold drm in I;destruct(pdec e)as[[x0 o]|]eqn:Pd;[|destruct I].
destruct(bool_decide(x0=y))eqn:Xy;[destruct I|];assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xy;discriminate Xy).
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|destruct I];destruct(memv y Uo)eqn:My;[destruct I|].
apply in_flat_map in I as(L0 & I0 & I);destruct(negb(memv y L0) && ent ie R(lsub Uo L0))eqn:C;[|destruct I].
destruct I as[Eq|[]];injection Eq as <- <-;apply andb_true_iff in C as(M0 & En);apply negb_true_iff in M0.
rewrite Yni in Lx;injection Lx as ->.
destruct(Ycvz s e x0 o px Pd E)as(p0 & ov & Lx0 & Eo & Qd).
destruct(Ye2P H env rm s x0 L0 p0 O Om I0 Lx0)as(vx & Ex & Bx).
destruct(YarO ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
pose proof(YaAX ie R s _ _ Ii Rk En(YV8 s _ _ _ _ Ub Ex))as W.
destruct(Ycm7 p0 ov H vx b 0 Hd(proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad & _).
exists(vx-b)%Z;split;[|unfold Y4t in *;rewrite Qd,Ad;lia].
assert(Ml:memv y(lsub L0 Uo)=false)by exact(Ygoo y L0 Uo M0 My).
rewrite(Ycq9 s y _ _ Ml);exact(YV8 s _ _ _ _ Ex Ub).
Qed.
End Rooms.
Definition YbkP(H:N)(jp:nat*plin)(vs:list(panSem.v 64)):=forall p,nth_error vs(fst jp)=Some(ValWord p) ->
exists pv,pval(snd jp)vs=Some pv /\Y4t H p pv.
Lemma Ykek {F} H env rm ie R(s:state 64 F)args vs jp:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->YYB R s ->
extra.OPT_MMAP(eval s)args=Some vs ->prelok env rm ie R args jp=true ->YbkP H jp vs.
Proof.
intros Hd O Om Ii Rk Av P p Np;unfold prelok in P;destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P].
destruct(pdec e)as[[x o]|]eqn:Pd;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx & I & C);apply andb_true_iff in C as(E1 & E2).
destruct(mmap_nth _ _ _ _ e Av Ne)as(v & Nv & Ev);rewrite Np in Nv;injection Nv as <-.
destruct(Ycvz s e x o p Pd Ev)as(px & ov & Lx' & Eo & ->).
destruct(Ye2P H env rm s x Lx px O Om I Lx')as(vx & Ex & Bx).
destruct(YarO ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
destruct(Ycwx ie R args s vs true _ U Ii Rk Av Ps)as(pv & u & Pv & Eu & Bu).
pose proof(YaAX ie R s _ _ Ii Rk E1(YV8 s _ _ _ _ Ub Ex))as W1.
pose proof(YaAX ie R s _ _ Ii Rk E2(YV8 s _ _ _ _(Yaj3 s _ _ _ _ Ub Eu)Ex))as W2.
destruct(Ycm7 px ov H vx b 0 Hd(proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad & _).
exists pv;split;[exact Pv|unfold Y4t in *;rewrite Ad;lia].
Qed.
End SeparatedLinearRooms.
End Qcie.

Module QcsC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU QB1 QC1 LinDom LinRel Qab QaC QDe QaY Qrr QdP.
Local Opaque Yi guestAst evaluate.
Import QCj QaJO Qbgb Qcib Qcie.
Section SeparatedR.
Variable cell:word 64.
Definition sepR {F} H(lr:lrE)(s:state 64 F):=sepRm cell H(fst lr)s /\YYB(snd lr)s.
Lemma sepR_keep {F} H lr pr(s u:state 64 F):sepR H lr s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepR H(ckR pr lr)u.
Proof.
intros(Om & Rk)K;split.
- intros x L px I Lx;cbn[fst ckR]in I;apply filter_In in I as(I & P);apply andb_true_iff in P as(Px & PL).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v & Ev & B);exists v;split;[rewrite(Ycq8 s u pr L PL K);exact Ev|exact B].
- intros L I;cbn[snd ckR]in I;apply filter_In in I as(I & P);destruct(Rk L I)as(v & Ev & B);exists v;split;[rewrite(Ycq8 s u pr L P K);exact Ev|exact B].
Qed.
Lemma sepR_same {F} H lr(s u:state 64 F):locals u=locals s ->sepR H lr s ->sepR H lr u.
Proof.
intros Q(Om & Rk);split.
- intros x L px I Lx;rewrite Q in Lx;destruct(Om x L px I Lx)as(v & Ev & B);exists v;split;[rewrite(YaWF s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
- intros L I;destruct(Rk L I)as(v & Ev & B);exists v;split;[rewrite(YaWF s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
Qed.
Lemma sepR_nil {F} H(s:state 64 F):sepR H([],[])s.
Proof. split;[intros x L px[]|intros L[]]. Qed.
Lemma sep_gaddR_ok {F} H ie lr(s:state 64 F)pos g w:iok ie s ->sepR H lr s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->sepR H(gaddR pos ie g lr)s.
Proof. intros Ii(Om & Rk)G P;split;[exact Om|exact(Ya8Q _ _ s(YdxE ie(snd lr)s pos g w Ii Rk G P)Rk)]. Qed.
Lemma sepRm_app {F} H A B(s:state 64 F):sepRm cell H A s ->sepRm cell H B s ->sepRm cell H(A++B)s.
Proof. intros RA RB x L px I;apply in_app_or in I as[I|I];[exact(RA x L px I)|exact(RB x L px I)]. Qed.
Lemma sep_decR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR H lr s ->eval s e=Some val ->
sepR H(decR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii(Om & Rk)E;pose proof(sepR_keep H lr(neqv y)s(set_var y val s)(conj Om Rk)(fun k K=>YgK s y val k(Yru y k K)))as(Om' & Rk').
split;[exact(sepRm_app H _ _ _(Yiyt cell env(fst lr)ie(snd lr)H s y e val Hd O Om Ii Rk E)Om')|exact(Ya8Q _ _ _(YfRU ie(snd lr)s y e val Ii Rk E)Rk')].
Qed.
Lemma sep_postR_ok {F} H ie lr p(s t:state 64 F):iok ie s ->sepR H lr s ->evaluate(p,s)=(None,t) ->sepR H(postR ie p lr)t.
Proof.
intros Ii OR E;assert(Kp:forall k,keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k)by(intros k K;exact(YeV k(p,s)K None t E(or_introl eq_refl))).
pose proof(sepR_keep H lr _ s t OR Kp)as Df.
destruct p;try exact Df;cbn[postR].
destruct(exitsS(refT[]e ie)p1)eqn:X;[|exact Df].
assert(G0:eval s e=Some(ValWord(n2w 0))).
{ pose proof E as E';rewrite evaluate_eqn in E';cbn[evaluate_body]in E';rewrite ?fix_clock_evaluate in E'.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E'.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok[]e ie s w Ii(Yr1 s)G Nz)E').
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;reflexivity. }
destruct OR as(Om & Rk);destruct Df as(Om' & Rk');split;[exact Om'|].
apply Ya8Q;[|exact Rk'].
pose proof(YdxE ie(snd lr)s false e(n2w 0)Ii Rk G0 ltac:(rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity))as Gr.
intros L I;apply filter_In in I as(I & Pk);destruct(Gr L I)as(v & Ev & B);exists v;split;[rewrite(Ycq8 s t _ L Pk Kp);exact Ev|exact B].
Qed.
Section ProvR2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Lemma sep_prelokS_sound {F} H env ix ie R(s:state 64 F)args vs jp:H<dimword 64 ->sepH cell H env s ->okIx ix s ->iok ie s ->YYB R s ->sepG cell H stat s ->
extra.OPT_MMAP(eval s)args=Some vs ->prelokS stat env ix ie R args jp=true ->YbkP cell H jp vs.
Proof.
intros Hd O Oi Ii Rk Og Av P p Np;unfold prelokS in P.
destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lmax ie U)as[c|]eqn:Mx;[|discriminate P].
destruct(mmap_nth _ _ _ _ e Av Ne)as(v & Nv & Ev);rewrite Np in Nv;injection Nv as <-.
pose proof(YaRG cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env(ixi ie++ix)s(csub ie e)(Z.to_N c)p Hd O
(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og P(YbFa ie s e _ Ii Ev))as B.
destruct(Ycwx ie R args s vs true _ U Ii Rk Av Ps)as(pv & t & Pv & Et & Bt).
destruct(YdEu ie s U c Ii Mx)as(t' & Et' & Bc);rewrite Et in Et';injection Et' as <-.
exists pv;split;[exact Pv|unfold Y4t,Ykl in *;lia].
Qed.
Lemma sep_cokR_req {F} H env lr ix ie(s:state 64 F)f args vs:H<dimword 64 ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->
cokR isW alts inS stat prel prr env lr ix ie f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->YbkP cell H jp vs) /\(forall P,In P(prr f) ->Ybww P vs).
Proof.
intros Hd O(Om & Rk)Oi Ii Og C Av;unfold cokR in C;apply andb_true_iff in C as(C & Cr);apply andb_true_iff in C as(_ & Cp).
rewrite forallb_forall in Cp,Cr;split.
- intros jp I;pose proof(Cp jp I)as P0;apply orb_true_iff in P0 as[P|P].
+ exact(Ykek cell H env(fst lr)ie(snd lr)s args vs jp Hd O Om Ii Rk Av P).
+ exact(sep_prelokS_sound H env ix ie(snd lr)s args vs jp Hd O Oi Ii Rk Og Av P).
- intros P I;exact(YgHG ie(snd lr)s args vs P Ii Rk Av(Cr P I)).
Qed.
Section ActR.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkR_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->
sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[chkR]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+ exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ exact(sep_decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply YgK;exact(Yru x k K).
+ exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+ exact(YDD se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postR ie p lr),(ck(fun k=>keeps_local k p)ix),(postS ie p);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(Yabz cell H env _ s u O);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sep_postR_ok H ie lr p s u Ii OR H0).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postS_sound ie p s u Ii H0).
+ exact(sok_SP se s u So(YEb(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(Yam4 ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(Yr1 s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(Yam4 ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yr1 s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(ckR(fun k=>keeps_local k p)lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(Yabz cell H env _ s _ O);intros k K;reflexivity.
+ exact(sepR_same H _ s(dec_clock s)eq_refl(sep_gaddR_ok H J _ s true g w(Mono s Ii)(sepR_keep H lr _ s s OR(fun k _=>eq_refl))H0 Pw)).
+ exact(Ya5z g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ckR(fun k=>keeps_local k p)lr),(ck(fun k=>keeps_local k p)ix),J;
split;[cbn[chkR];rewrite(YaV8 _ 7 J Cl),!YaM1,ckR_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(Yabz cell H env _ s u O);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|apply(sepR_keep H lr _ s u OR);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|refine(Ya5w _ _ u Cl(YakG[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yr1 _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(Yabz cell H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(sepR_keep H lr _ s _ OR);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(Y6G se s _ key So);intros x N;rewrite YgK by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd |None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+ assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(Yabz cell H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YbTl ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(YbTG cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-;unfold Ykl in *;lia.
+ assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)
by(intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>Yru key k K(eq_sym Q))))as(Om' & Rk').
destruct OR as(Om & Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
pose proof En as En0;destruct En0 as(vs & Av & _);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
* apply sepRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as <-.
destruct(YarO ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv & -> & l0 & h0 & El & _ & Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>
destruct(YbTG cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(HA key sh _ q s At)Ev)as(pp & -> & Bd)end.
intros x L px[Eq|[]];injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-.
exists l0;split;[rewrite(YaWF s _ La(fun k I=>Kk k(fun Q=>Yb3E key La k M I(eq_sym Q))));exact El|unfold Y4t,Ykl in *;lia].
* apply Ya8Q;[|exact Rk'].
refine(Yc7s ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w & pv & -> & Pv & B);exists w,pv;split;[apply Yni|split;assumption].
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
* lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w & -> & Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(YaWm key(lo,hi)ie _ w Ii' Bw).
* apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(YDD se _ key sh val So' Hs)end.
Qed.
Theorem sep_chkR_sound se env lr ix ie q(u:state 64 F):chkR isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' & env' & lr' & ix' & ie' & A' & O' & OR' & Oi' & Ii' & S');exact(sep_chkR_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActR.
Lemma sep_storeR_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->Yi5 de=None ->
sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ykl cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om & Rk)Oi Ii Og So D V;cbn[chkR]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Yaik se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(YaRG cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Yc8W cell isW(fun _ _=>None)alts inS stat[]H env ie s de(8*n)dst Hd O Og Ii(Yr1 s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);unfold Y4t,Ykl in *;lia.
Qed.
Lemma sep_byteR_site {F} H se env lr ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(StoreByte de dv)=true ->
sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->Ykl cell H dst 1.
Proof.
intros Hd A O(Om & Rk)Oi Ii Og D;cbn[chkR]in A;apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(YaRG cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Yc8W cell isW(fun _ _=>None)alts inS stat[]H env ie s de 1 dst Hd O Og Ii(Yr1 s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de 1 dst Hd O Om Ii Rk A ltac:(lia)D);unfold Y4t,Ykl in *;lia.
Qed.
Lemma entry_sepR {F} H(s:state 64 F)f args vs bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->fcheckR isW alts inS stat rets prel prr rrel f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ykl cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
(forall jp,In jp(prel f) ->YbkP cell H jp vs) ->(forall P,In P(prr f) ->Ybww P vs) ->
chkR isW alts inS stat rets prel prr rrel(params f)(env0(fun _=>fst al)f)(lr0 prel prr f)[] (ie0A al f)bd=true /\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\iok(ie0A al f)(set_locals ls(dec_clock s)) /\sepR H(lr0 prel prr f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C En Av Fc Sp Ip Pr Pq.
assert(LR:sepR H(lr0 prel prr f)(set_locals ls(dec_clock s))).
{ unfold fcheckR in Fc;destruct En as(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
set(x0:=set_locals(FEMPTY |++ ZIP(MAP fst ps,vs))(dec_clock s)).
assert(PN:forall i,(i<length ps)%nat ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros i Li;unfold x0,pname,params;cbn[locals set_locals];rewrite D;destruct(nth_error ps i)as[[x sh]|]eqn:Ni;[|apply nth_error_None in Ni;lia].
apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Ni;reflexivity]. }
assert(PNx:forall P:plin,forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P)=true ->forall i,In i(map fst(snd P)) ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros P Fb i I;apply in_map_iff in I as([i' a] & <- & I);rewrite forallb_forall in Fb;pose proof(Fb _ I)as Li;apply Nat.ltb_lt in Li;exact(PN i' Li). }
apply andb_true_iff in Fc as(Fc & _);apply andb_true_iff in Fc as(Fp & Fq).
rewrite forallb_forall in Fp,Fq;split.
- intros x L px I Lx;unfold lr0 in I;cbn[fst]in I;apply in_map_iff in I as([j P] & Eq & I);injection Eq as <- <-;cbn[fst snd]in Lx|-*.
pose proof(Fp _ I)as Fj;cbn[fst snd]in Fj;apply andb_true_iff in Fj as(Lj & Ft);apply Nat.ltb_lt in Lj.
change(FLOOKUP(locals x0)(pname f j)=Some(ValWord px))in Lx;rewrite(PN j Lj)in Lx;destruct(Pr _ I px Lx)as(pv & Pv & B).
exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YdDD x0 f P vs(PNx P Ft));exact Pv.
- intros L I;unfold lr0 in I;cbn[snd]in I;apply in_map_iff in I as(P & <- & I).
destruct(Pq _ I)as(pv & Pv & B);exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YdDD x0 f P vs(PNx P(Fq _ I)));exact Pv. }
destruct En as(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C in L.
unfold fcheckR,ie0A,env0,pname,params in Fc,Sp,Ip|-*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
apply andb_true_iff in Fc as(_ & Fa).
rewrite forallb_forall in Fa;specialize(Fa al Ial).
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fa as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split;[|split;[|exact LR]]].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YaIC _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Yby3 ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YaxX _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(YNu _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YNu _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YaIC _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
End ProvR2.
Section GlobalR.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv)(lrs:lrE).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkR isW alts inS stat rets prel prr rrel se0 en0 lrs[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rl:sepR H lrs start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckR isW alts inS stat rets prel prr rrel f=true.
Hypothesis HRall:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRRall:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Theorem sep_actR_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->
exists se env lr ix ie,chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true /\sepH cell H env u /\sepR H lr u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H rb start C Hd HS _ _ HRall HRRall se0 en0 lrs[] []q u Root Ro Rl(okIx_nil _)(Ybtf _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(YakS rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(YakS rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
pose proof(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie p f args Ap Here)as Cok.
pose proof En as En0;destruct En0 as(vs & Av & _).
pose proof(HGall p s(Yjv isW rb start _ _ _ _ A))as Og.
destruct(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip Og Cok Av)as(Pr & Pq).
unfold cokR in Cok;rewrite Wf in Cok;apply andb_true_iff in Cok as(Cok & _);apply andb_true_iff in Cok as(Cok & _).
apply andb_true_iff in Cok as(Si & Ex);apply existsb_exists in Ex as(al & Ial & Alok);unfold altokR in Alok;apply andb_true_iff in Alok as(Rooms & Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ykl cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(YaRG cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s _ r a Hd Op Oix Og P(YbFa ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iargR in P;cbn[fst snd]in P;rewrite N in P.
destruct(lbi ie(snd lr)x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(mmap_nth _ _ _ j x Av N)as(v & _ & Ev).
destruct(YcqW ie(snd lr)s x l h v Iip(proj2 ORp)Ae Ev)as(w & -> & Bw);exists w;split;[exact Ev|lia]. }
pose proof(YN _ _ C _ _(Yjv isW rb start _ _ _ _ A))as Cs.
destruct(entry_sepR isW alts inS stat rets prel prr rrel H s f args vs bd ls rt al Ial Hd Cs En Av(Fall f Si)Bds Iarg Pr Pq)as(Ab & Ob & Sb & Ib & Rb).
refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ HRall HRRall _ _ _[]_ q u Ab Ob Rb(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yjv _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(Yjv _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actR_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yi5 de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ykl cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(sep_storeR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst v Hd Ap K Op ORp Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actR_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->Ykl cell H dst 1.
Proof.
intros A D;destruct(sep_actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(sep_byteR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst Hd Ap Op ORp Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))D).
Qed.
 
Theorem sep_actR_wcall b0 e0 q(s:state 64 F)f args vs:act isW rb start b0 e0 q s ->YJ q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->YbkP cell H jp vs) /\(forall P,In P(prr f) ->Ybww P vs).
Proof.
intros A Here Av;destruct(sep_actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie q f args Ap Here)Av).
Qed.
End GlobalR.
End SeparatedR.
End QcsC.

Module QcsD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qzo Qcie QaJO QcsC.
Definition YbuL:renv:=[(strlit "pre_hdr_buf",96)].
Example modexp_check:chkR isWR ralts(fun g=>memb g rS)YbuL retsR prelR prrR rrelR[] [] ([],[]) [] [] (bodyof mR)=true /\
forallb(fcheckR isWR ralts(fun g=>memb g rS)YbuL retsR prelR prrR rrelR)rS=true /\root_keeps(bodyof mR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeJ5 f:memb f rS=true ->fcheckR isWR ralts(fun g=>memb g rS)YbuL retsR prelR prrR rrelR f=true.
Proof. intro M;pose proof(proj1(proj2 modexp_check))as A;rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
Section Apart7.
Variable cell:word 64.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Start:sepG cell H YbuL start.
Lemma YeJ6 q(u:state 64 F):reached(bodyof mR)start q u ->sepG cell H YbuL u.
Proof.
intros R g n p I L;assert(J:In(g,n)statT)by(destruct I as[<-|[]];right;right;left;reflexivity).
pose proof(proj2(proj2 modexp_check))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(Yam _ _(YFC _ _ J)_ _ _ _ C(K _ J)R))in L.
exact(Start g n p I L).
Qed.
Lemma YeJ7:sepH cell H[]start.
Proof. intros x c p[]. Qed.
Theorem Yfql b0 e0 q(s:state 64 F)f args vs:act isWR(bodyof mR)start b0 e0 q s ->YJ q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prelR f) ->YbkP cell H jp vs) /\(forall P,In P(prrR f) ->Ybww P vs).
Proof.
exact(sep_actR_wcall cell isWR ralts _ YbuL retsR prelR prrR rrelR H(bodyof mR)start[] [] ([],[])C Hd HS HAall(proj1 modexp_check)YeJ6 YeJ7(sepR_nil cell H start)(sok7 start)
YeJ5(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 q s f args vs).
Qed.
Ltac pvs Q:=cbv beta iota delta[pval fst snd]in Q;repeat(erewrite YbwC in Q by reflexivity);rewrite YbwD in Q;cbv beta iota delta[option_map fst snd]in Q;apply(f_equal(fun o=>match o with Some z=>z |None=>0%Z end))in Q;cbv beta iota in Q;rewrite<-Q in *.
 
Theorem YhCx b0 e0 q(s:state 64 F)args vq vr vu vm vv vn vun vvn:act isWR(bodyof mR)start b0 e0 q s ->YJ q(strlit "bn_divmnu")args ->
extra.OPT_MMAP(eval s)args=Some[vq;vr;vu;vm;vv;vn;vun;vvn] ->
exists m n,vm=ValWord m /\vn=ValWord n /\w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,vq=ValWord p ->Ykl cell H p(8*w2n m)) /\(forall p,vr=ValWord p ->Ykl cell H p(8*w2n n)) /\
(forall p,vun=ValWord p ->Ykl cell H p(8*w2n m+8)) /\(forall p,vvn=ValWord p ->Ykl cell H p(8*w2n n)).
Proof.
intros A Here Av;destruct(Yfql b0 e0 q s _ args _ A Here Av)as(Pr & Pq);rewrite prelR_divmnu in Pr;rewrite prrR_divmnu in Pq.
destruct(Pq _(or_introl eq_refl))as(pv & Pv & B).
destruct vm as[[m]| |],vn as[[n]| |];try(cbn in Pv;discriminate Pv).
pvs Pv.
destruct(Pq _(or_intror(or_introl eq_refl)))as(pv1 & Pv1 & B1);pvs Pv1.
destruct(Pq _(or_intror(or_intror(or_introl eq_refl))))as(pv2 & Pv2 & B2);pvs Pv2.
exists m,n;split;[reflexivity|split;[reflexivity|]];split;[lia|split;[lia|split;[lia|]]].
split;[|split;[|split]];intros p ->.
- destruct(Pr _(or_introl eq_refl)p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold Y4t,Ykl in *;lia.
- destruct(Pr _(or_intror(or_introl eq_refl))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold Y4t,Ykl in *;lia.
- destruct(Pr _(or_intror(or_intror(or_introl eq_refl)))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold Y4t,Ykl in *;lia.
- destruct(Pr _(or_intror(or_intror(or_intror(or_introl eq_refl))))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold Y4t,Ykl in *;lia.
Qed.
End Apart7.
End QcsD.

Module QdqU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU QB1 QC1 LinDom LinRel QCj Qab QaC QDe QaY Qrr QdP QaP QED Qwi QCP.
Local Opaque Yi guestAst evaluate.
Import QIO QaJO Qbgb Qcib Qcie QcsC.
 
Section SeparatedL.
Variable cell:word 64.
Lemma sep_asgR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->eval s e=Some val ->
sepR cell H(asgR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii OR E;unfold asgR;destruct(subpat y e)as[c|]eqn:Sp;[|exact(sep_decR_ok cell H env ie lr s y e val Hd O Ii OR E)].
pose proof(Yhd8 y e c Sp)as ->.
destruct(ent ie(snd lr)_)eqn:En;[|exact(sepR_keep cell H lr(neqv y)s _ OR(fun k K=>YgK s y val k(Yru y k K)))].
destruct(Ycca s _ _ _ E)as(w & c' & Ew & Ec & ->);cbn[eval]in Ew,Ec;injection Ec as <-.
destruct OR as(Om & Rk).
pose proof(YaAX ie(snd lr)s _ _ Ii Rk En(YV8 s _ _ _ _(Y75 s _)(Yagn s y w Ew)))as Le.
split.
- intros x L px I Lx;apply in_map_iff in I as([x0 L0] & Eq & I);injection Eq as <- <-;apply filter_In in I as(I & Nx);cbn[fst snd]in *.
apply negb_true_iff in Nx;assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Nx;discriminate Nx).
rewrite YgK in Lx by(intro Q;exact(Nxy(eq_sym Q))).
destruct(Om x0 L0 px I Lx)as(v & Ev & B);exists v;split;[exact(YdDE s y w c L0 v Ew ltac:(lia)Ev)|exact B].
- intros L I;apply in_map_iff in I as(L0 & <- & I);destruct(Rk L0 I)as(v & Ev & B).
exists v;split;[exact(YdDE s y w c L0 v Ew ltac:(lia)Ev)|exact B].
Qed.
Lemma sep_postL_ok {F} H env ie lr p(s t:state 64 F):H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->evaluate(p,s)=(None,t) ->sepR cell H(postL env ie p lr)t.
Proof.
intros Hd O Ii OR E;destruct p;try exact(sep_postR_ok cell H ie lr _ s t Ii OR E).
destruct v;[|exact(sep_postR_ok cell H ie lr _ s t Ii OR E)].
destruct(YIl _ _ _ _ E)as(val & Ev & ->);exact(sep_asgR_ok H env ie lr s _ _ val Hd O Ii OR Ev).
Qed.
 
Lemma Yg4s {F} H j b lr(s u:state 64 F)wj wj':sepR cell H lr s ->(forall k,keeps_local k b=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->
FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->w2n wj'<=w2n wj ->sepR cell H(cdkeep j b lr)u.
Proof.
intros(Om & Rk)K Ls Lu Le.
assert(T:forall L v,lkeep(fun k=>keeps_local k b || bool_decide(k=j))L=true ->(0<=?coefv j L)%Z=true ->leval s L=Some v ->
exists v',leval u L=Some v' /\(v'<=v)%Z).
{ intros L v Kp Cn Ev;apply Z.leb_le in Cn.
assert(Kk:forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k I N;unfold lkeep in Kp;rewrite forallb_forall in Kp;pose proof(Kp k I)as P;apply orb_true_iff in P as[P|P];
[exact(K k P)|apply bool_decide_spec in P;contradiction]. }
rewrite(YeE6 s u j wj wj' L v Kk Ls Lu Ev);eexists;split;[reflexivity|nia]. }
split.
- intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & P);repeat rewrite andb_true_iff in P;destruct P as((Px & PL) & Pc).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v & Ev & B);destruct(T L v PL Pc Ev)as(v' & Ev' & B');exists v';split;[exact Ev'|unfold Y4t in *;lia].
- intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & P);apply andb_true_iff in P as(PL & Pc).
destruct(Rk L I)as(v & Ev & B);destruct(T L v PL Pc Ev)as(v' & Ev' & B');exists v';split;[exact Ev'|lia].
Qed.
Lemma sep_lkeepW_same {F} H g b lr(s:state 64 F):sepR cell H lr s ->sepR cell H(lkeepW g b lr)s.
Proof.
intro OR;unfold lkeepW;destruct(cdpat g b)as[j|];[|exact(sepR_keep cell H lr _ s s OR(fun k _=>eq_refl))].
destruct(FLOOKUP(locals s)j)as[[[wj]| |]|]eqn:Lj.
- exact(Yg4s H j b lr s s wj wj OR(fun k _=>eq_refl)Lj Lj(N.le_refl _)).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
Qed.
Section ProvL2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Section ActL.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
scratchStart<=H /\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkL_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->
sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR cell H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[chkL]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+ exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ exact(sep_decR_ok cell H env ie lr s x e0 val Hd O Ii OR H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply YgK;exact(Yru x k K).
+ exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+ exact(YDD se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postL env ie p lr),(ck(fun k=>keeps_local k p)ix),(postSL ie(snd lr)p);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(Yabz cell H env _ s u O);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sep_postL_ok H env ie lr p s u Hd O Ii OR H0).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postSL_ok ie(snd lr)p s u Ii(proj2 OR)H0).
+ exact(sok_SP se s u So(YEb(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(Yam4 ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(Yr1 s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(Yam4 ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yr1 s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(lkeepW g p lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(Yabz cell H env _ s _ O);intros k K;reflexivity.
+ exact(sepR_same cell H _ s(dec_clock s)eq_refl(sep_gaddR_ok cell H J _ s true g w(Mono s Ii)(sep_lkeepW_same H g p lr s OR)H0 Pw)).
+ exact(Ya5z g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(lkeepW g p lr),(ck(fun k=>keeps_local k p)ix),J;
split;[cbn[chkL];rewrite(YaV8 _ 7 J Cl),!YaM1,lkeepW_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(Yabz cell H env _ s u O);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|unfold lkeepW;destruct(cdpat g p)as[j|]eqn:Cp;
[destruct(cd_step g p j s u w r Cp G Nz Ev Hr)as(wj & wj' & Lj & Lj' & Le);
exact(Yg4s H j p lr s u wj wj' OR(fun k K=>YeV k(p,dec_clock s)K r u Ev NE)Lj Lj' Le)
|apply(sepR_keep cell H lr _ s u OR);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)]
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|refine(Ya5w _ _ u Cl(YakG[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yr1 _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(Yabz cell H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(sepR_keep cell H lr _ s _ OR);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(Y6G se s _ key So);intros x N;rewrite YgK by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd |None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+ assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(Yabz cell H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YbTl ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(YbTG cell s u _ body ls rt w val Cs En Ar'(proj2(HA key sh _ q s At))Ev)as(pp & -> & Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-;unfold Ykl in *;lia.
+ assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)
by(intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep cell H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>Yru key k K(eq_sym Q))))as(Om' & Rk').
destruct OR as(Om & Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
pose proof En as En0;destruct En0 as(vs & Av & _);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
* apply(sepRm_app cell);[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as <-.
destruct(YarO ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv & -> & l0 & h0 & El & _ & Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>
destruct(YbTG cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(proj2(HA key sh _ q s At))Ev)as(pp & -> & Bd)end.
intros x L px[Eq|[]];injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-.
exists l0;split;[rewrite(YaWF s _ La(fun k I=>Kk k(fun Q=>Yb3E key La k M I(eq_sym Q))));exact El|unfold Y4t,Ykl in *;lia].
* apply Ya8Q;[|exact Rk'].
refine(Yc7s ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w & pv & -> & Pv & B);exists w,pv;split;[apply Yni|split;assumption].
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
* lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w & -> & Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(YaWm key(lo,hi)ie _ w Ii' Bw).
* apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(YDD se _ key sh val So' Hs)end.
Qed.
Theorem sep_chkL_sound se env lr ix ie q(u:state 64 F):chkL isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR cell H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR cell H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' & env' & lr' & ix' & ie' & A' & O' & OR' & Oi' & Ii' & S');exact(sep_chkL_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActL.
Lemma sep_storeL_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->Yi5 de=None ->
sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ykl cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om & Rk)Oi Ii Og So D V;cbn[chkL]in A;rewrite K in A;destruct(vsz se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydeg se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(YaRG cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Yc8W cell isW(fun _ _=>None)alts inS stat[]H env ie s de(8*n)dst Hd O Og Ii(Yr1 s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);unfold Y4t,Ykl in *;lia.
Qed.
End ProvL2.

End SeparatedL.
End QdqU.

Module QcYc.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcr Qh7 Qbw QJ Qac QbU Qa3 Ql1 SiteEm QN QT.

Open Scope N_scope.

Import QIG QaJO QDh.
Local Opaque Yi evaluate.
Definition YepE {F}(en:state 64 F)(a:word 64)(H:N):Prop:=
forall de dv s dst v,
lreach YVz en(panLang.Store de dv)s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->
Ykl a H dst(8*LENGTH(flatten v)).

Theorem YfRw {F}(en t:state 64 F)a r H:
code en=Yi ->H<dimword 64 ->YepE en a H ->
evaluate(YVz,en)=(r,t) ->memory t a=memory en a.
Proof.
intros Code Hd Bound Run.
destruct ProofBatch0072.QIG.bn_division_sites_checked as(Root & NoBytes & Checked).
destruct dvC_ok as(_ & Closed & Stores).
assert(Scope:forall p(s:state 64 F),reached YVz en p s ->
lreach YVz en p s \/exists g,In g dvC /\In p(subs(bodyof g))).
{ intros p s R;exact(YaDn YVz en dvC Code
(fun f I=>YqT f dvC(proj1(forallb_forall _ _)Root f I))
(fun g f Ig I=>YqT f dvC(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)Closed g Ig)f I))p s R). }
assert(Layout:YeI YVz en a).
{ split.
- intros de dv s dst v R D V.
destruct(Scope _ _ R)as[L|(g & G & I)].
+ destruct(Bound _ _ _ _ _ L D V)as(Fit & [Low|High]);[apply YWe;exact Low|apply YaaM;lia].
+ exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N.
- intros de dv s dst R D;exfalso.
destruct(Scope _ _ R)as[L|(g & G & I)].
+ pose proof(proj1(forallb_forall _ _)NoBytes _(lreach_sub _ _ _ _ L))as N;discriminate N.
+ pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N. }
exact(YgH YVz en a Code Layout(YVz,en)
(reached_root _ _)Checked r t Run).
Qed.
End QcYc.

Module QcYd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU QB1 QC1 LinDom LinRel QCj Qab QaC QDe QaY Qrr QdP QaP QED Qwi QCP.
Import QIO Qcr QIG QI3 QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QcXW Qcie QcsC QdqU QaJO QcYc.
Theorem YfRz {F}(a:word 64)(en:state 64 F)(H:N)q r m n un vn:code en=Yi ->H<dimword 64 ->
FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->
FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->Ykl a H p(8*w2n m)) ->(forall p,r=ValWord p ->Ykl a H p(8*w2n n)) ->
(forall p,un=ValWord p ->Ykl a H p(8*w2n m+8)) ->(forall p,vn=ValWord p ->Ykl a H p(8*w2n n)) ->
YepE en a H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck & Na & No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach YVz en(DecCall y sh(strlit "alloc")args tl)s0 ->
scratchStart<=H /\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n a+8<=w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold YepY in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach YVz en p s0 ->sepG a H[]s0)by(intros p s0 _ g c p0[]).
assert(OR:sepR a H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as <- <-.
+ rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);unfold Ykl in *;unfold Y4t;exists(8*Z.of_N(w2n m))%Z;split;[exact(Yadp en 8(lx vm)_(Yagn en vm m Lm))|lia].
+ rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);unfold Ykl in *;unfold Y4t;exists(8*Z.of_N(w2n n))%Z;split;[exact(Yadp en 8(lx vn')_(Yagn en vn' n Ln))|lia].
+ rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);unfold Ykl in *;unfold Y4t;exists(8+8*Z.of_N(w2n m))%Z;split;
[exact(Yaj3 en(lconst 8)(lscale 8(lx vm))_ _(Y75 en 8)(Yadp en 8(lx vm)_(Yagn en vm m Lm)))|lia].
+ rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);unfold Ykl in *;unfold Y4t;exists(8*Z.of_N(w2n n))%Z;split;[exact(Yadp en 8(lx vn')_(Yagn en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+ exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(YV8 en(lx vn')(lx vm)_ _(Yagn en vn' n Ln)(Yagn en vm m Lm))|lia].
+ exists(1-Z.of_N(w2n n))%Z;split;[exact(YV8 en(lconst 1)(lx vn')_ _(Y75 en 1)(Yagn en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(sep_chkL_sound a(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H YVz en C Hd HA HG
(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I))
[] []dv_lr[]dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)
as(se & env & lr & ix & ie & A & O & ORs & Oi & Is & So).
assert(K:Yi5 de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[YepZ]in X;destruct(Yi5 de);[discriminate X|reflexivity]. }
exact(sep_storeL_site a(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
Theorem YixU {F} a(s:state 64 F)args body ls rt q r u m v n un vn(H:N):
code s=Yi ->H<dimword 64 ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->Ykl a H p(8*w2n m)) ->(forall p,r=ValWord p ->Ykl a H p(8*w2n n)) ->
(forall p,un=ValWord p ->Ykl a H p(8*w2n m+8)) ->(forall p,vn=ValWord p ->Ykl a H p(8*w2n n)) ->
forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs & Args & Look & _)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as <-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s))in Run.
assert(Ce:code en=Yi)by exact Code.
assert(Bd:YepE en a H).
{ apply(YfRz a en H q r m n un vn Ce Ha);try reflexivity;assumption. }
exact(YfRw en t a res H Ce Ha Bd Run).
Qed.
End QcYd.

Module QbOk.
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
Import Qwc Qcie QaJO QcsC QcsD Q4s QapV Qcid QcYd.
Local Opaque Yi.
Local Lemma YeZo {F} (a:word 64)(s:state 64 F)args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
YbkP a scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
Ykl a scratchStart dst(w2n len).
Proof.
intros Map D L EvalD EvalL Room.
pose proof(ProofBatch0072.Qwc.evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(ProofBatch0072.Qwc.evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YbwC vs j 1%Z[]len AtL),YbwD in PV.
cbn[option_map]in PV;injection PV as <-.
change(Y4t a scratchStart dst(0+(1*Z.of_N(w2n len)+0))%Z)in Fit.
apply Yg7h;rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma YjJh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YbkP a scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
YnE a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0072.Qwc.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0072.Qwc.memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydi s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0072.Qwc.memcpy_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter ProofBatch0072.Qwc.memcpy_decl eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(YeZo a s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold Ykl in Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(Yb3B(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof ProofBatch0072.Qwc.Yql;lia)ltac:(pose proof ProofBatch0072.Qwc.Yql;lia)ltac:(lia)).
Qed.

Local Lemma YjJn {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YbkP a scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
YnE a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0072.Qwc.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0072.Qwc.memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydi s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0072.Qwc.memzero_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter ProofBatch0072.Qwc.memzero_decl eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(YeZo a s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold Ykl in Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
refine(Ya6l(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof ProofBatch0072.Qwc.Yql;lia.
- pose proof ProofBatch0072.Qwc.Yql;lia.
- lia.
Qed.

Local Lemma YjJe {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YbkP a scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
YnE a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0072.Qwc.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0072.Qwc.buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter ProofBatch0072.Qwc.buffer_decl eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter ProofBatch0072.Qwc.buffer_decl eq_refl eq_refl)
as(n & _ & EvalL & Size).
apply(YEA s _ _ _ ls rt a Code Enter).
exact(YfxG s _ _ ls rt a Code Enter size out dst n eq_refl eq_refl EvalL EvalD
(YeZo a s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)).
Qed.
Import Qah9 QaJN Qbw QDh Q42 Ql5.
Theorem YbuK {F}(caller:state 64 F)args ls rt ev c:
code caller=Yi ->
QJ.entry_call caller mR args(bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof mR)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
sepG c scratchStart YbuL en ->
YnE c caller(bodyof mR)ls.
Proof.
intros C Entry Ev Fr Below en HAall Statics res last RunAll Flow.
pose proof ProofBatch0072.Qwc.modular_portable as Port.
pose proof ProofBatch0072.Qwc.Yql as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
refine(YaFb isWR(bodyof mR)en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(YaC2 _ _ _ _ _ _ C Port Entry)_ _ res last RunAll _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yi5 de)as[k|]eqn:K end.
* exact(YaQl caller s mR args(bodyof mR)ls rt _ _ k dst v ev c C Port Entry Ev
(Yjv _ _ _ _ _ _ _ A)Fr Out K D V).
* destruct(sep_actR_store c isWR ralts _ YbuL retsR prelR prrR rrelR scratchStart(bodyof mR)en[] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check)
(YeJ6 c scratchStart en Ce Statics)(YeJ7 c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)
YeJ5(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 _ _ s dst v A K D V)as(Fit & [Under|Over]);
[apply YWe;exact Under|apply YaaM;lia].
+ intros dst D E;destruct(sep_actR_byte c isWR ralts _ YbuL retsR prelR prrR rrelR scratchStart(bodyof mR)en[] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check)
(YeJ6 c scratchStart en Ce Statics)(YeJ7 c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)
YeJ5(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 _ _ s dst A D)as(_ & [Under|Over]);
[subst c;pose proof(YaMF dst);lia|exact(YbDn c dst Over E)].
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ en C _ _ AtSite)as Cs.
pose proof(YRu isWR(Qhn.bodyof mR)en rS
ProofBatch0072.Qwc.modular_helpers b be p s f actual C ProofBatch0072.Qwc.modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(Yfql c scratchStart en Ce Hd(N.le_refl _)HAall Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold ProofBatch0072.Qwc.modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(Yani s out f actual bd als art r Cs Heap Enter Run c).
+ apply YqT in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(YBm caller mR args _ ls rt ev C Port Entry Ev
_ _ AtSite)as Current.
apply(YEA s _ _ _ als art c Cs Enter).
exact(YbDV s actual bd als art ev c Cs Current Enter Fr Out).
* exact(YjJe s actual vs bd als art c Cs Enter Operands
(Relative _(or_introl eq_refl))).
* exact(YjJh s actual vs bd als art c Cs Enter Operands
(Relative _(or_introl eq_refl))).
* exact(YjJn s actual vs bd als art c Cs Enter Operands
(Relative _(or_introl eq_refl))).
*
pose proof(ProofBatch0072.Qwc.entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ ProofBatch0072.Qwc.division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(YhCx c scratchStart en Ce Hd(N.le_refl _)HAall Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
intros rr t Run _;exact(YixU c s actual bd als art q r u mw v nw un vn scratchStart Cs Hd Enter Operands
Order Pos Limit Q R Un Vn rr t Run).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbOk.

Module QbjG.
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
Import QT QN Qad Qae QbY QaB QQ.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import QFQ.
Import QR6 Qac.
Import QoM.
Import Q6C QacC Qef.
Open Scope N_scope.
Import Qblo Qpj Qaf Qci Qag QLM Qb9l QBh QjN Qbu QY.
Definition header_key:=strlit "pre_hdr_buf".
Local Example header_kept:keeps_key header_key(sallow header_key)YC8=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YiDW {F}(s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(Yh guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->
exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\Yo t hp /\
w2n hdr+96<=w2n hp<=w2n Yy.
Proof.
intros M A Run;destruct Yeru as(Checked & Good).
destruct(YeLU _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u & last & Path & At & _ & Tail).
destruct(Yjy _ _ _ _ _ Path _ _ Tail)as(z & Same & Exit);rewrite Run in Same;injection Same as <-.
destruct(YfW _ _ _ _ _ Path)as(c & Prefix & SameGlobals).
destruct(YdFL Yye YHz _[]Good s c None M A(fun k I=>False_rect _ I)Prefix Logic.I)
as(key & fp & sp & (H & _) & Base & Limit & _ & _ & _ & Al & _).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YaB(Yk2 Yd2 32)_ u last ret eq_refl Tail)as(b & Key & Rest).
destruct(Yr6 u b Yd2 32 key C H Limit eq_refl Key)as(Grow & High & _ & G).
set(next:=Yaa key(n2w 32))in *.
destruct(YaB(Yk2(strlit "pre_hdr_buf")96)_ b last ret eq_refl Rest)as(y & Header & End).
assert(P:Yo b next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Yr6 b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' & High' & _ & G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
exists next,(Yaa next(n2w 96));split;[|split].
- change(FLOOKUP(globals(Yl t))header_key=Some(ValWord next));rewrite Exit;change(FLOOKUP(globals y)header_key=Some(ValWord next));unfold header_key;rewrite G',FLOOKUP_UPDATE;reflexivity.
- change(Yo(Yl t)(Yaa next(n2w 96)));rewrite Exit;change(Yo y(Yaa next(n2w 96)));unfold Yo;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- lia.
Qed.
Lemma Ydua {F}(s t:state 64 F):
mapped s ->Y7 s ->evaluate(YO7,s)=(None,t) ->
exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\Yo t hp /\w2n hdr+96<=w2n hp<=w2n Yy.
Proof.
intros M A Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & z & Args & Look & Ev & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "evm_init")=Some([],(Yh guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(YiDW(set_locals ls(dec_clock s))z v M A Ev).
Qed.
Theorem YiDT {F}(s t u:state 64 F)p:
mapped s ->Y7 s ->evaluate(YO7,s)=(None,t) ->
reached YC8 t p u ->YaFm p=true ->
exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\YaG(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(Ydua s t M A Run)as(key & hp & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;split.
- rewrite(proj2(Yam _ _(YFC header_key 96(or_intror(or_intror(or_introl eq_refl))))_ _ _ _ Ct header_kept At));exact K.
- refine(Ym0 YC8 t(w2n key+96)Ct _ YaFm(proj2 block_key_marks)Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(YaT _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma YhLv {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site YaFm YZF a && arena_check Yye a)xs=true ->
mapped e ->Y7 e ->YaFm p=true ->reached(YOi xs)e p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaG(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YcgB YO7 YC8 e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
exact(YiDT e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YcgB a(YOi rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
exact(IH mid Rest(YP _ _ _ _ Run M)(YvL Yye YHz _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem YhLg {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YaFm p=true ->reached QG.entry_call start p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaG(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf2(YOi Y5M))en p u)in Tail.
destruct(YcgB Yf2 _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
exact(YhLv Y5M mid u p ltac:(vm_compute;reflexivity)(YP _ _ _ _ Mem M)(Yyi en mid M Base Mem)Mark Rest).
Qed.
End QbjG.

Module QcFP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.

Import QcYa QbGu QaSv Qpj Qnp QiM Qau QoM QBu QbY Qan Qmv QaB Qe7 Qgt Qci QLM Qd5 Qbu.
Local Opaque guestAst Yi evaluate.
Import QbjG Qblo QaS.
Theorem Ygbd input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Yec st ->
exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
exists hdr,FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n bs.
Proof.
intros D Site;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root _ _ last v(reached_root _ _)Run)
as(u & stop & Path & At & _ & Whole).
pose proof(Yn _ _ _ _ _ _ E At)as Creation.
assert(AllocAt:reached QG.entry_call start(Yk2(strlit "bs")80)u).
{ eapply reached_child;[exact Creation|apply seq_left_run]. }
destruct(YhLg start u(Yk2(strlit "bs")80)M(Yad _ _ _ D)eq_refl AllocAt)
as(hdr & Header & bs & Ptr & Low & High).
pose proof(YN _ _(proj1 M)_ _ Creation)as Cu.
destruct(YaB(Yk2(strlit "bs")80)YAa u stop v eq_refl Whole)
as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_ & _ & _ & Gl).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(Yao _ _(proj1 Qmv.block_pointer_after_init)
(YAa,mid)Cm ltac:(vm_compute;reflexivity)_ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exists hdr;split;[|exact Low].
assert(Member:List.In(header_key,96)statT)by(right;right;left;reflexivity).
assert(Checked:root_keeps YMT=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(Yao _ _(YFC _ _ Member)(YMT,u)Cu
(Checked(header_key,96)Member)_ _ Whole).
exact Header.
Qed.
End QcFP.

Module Qb9T.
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
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaE QdN Qcj QD4 QcK QbA QZ.
Import Qac QoB.
Import Qlo Qaa Qag Qab QQ Qaj Qbga Qcf Qeg QaG QkT.

Import Qbt2 Q7H QaL QhN Qnp QtL QaV Qao Qhn QGS QaS Qaf Qad Qcr.

Local Opaque evaluate Yi.
Definition YkbW {F}(head:state 64 F)(floor a:word 64):Prop:=
forall site s args ls rt p f actual als art,
reached(Yh guestFn_frame_start)head site s ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call s(strlit "run_precompile")args YgL ls rt ->
let en:=set_locals ls(dec_clock s)in
reached YgL en p en ->YJ p f actual ->
Yoh f=true ->
QJ.entry_call en f actual(Qhn.bodyof f)als art ->
let entry:=set_locals als(dec_clock en)in
code entry=Yi ->Yx entry=Yx head ->
(forall z y sh xs tail,
reached(Qhn.bodyof f)entry(DecCall y sh(strlit "alloc")xs tail)z ->
exists hp,Yo z hp /\ w2n floor<=w2n hp<=scratchStart) ->
YnE a en(Qhn.bodyof f)als.

Lemma Yc17 {F}(head:state 64 F)floor a:
code head=Yi ->YaG(w2n floor)(globals head) ->
YkbW head floor a -> Ybwc head a.
Proof.
intros C Init Keep site s args ls rt r t Reach Here Call Same Run Flow.
pose proof(YN _ _ C _ _ Reach)as Code.
set(en:=set_locals ls(dec_clock s))in *.
refine(Ybd5 en t r(Yij a(memory s a))Code _ Run Flow _);[|reflexivity].
intros p z f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(Yc16 en z p f actual Code At Called Name)as Origin;subst z.
pose proof(Qcr.entry_body en f actual bd als art Code Enter)as ->.
refine(Keep site s args ls rt p f actual als art Reach Here Call At Called Name Enter Code Same _).
intros z y sh xs tail Visit.
refine(Ycxp(set_locals als(dec_clock en))z f _ y sh xs tail Name Code _ Visit).
change(YaG(w2n floor)(globals s)).
assert(G:globals s=globals head)by exact(f_equal snd Same);rewrite G.
exact Init.
Qed.
End Qb9T.

Module Qbws.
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
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaE QdN Qcj QD4 QcK QbA QZ.
Import Qac QoB.
Import Qlo Qaa Qag Qab QQ Qaj Qbga Qcf Qeg QaG QkT.

Import Qbt2 Q7H QaL QhN Qnp QtL QaV Qao Qhn QGS QaS Qaf Qad Qcr.


Import Qbdo Qan Qh7 QGH QbCY QHJ.
Local Opaque evaluate.
Import Qpj Qah.
Import QaSv.

Import Qcia Qbk Qba Qmv QaU.
Import Qa6T Qa6U QY0 QbU.
Import QbJN.
Import QbOd Qbw QxL Qx4.
Import QbOe QbOf.
Import QbXF QbOg.
Import QbOh Qb26 QpA.
Import Qb27 QbOi QHp.
Import QbOj QbXG QbGq.
Import QbOk QDm QcFP QbjG QaJO QcsD.
Import Qb9T.

Local Lemma remaining_cases name: List.In name Ybbf ->
name=Ybgx \/ List.In name Ya2t \/ name=YWh \/ name=YU3 \/ name=pR \/ name=mR.
Proof.
unfold Ybbf,Ybgx,Ya2t,YWh,YU3,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.

 
Theorem YeAJ input ctxt s0 k f s head child bs hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start(Yh f)s ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached(Yh f)s(Yh guestFn_frame_start)head ->
YD head child -> YG child ->
FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->
Yo head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->Ybwc head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Name Ptr High Above Bound.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct Qa6T.quiet_after_init as(Closed & Init & Static & Delegate & K).
assert(Bad:Ye0 Yd6 Qa6T.Ybr4 Qa6T.YbnX(Yh f)=false)
by(destruct Kind as[->| ->];assumption).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & Q & InitAt & Path).
pose proof(Yc9 Yd6 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ygbe input ctxt s0 k st D InitAt)as(base & Bs & Front & Rooms).
pose proof(YN _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as <-.
assert(HeadRooms:YFO head(w2n a)).
{ refine(YbtH _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(Yc17 head hp a(YN _ _ C _ _ Root)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YD entry child)by(unfold YD;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:YFO handler(w2n a))by(unfold YFO;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply Yn;[exact Site|];eapply Yn;[exact Reach|].
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit
(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YKP p=true).
{ destruct p;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(Ybgf input ctxt s0 k p entry D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qhn.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybwa entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yh guestFn_frame_start)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(Ybi7 input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(YbtI head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:YCV entry h x pad)by(unfold YCV;rewrite G;exact RG).
assert(B:Qhn.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybv9 entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:YeI(Qhn.bodyof b2R)handler a).
{ refine(Ybn5 entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Ybnh name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YF<=w2n a)by lia.
destruct(YfPS input ctxt s0 k st _ head D InitAt ToHead)as(ws & digitBase & Ws & Bs' & Fit).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead))in Bs'.
rewrite Bs in Bs';injection Bs' as <-.
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,
reached(Qhn.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->
exists ptr,Yo z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YbtD YaWA kzg_in entry actual als art child a(proj1 kzg_check)YbtC M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yboc entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Ybvx entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(Ya5h input ctxt s0 k p entry D Caller Mark)as(_ & Layout).
exact(Ybxh entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YbvL entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(Ya5d input ctxt s0 k p entry D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry)
(call_child p entry _ actual _ als art Called Enter))VisitZ).
- destruct(Ygbd input ctxt s0 k st D InitAt)as(headerBase & Bs' & hdr & Header & Limit).
rewrite Bs in Bs';injection Bs' as <-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yam _ _(YFC _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YbuK entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold Ykl;lia. }
assert(Full:YeI(Qhn.bodyof name)handler a).
{ refine(Ybph entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qbws.

Module QdqV.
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
Import Qb9R QcFO QyH.
Import QcX7 QcX8 Qan Qbga Qel.
Theorem Yjap input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybm s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->
Yee s bs pl rows n bo arr tx log builder rootmsg fence first ->YcZ s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
YlW s ->
w2n YF<=w2n bs ->
exists head child cr,
reached Ybm s(Yh guestFn_frame_start)head /\
YG child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
Yee head bs pl rows n bo arr tx log builder rootmsg fence first /\
Yg2 head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b /\
((forall hp,Yo head hp ->w2n hp<=scratchStart ->
forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->Ybwc head addr) ->
Yav6 t bs pl rows n bo arr tx log builder rootmsg fence first).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run Q Floor.
destruct(Yjar input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b
D Site Ev Arenas Ar Geo Ix G Run Q)
as(head & last & out & child & cr & R & Fr & Sep & Low & Gap & Ih & Live & Quiet & Body & End & St & Finish).
exists head,child,cr;split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact Ih|split;[exact Live|]]]]]].
intro Calls;apply Finish.
pose proof(Yn _ _ _ _ _ _ Site R)as At.
apply(Yljq input ctxt s0 k head last out bs pl rows n bo arr tx log builder rootmsg fence first
D At Ih Floor Body).
intros hp Ptr Roof addr Above Below.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(proj1 Live)as(Active & Cur & Empty & _).
refine(Yb7w head last child cr out addr(path_mapped _ _ _ _ M At)
Empty Active Cur Fr Gap _ Quiet(Calls hp Ptr Roof addr Above Below)Body).
destruct Fr as(Base & Fit & _);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst addr;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst addr;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdqV.

Module QcYe.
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
Import Qb9R QcFO QyH.
Import QcX7 QcX8 Qan Qbga Qel.
Import Qbws QdqV.

 
Theorem Yjaq input ctxt s0 k f caller s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(Yh f)caller ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached(Yh f)caller Ybm s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->
Yee s bs pl rows n bo arr tx log builder rootmsg fence first ->YcZ s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
YlW s ->
w2n YF<=w2n bs ->
Yav6 t bs pl rows n bo arr tx log builder rootmsg fence first.
Proof.
intros D start Site Kind Into Ev Arenas Ar Geo Ix G Run Q Floor.
destruct(Yjap input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b
D(Yn _ _ _ _ _ _ Site Into)Ev Arenas Ar Geo Ix G Run Q Floor)
as(head & child & cr & R & Fr & Low & Gap & Ih & Live & Finish).
apply Finish;intros hp Ptr High addr Above Below.
destruct Live as((Active & _) & Tables & _).
destruct Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Name & _).
exact(YeAJ input ctxt s0 k f caller head child bs hp addr D Site Kind
(Yn _ _ _ _ _ _ Into R)Active Fr Name Ptr High Above Below).
Qed.
End QcYe.

Module QcFQ.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import QgW Qcj QcgY QazE QtZ QbA Qap QVu QsA.
Lemma ordered_region_links {F}(s t:state 64 F)child msg(fence first:word 64):
YG child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
(forall a,w2n child<=w2n a ->memory t a=memory s a) ->
(forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->
Ybf s child msg ->Ybf t child msg.
Proof.
intros(Hi & Fit & Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->Y8(memory t)child i=Y8(memory s)child i).
{ intros i Small;unfold Y8;f_equal;apply Above;rewrite Yq by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Small;unfold Y8;f_equal;apply Below;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Ybf in *;rewrite !C,!B by lia;exact Links.
Qed.
Import QV8 QcsA Qatj Qb24.
Theorem YksI {scope:prog 64} input ctxt s0 k sys en ex ef target value child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YG child ->Ybf ex child msg ->YeH ex floor child a b ->w2n bs<=w2n(Yv a) ->w2n bs<=w2n(Yv b) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->exists next,YeH ef next child a b.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Fr Links Rows LA LB Run.
set(buf:=YE bs).
pose proof(Yn _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables & C & A & Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yajz _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Rm:Yak mark bs pl rows n bo arr tx log builder msg fence first)by(eapply Ycd;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
pose proof(Y0A mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YiI ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
pose proof(YeMK input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr & Cr & Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi & Fit)|(H & _)];[left;auto|right;exact H]. }
assert(Sm:FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(Yl mark))(strlit "scratch_ptr")=Some(ValWord sp));now rewrite Entry).
pose proof(Ym7 ex mark _ _(f_equal(@memory _ _)Entry)Links)as Lm.
destruct(YgLY input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(Yn _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Sm Cap Fr Lm(Yh5 ex mark _ _ _ _ Entry Rows)LA LB Floor U P Time Tail)as(hr & RowR).
pose proof Rr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & Fence & Msg & First & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YWr start lookup next M(Yad _ _ _ D)Root Hn)as An.
destruct(YmH input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof Tables as(h0 & o & f & w & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Rk:Yak lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(YTM result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
assert(Lr:Ybf result child msg).
{ apply(ordered_region_links mark result child msg fence first Fr Fence Msg);[| |exact Lm].
- intros cell Bound;apply(YeWd input ctxt s0 k sys en mark after result target rv cell sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(Yn _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Sm ltac:(lia)ltac:(pose proof(proj1 Fr);lia)U P Time Tail).
- intros cell Lo End;exact(YeWc input ctxt s0 k sys en mark after result target rv cell lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(Yn _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Lo End Floor U P Time Tail). }
destruct(YDx result bs pl rows n bo arr tx log builder msg fence first child hr a b Rr RowR(proj1 Lr)(proj2 Lr))as(h' & H' & _ & _ & Reb).
assert(Eq:hp=h')by(unfold Yo in H,H';rewrite H in H';now injection H');subst h'.
assert(Above:forall cell,scratchStart<=w2n cell ->memory lookup cell=memory result cell)by(intros cell High;exact(Ybhd input ctxt s0 k _ ex result lookup cell D(Yn _ _ _ _ _ _ Sys Site)Matched High)).
pose proof(YcLj result lookup hp child a b Reb Fr Dom Byte Old Above)as RowsK.
assert(Lk:Ybf lookup child msg).
{ apply(ordered_region_links result lookup child msg fence first Fr Fence Msg);[| |exact Lr];intros;[apply Above;pose proof(proj1 Fr);lia|apply Old;lia]. }
destruct(YdT7 lookup codefin bs pl rows n bo arr tx log builder msg fence first cv hp child a b(path_mapped _ _ _ _ M Root)Rk Buf(proj1 Order)(proj2 Order)Fr RowsK Lk Code)as(stop & RowsF).
exists stop;exact(Yh5 codefin ef _ _ _ _ Exit RowsF).
Qed.
End QcFQ.

Module QcsE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import Qbf Q39 QfY QacX QaG.
Import Qawm QaA.
Theorem YdUa {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a.
Proof.
intros buf R Tables Lo Floor M Buf Run a Low End.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YTM s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yo;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around);
assert(Rentry:R entry)by(eapply(Ycd en entry);[reflexivity|exact Re]);
pose proof(Yatw entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycd z u);[unfold u;reflexivity|exact Rz]).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
rewrite Mem,(YcD0 u mid bs pl rows n bo arr tx log builder msg fence first code_row "k" buf Ru Member Mu Key Write fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))ltac:(unfold YA;lia)).
change(memory z a=memory s a);rewrite(Around a ltac:(right;lia));exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End QcsE.

Module Qcif.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import QcsE.
Import QV8 Qb24.
Theorem YgLN {scope:prog 64} input ctxt s0 k sys en ex ef target value addr lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
w2n fence<=w2n addr ->w2n addr+8<=w2n first ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Low End Run.
set(buf:=YE bs).
pose proof(Yn _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables & C & A & Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yajz _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Rm:Yak mark bs pl rows n bo arr tx log builder msg fence first)by(eapply Ycd;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
pose proof(Y0A mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YiI ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
pose proof(YeMK input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr & Cr & Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi & Fit)|(H & _)];[left;auto|right;exact H]. }
pose proof(YeWc input ctxt s0 k sys en mark after result target rv addr lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(Yn _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Low End Floor U P Time Tail)as Hr.
pose proof Rr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & Fence & Msg & First & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
assert(Hk:memory lookup addr=memory result addr)by(apply Old;lia).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YWr start lookup next M(Yad _ _ _ D)Root Hn)as An.
destruct(YmH input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof Tables as(h & o & f & w & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Rk:Yak lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(YTM result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(YdUa lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code addr Low End)as Hf.
change(memory(Yl ef)addr=memory(Yl ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End Qcif.

Module QbCZ.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import QV8 Qatj.
Theorem YaYD {scope:prog 64} input ctxt s0 k sys en ex ef target value addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap High Run.
set(buf:=YE bs).
pose proof(Yn _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables & C & A & Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yajz _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Rm:Yak mark bs pl rows n bo arr tx log builder msg fence first)by(eapply Ycd;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
pose proof(Y0A mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YiI ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
pose proof(YeMK input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr & Cr & Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi & Fit)|(H & _)];[left;auto|right;exact H]. }
assert(Sm:FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(Yl mark))(strlit "scratch_ptr")=Some(ValWord sp));now rewrite Entry).
pose proof(YeWd input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(Yn _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Sm Cap High U P Time Tail)as Hr.
pose proof(Ybhd input ctxt s0 k _ ex result lookup addr D(Yn _ _ _ _ _ _ Sys Site)Matched High)as Hk.
pose proof Rr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & Fence & Msg & First & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YWr start lookup next M(Yad _ _ _ D)Root Hn)as An.
destruct(YmH input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof Tables as(h & o & f & w & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Rk:Yak lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(YTM result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(Ya8Z lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code addr High)as Hf.
change(memory(Yl ef)addr=memory(Yl ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End QbCZ.

Module QcFR.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import Qet QbQ QdX Qap QmT.
Import QbA Qcj.
Import QV8 QbCZ Qcif.
Theorem YgLR {scope:prog 64} input ctxt s0 k sys en ex ef target value(ev:word 64)child sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->w2n ev<=w2n child ->YG child ->Ybf ex child msg ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ybf ef child msg.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Below(Hi & Roof & Al)Links Run.
pose proof Ix as((hp & old & fresh & warm & H & A & Lim & Bs & Tx & Fence & Msg & First & _) & _).
assert(High:forall i,i<280 ->Y8(memory ef)child i=Y8(memory ex)child i).
{ intros i Small;unfold Y8;f_equal.
apply(YaYD input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite Yq by(change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Low:forall i,i+8<=176 ->Y8(memory ef)msg i=Y8(memory ex)msg i).
{ intros i Small;unfold Y8;f_equal.
apply(YgLN input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run].
all:rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Ybf in *;rewrite !High,!Low by lia;exact Links.
Qed.
End QcFR.

Module Qa04.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import Qet QbQ QdX Qap QmT.
Example ext_keeps_frame_pointer:keeps_key YVV YaB9(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Import QV8 QbCZ.
Theorem Ybi5 {scope:prog 64} input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
Yge ex ev ->YG ev ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->(forall i,i<280 ->Yj ef ev i=Yj ex ev i) /\(Yab ex ev ->Yab ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Stack Fr Run.
destruct Stack as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Below).
destruct Fr as(High & End & Al).
assert(Cells:forall i,i<280 ->Yj ef ev i=Yj ex ev i).
{ intros i Small;unfold Yj.
apply(YaYD input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite Yq by(change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Cells|apply Yio].
- assert(Code:code start=Yi)by exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
exact(Yaze _ ex ef _(YN _ _(YN _ _(YN _ _ Code _ _ Sys)_ _ Active)_ _ Sub)ext_keeps_frame_pointer Run).
- intros i Off;apply Cells;destruct Off as[->|[->| ->]];lia.
Qed.
End Qa04.

Module QcFS.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import Qet QbQ QdX Qap QmT.
Import QbSe QbW1 QTI Qcf Qkw.
Import QV8 Qa04.
Theorem YksL {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
Y7 ex ->Ya0 ex ev rec ->child_arena ex rec ->YG ev ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Y7 ef /\Ya0 ef ev rec /\child_arena ef rec /\(Yab ex ev ->Yab ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Arenas Stack Child Fr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)Active)Sub)as Me.
destruct(Ybi5 input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode(proj2(proj2(proj2 Stack)))Fr Run)as(Fields & Buffer).
destruct(YfWi ex ef ev rec value Me Stack Child Fields Run)as(St & Ch).
split;[|exact(conj St(conj Ch Buffer))].
destruct(YbsW input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active Sub)U P Time Floor Ix Order Key Mode Run)as((next & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _) & _).
destruct Arenas as(hp & fp & top & (Hp & Fp & Sp) & (_ & _ & A & B & C & _ & Af & As_)).
exists next,fp,top;split.
- split;[exact H|split;[|exact(YcmA ex ef top value Me Sp Run)]].
change(FLOOKUP(globals ef)YVV=Some(ValWord fp));rewrite(Yaze _ ex ef _(proj1 Me)ext_keeps_frame_pointer Run);exact Fp.
- assert(Low:sourceBase<=w2n YF)by(vm_compute;discriminate).
unfold YbK;change(w2n Yy)with scratchStart in Lim;repeat split;assumption || lia.
Qed.
End QcFS.

Module QcFT.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import Qet QbQ QdX Qap QmT.
Import QbSe QbW1 QTI Qcf Qkw.
Import Qpd Qkl QdN QgW.
Import QV8 QcFR QcFS.
Theorem YksN {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
YG ev ->YG root ->w2n ev<=w2n root ->
YfD ex ev rec root bs pl rows n bo arr tx log builder msg fence first ->
(forall hp a b,YeH ex hp root a b ->exists next,YeH ef next root a b) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YfD ef ev rec root bs pl rows n bo arr tx log builder msg fence first /\(Yab ex ev ->Yab ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo(A & Ch & St & Links & a & b & G & (hp & Rows) & RL)RowsAfter Run.
destruct(YksL input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode A St Ch Fr Run)as(Ae & Se & Ce & Buffer).
destruct(YbsW input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active Sub)U P Time Floor Ix Order Key Mode Run)as(Re & _).
destruct(proj2(proj2(proj2 St)))as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Cap).
pose proof(YgLR input ctxt s0 k sys en ex ef target value ev ev sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap(N.le_refl _)Fr Links Run)as L.
pose proof(YgLR input ctxt s0 k sys en ex ef target value ev root sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Geo Root RL Run)as Rl.
split;[|exact Buffer];split;[exact Ae|split;[exact Ce|split;[exact Se|split;[exact L|]]]].
exists a,b;exact(conj Re(conj(RowsAfter hp a b Rows)Rl)).
Qed.
End QcFT.

Module QbJO.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import Qet QbQ QdX QmT.
Import QbSe QbW1 QTI Qcf Qkw.
Import Qpd Qkl QdN QgW.
Import QcDW QbA Qap.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=
w2n bs<=w2n(Y8(memory s)msg 152) /\w2n bs<=w2n(Y8(memory s)msg 160).
Import QV8 QcFQ Qcif QcFT.
Theorem Yb7I {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
YG ev ->YG root ->w2n ev<=w2n root ->
YfD ex ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles ex bs msg ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YfD ef ev rec root bs pl rows n bo arr tx log builder msg fence first /\ordered_message_handles ef bs msg /\(Yab ex ev ->Yab ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Handles Run.
pose proof Setup as(_ & _ & St & _ & a & b & R & _ & RootLinks).
pose proof(proj2(proj2(proj2 St)))as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Cap).
assert(Rows:forall hp a b,YeH ex hp root a b ->exists next,YeH ef next root a b).
{ intros hp ra rb Rows;pose proof Rows as(A & B & _);destruct Handles as(La & Lb);destruct RootLinks as(L & S).
apply(YksI input ctxt s0 k sys en ex ef target value root hp ra rb sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp ltac:(lia)Root(conj L S)Rows);[rewrite A,L;exact La|rewrite B,S;exact Lb|exact Run]. }
destruct(YksN input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Rows Run)as(SetupT & Buffer).
split;[exact SetupT|split;[|exact Buffer]].
destruct R as(h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _).
assert(Keep:forall i,i+8<=176 ->Y8(memory ef)msg i=Y8(memory ex)msg i).
{ intros i Small;unfold Y8;f_equal;apply(YgLN input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Handles.
Qed.
End QbJO.

Module QcsF.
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
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import QasR Qaka Qfu Q0N Ql2 QxW QaG Qjc Qae Qbf Qa4.
Import Qc9 QaI Qds.
Import QrC Qapa QPs QbmX.
Import Qsz QboY.
Import Qbo Qtv.
Import QaB QbqW QaIH QnG Qbc Qdl Qbs Qap.
Import Qbe QbtI Qbd QCS.
Import QajR QGP Q9n.
Import QUB QbQ Qet.
Import Qahe Qaaf QaS.
Theorem Yenh {F}(s t:state 64 F)bs msg ret:
mapped s ->evaluate(Yiu,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->ordered_message_handles z bs msg /\YaG(w2n msg+176)(globals z)) ->ordered_message_handles t bs msg.
Proof.
intros M Run Code.
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YaUd,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoT _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto)Call)as(Bz & Hz).
apply(YaHD last t bs msg);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(YP _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]Ybc6,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(YbP 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
apply(YaHD fin last bs msg);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(YP _ _ _ _ Validate Mm).
assert(Bg:ordered_message_handles gate bs msg)by exact(YaHD z gate bs msg Ec Bz).
assert(Hg:YaG(w2n msg+176)(globals gate))by(destruct Hz as(h & Hp & Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq YQj Ybc5,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQj,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(YaHD gate after bs msg(Ydf _(YbP 12)YQj(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)Bg).
- pose proof(Ydf _(YbP 12)YQj(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
assert(Ha:YaG(w2n msg+176)(globals after))by(destruct Hg as(h & Hp & Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(YhA3 after fin(strlit "da")YbpK Yai6 bs msg ret(YP _ _ _ _ Guard Mg)Ha(YaHD gate after bs msg Data Bg)Decision)as(u & out & Mu & Bu & Q & Eq).
apply(YaHD out fin bs msg(f_equal(@Yx _)Eq)).
exact(YaHD u out bs msg(Ydf _(YbP 12)Yai6(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)Bu).
Qed.
End QcsF.

Module QdqW.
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
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.
Import Qy8 QWx.
Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
YG ev ->YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals s ->
(forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
Ywu s(Y8(memory s)ev 168)key ->Ywu t(Y8(memory t)ev 168)key.
Proof.
intros Fr(_ & _ & _ & (Av & Sv) & a & b & Tables & (floor & Rows) & A & B)Gl Mem(hp & Hp & Rel).
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & ((HL & NR & _) & _) & _).
assert(Tab:Y8(memory s)ev 168=Yv a)by congruence.
assert(Hd:Y8(memory t)ev 168=Y8(memory s)ev 168).
{ unfold Y8;rewrite Mem;[reflexivity|]. intros i[<-|[<-|[]]]E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Word:forall i,i<=80 ->Y8(memory t)(Yv a)i=Y8(memory s)(Yv a)i).
{ intros i Small;unfold Y8;rewrite Mem;[reflexivity|]. intros j J;apply Ypy;[exact Fr|cbn in J;intuition lia|rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold Yo;now rewrite Gl|]. rewrite Hd,Tab in *;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Import QbF2 Qhk.
Import Qaaf QbA.
Theorem YhYH {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->evaluate(delegation_charge,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Live Handles E;destruct(YcW s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Gl:globals t=globals s)by(change(globals(Yl t)=globals s);rewrite Frame;exact(YbkW en z _ _(or_intror eq_refl)(proj1 M)Run)).
assert(Mem:forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(Yl t)addr=memory s addr);rewrite Frame.
assert(Safe:YeI(Yh guestFn_charge_gas)en addr).
{ apply(YAI(Yh guestFn_charge_gas)en ev(Ydv[]) [64;184]addr(proj1 M) (proj1(proj1(proj2(proj2 Live)))) (Yyb[]0 eq_refl) (YvH[]_ eq_refl)eq_refl Away). }
exact(YgH(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Run). }
pose proof Live as(_ & _ & _ & _ & a & b & (hp & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _).
assert(Keep:forall j,j+8<=176 ->Y8(memory t)msg j=Y8(memory s)msg j).
{ intros j Small;unfold Y8;f_equal;apply Mem;intros i In Eq.
destruct Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof;apply(f_equal w2n)in Eq.
destruct In as[<-|[<-|[]]];rewrite !Yq in Eq by(pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;lia);change(w2n hp<=scratchStart)in Lim;lia. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Handles.
Qed.
End QdqW.

Module QaAR.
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
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.
Import Qy8 QWx.
Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import QXl Qby0 Qet QbQ QjF.
Import Qhk QKZ QcDX QaoA.
Import QaXR QdqW Qaaf Qahe.
Lemma YioN {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YG ev ->YG root ->YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->
Ya s(strlit "code_address")key ->Ywu s(Y8(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Live Handles Word Key E;destruct(YcW s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(Y4K s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
apply(YaHD z t bs msg(f_equal(@Yx _)Frame)).
exact(YfhK en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M(Ynw s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)Handles Addr ltac:(right;right;exists key;auto)Run).
Qed.
Theorem YeS3 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->
Yabg s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->
evaluate(YRL,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Geo Live Handles Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other & ->)|(key & fee & R & Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;exact Handles.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YbXt s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm & At & L).
pose proof(YhYH s mid ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Live Handles C)as Keep.
assert(Wm:Ya mid(strlit "code_address")key)by(unfold Ya;now rewrite L).
exact(YioN mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YP _ _ _ _ C M)Fr Root Pm Keep Wm At E).
Qed.
End QaAR.

Module QcYf.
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


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaaf.
Import QcsF QaAR Qahe QaS.
Import Qiw Qol.
Import QV8 QbJO.
Theorem YksZ {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YbDz scope dispatch anchor origin ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>YdG u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name rest,s)=(None,t) ->
exists u last key,reached anchor origin rest u /\P u /\(Yab s ev ->Yab u ev) /\Ready u /\ordered_message_handles u bs msg /\Ya u(strlit "code_address")key /\YdQ u bs tx key /\evaluate(rest,u)=(None,last) /\Yl t=Yl last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
- exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(YA4 _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & last & Args & L & CallAt & Call & Shape & BodyAt & Body & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd L)as ->.
assert(RealPrice:reached scope dispatch Yiu en).
{ apply(Origins _ _(strlit "calculate_delegation_cost") [Var Local name]Yiu ls rt At(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YIA _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Aen:Ya en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z /\(Yab s ev ->Yab z ev) /\ordered_message_handles z bs msg /\YaG(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws & Arg & Look & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms:code en=Yi)Fc Look)as ->.
assert(R:reached anchor origin(Yh guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=Yi),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(Yb7I input ctxt s0 k sys dispatch(set_locals l(dec_clock en))y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry])U Saved Time Floor(Yh2 s(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Arg0(or_introl(conj High Fit))Fr Root ltac:(destruct Geo as[->|G];lia) (Same s(set_locals l(dec_clock en))eq_refl Live)Handles E)as(Py & Hy & By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_ & _ & _ & _ & a & b & (h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(Yenh en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(YaUD en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Pz.
pose proof(Ya3E en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed.
destruct(YeAS input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active RealPrice)U Saved Time Floor(Yh2 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Aen High Fit Call)as(Iz & Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[YbWk|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in * end.
destruct(evaluate(Seq YRL rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq YRL rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(YRL,g))as[[res|]u]eqn:Gate in Tail;[discriminate Tail|].
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as <-;apply YaS. }
destruct(Yb6V g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (Yh2 z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (YaJt z g _ _ _ Pr eq_refl eq_refl eq_refl) (YTC z g ev val eq_refl Placed)Dl Project Gate)as(Iu & (flag & key & fee & Form & Ku) & Loc).
assert(Kg:Ya g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as <-;apply YaS. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(YeS4 g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YTC z g ev val eq_refl Placed)Dl Project Gate).
- split.
+ intros Buf;apply(YgGv g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YTC z g ev val eq_refl Placed)Dl Project Gate).
apply(Yeng en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py & By & _);destruct(proj1 Py)as(h & fp & sp & (Hp & _) & _ & Hi & _);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+ split;[exact Iu|split;[|split;[unfold Ya;now rewrite Loc|exact(conj Ku(conj Tail eq_refl))]]].
exact(YeS3 g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz)Hz(YTC z g ev val eq_refl Placed)Dl Project Gate).
Qed.
End QcYf.

Module QcFU.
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


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QH1.
Import Q71 Qaaf.
Import Qiw Qol.
Import QV8 QbJO QcYf.
Theorem YgLV {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YbDz scope dispatch anchor origin ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>YdG u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name(YapV rest))s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name(YapV rest),s)=(None,t) ->
exists u last,reached anchor origin rest u /\P u /\(Yab s ev ->Yab u ev) /\Ready u /\ordered_message_handles u bs msg /\evaluate(rest,u)=(None,last) /\Yl t=Yl last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(YksZ input ctxt s0 k sys dispatch anchor origin s t lower name(YapV rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)
as(u & last & key & Bind & Pu & Bu & Iu & Hu & Key & Mode & Body & Exit).
unfold YapV in Bind,Body.
destruct(YA4 _ _ _ _ _ _ _ _ _ Bind Body)as(vs & b & ls & rt & val & z & fin & Args & L & At & Call & Shape & RestAt & Tail & E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _(strlit "ext_code_of")[Var Local(strlit "code_address")]b ls rt Bind(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YIA _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Yb7I input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor(Yh2 u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YCQ u en _ _ _ Mode eq_refl eq_refl eq_refl)Fr Root ltac:(destruct Geo as[->|G];lia) (Ynw u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu)Hu Call)as(Pz & Hz & Bz).
pose proof(YbsW input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active Real)U Saved Time Floor(Yh2 u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YCQ u en _ _ _ Mode eq_refl eq_refl eq_refl)Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in * end.
exists v,fin;split;[exact RestAt|split;[exact(Ynw z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(Yh2 z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End QcFU.

Module QauG.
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
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.
Import Qy8 QWx.
Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import QaE Qne QbP QVC QbL Qbo.
Definition expansion_names:=Ydv(map strlit["frame_mem_alloc";"memzero"]).
Lemma expansion_arenas {F}(s t:state 64 F)ret:mapped s ->Y7 s ->
evaluate(Yh guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->Y7 t.
Proof.
intros M A E;refine(YvL expansion_names _(Yh guestFn_extend_memory)eq_refl s t _ M A E Logic.I).
intros f Allow vs b ls sh L x y val Mx Ax Run;change(bool_decide(strlit "frame_mem_alloc"=f)||(bool_decide(strlit "memzero"=f)||false)=true)in Allow.
repeat rewrite orb_true_iff in Allow;destruct Allow as[X|[X|X]];[apply bool_decide_spec in X|apply bool_decide_spec in X|discriminate X];subst f.
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]. exact(YcQX(set_locals ls x)y val(proj1 Mx)Ax Run).
- assert(Fn:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct Ax as(h & fp & sp & Ptr & Ord);exists h,fp,sp;split;[unfold YaL;rewrite(YaW6(set_locals ls x)y _(proj1 Mx)Run);exact Ptr|exact Ord].
Qed.
Definition expansion_global_keys:=map strlit["heap_ptr";"bs";"ts";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Definition expansion_memory {F}(s t:state 64 F)ev:=
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\
(forall a,w2n ev<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
Import Q35 Q8T Ql3 QyH Qgf.
Definition Yaax {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=
YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first /\Yee s bs pl rows n bo arr tx log builder msg fence first.
Lemma YaBK {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yaax s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yaax t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E D B(P & Ix);exact(conj(Ynw s t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B P)(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first Ix E D B)). Qed.
Theorem Yf9o {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
Y7 t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
Yaax s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yaax t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Arenas Keys D B Mem(Live & Ix);split;[exact(YfVP s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Arenas Keys D B Mem Live)|].
apply(YQG s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros k In;apply Keys;cbn in In|-*;tauto|exact(proj1 Mem)].
Qed.
Theorem YjaA {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
Yaax s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yaax t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Gl D B Mem(Live & Ix);split;[exact(Yb3K s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Gl D B Mem Live)|].
apply(YQG s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros;now rewrite Gl|].
intros addr H;apply Mem;intros i In;apply Ypy;try exact Fr;cbn in In;intuition lia.
Qed.
End QauG.

Module QcFV.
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
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QaJ QaF QbV Qa7 QaE Qet QbQ Qby0.
Definition buffer_setup_leaf(p:prog 64):=(match p with panLang.Store a e=>YuS[64;72;184]a e|_=>false end)||arithmetic_read_only(arithmetic_reader 5)p.
Definition buffer_warm_leaf op(p:prog 64):bool:=buffer_setup_leaf p || match p with
|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=YaCG(Ygx op))
|DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost") &&bool_decide(p=price_and_warm(Ygx op)(Yagz op))
|_=>false end.
Lemma buffer_warm_leaf_cases op p:buffer_warm_leaf op p=true ->buffer_setup_leaf p=true \/p=YaCG(Ygx op) \/p=price_and_warm(Ygx op)(Yagz op).
Proof.
unfold buffer_warm_leaf;rewrite orb_true_iff;intros[L|C];[left;exact L|right];destruct p;try discriminate C;apply andb_true_iff in C as[_ Eq];apply bool_decide_spec in Eq;auto.
Qed.
Example buffer_warm_sites op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)Yb6H(Yn0 op)=true /\
keeps_operand_on_descent(Ygx op)(buffer_warm_leaf op)(Yn0 op)=true /\
fallthrough_check buffer_setup_leaf Yb6H(Yagz op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
Import Qatt QauG Ql3 QyH Qgf.
Lemma YezW {F}op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->buffer_setup_leaf q=true ->
YbGz(Yn0 op)s(fun u=>Yaax u ev rec root bs pl rows n bo arr tx log builder msg fence first /\Yab u ev)q.
Proof.
intros M Fr Root Order Q x y R((P & Ix) & Buf)Run.
destruct(YjOy op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Order Q x y R(conj P Buf)Run)as(Py & By).
split;[split;[exact Py|]|exact By].
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Ex:YD x ev)by exact(proj1(proj1(proj2(proj2 P)))).
apply orb_true_iff in Q as[Store|Read].
- destruct q;try discriminate Store;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Run with evaluate(panLang.Store ?a ?e,_) = _=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E end.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq _ _ _ x ev dst v Store Ex A V)as(i & scalar & J & -> & ->).
apply(YQG x y bs pl rows n bo arr tx log builder msg fence first Ix);try assumption.
+ intros;now rewrite(proj2(Ybi _ _ _ _ Run)).
+ intros addr Small;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));apply Ypy;try exact Fr;cbn in J;intuition lia.
- apply(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first Ix);[exact(Ydf _(YbP 5)q Read x y None(YN _ _(proj1 M)_ _ R)Run)|exact Dom|exact Byte].
Qed.
End QcFV.

Module QcYg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import QU Qa5j QauG.
Lemma Yi9p {F}(s t:state 64 F)dst len base size
ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->
evaluate(YEx dst len,s)=(None,t) ->
let P:=fun u=>Yaax u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->locals t=locals s /\ P t.
Proof.
intros M Fr Root Order D N Low High Run P Live.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YNX s t dst len base size(proj1 M)D N
ltac:(change(size+32<18446744073709551616);lia)ltac:(pose proof(w2n_lt ev);lia)Run)as(L & G & W).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
split;[exact L|]. apply(Yf9o s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order);try assumption.
- destruct(proj1(proj1 Live))as(h & fp & top & Ptr & Ord);exists h,fp,top;split;[unfold YaL in *;now rewrite G|exact Ord].
- intros k _;now rewrite G.
- split;[intros a A;apply W;left;lia|intros a A _ _;apply W;right;lia].
Qed.

Lemma YjaE {F}(s t:state 64 F)e w
ev rec root bs pl rows n bo arr tx log builder msg fence first:
YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s e=Some(ValWord w) ->evaluate(panLang.Store(Yfl(strlit "ev")32)e,s)=(None,t) ->
let P:=fun u=>Yaax u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros Fr Root Order V Run P Live.
pose proof(Ydy s _ ev 32(proj1(proj1(proj2(proj2(proj1 Live))))))as Addr.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(YjaA s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order(proj2(Ybi _ _ _ _ Run))Dom End);[|exact Live].
intros a H;apply(proj2(proj2(YbE _ _ _ _ _ _ Addr V Run)));apply H;cbn;auto.
Qed.

Lemma Yf9p {F}(s t:state 64 F)dst len base size newlen rv
ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->Ya s(strlit "nlen")newlen ->
evaluate(Ybey dst len,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>Yaax u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order D N Low High New Run P Live.
destruct(YaB(YEx dst len)_ _ _ _ eq_refl Run)as(u & Clear & Rest).
destruct(YaB(panLang.Store(Yfl(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v & Store & End).
destruct(Yi9p s u dst len base size ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order D N Low High Clear Live)as(Loc & Pu).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(Ya u(strlit "nlen")newlen);unfold Ya in *;now rewrite Loc).
pose proof(YjaE u v _ newlen ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order V Store Pu)as Pv.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;first[exact Pv|exact(YaBK v(empty_locals v)ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Pv)].
Qed.
End QcYg.

Module QdqX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add[Yf3 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match YcX with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq(If expansion_cond growth_arm panLang.Skip)(Ybey clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(Yf3 32)(Dec(strlit "cap")One(Yf3 40)
(Dec(strlit "nlen")One(Op Add[Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:YcX=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.

Import Q29 QauG QcYg.
Theorem Yi9N {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N)rv:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(YcX,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>Yaax u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Floor Enough Limit Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YahL in Run by(rewrite YTj by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(YeC s ev 32 _ Ev(Yca s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(Yf3 40)=Some v2)in R2.
rewrite(YeC s ev 40 _ Ev(Yca s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yav;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yav;[discriminate|apply Yav;[discriminate|exact Size]]).
change(eval cstate(Y2D "len" "expand_by")=Some v3)in R3.
rewrite(Y0D _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yav;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yav;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YahL in B3 by(rewrite YTj by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeC entry ev 24 _ Ev(Yca s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Yf3 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Pe:P entry)by exact(YaBK s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
pose proof(Yf9p entry u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order A Sz
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New B3 Pe)as Pu.
unfold P;apply(YaBK u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End QdqX.

Module QdqY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Import Qbo5 Q29 QaY Qne QgR QZ QapV QLI.
Definition capacity_delta:=Op Sub[Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add[Yf3 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(Yfl(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(YbxL capacity_delta)(Seq(YEx slack_start capacity_delta)install_capacity).


Lemma eval_capacity_delta {F}(s:state 64 F)cap nc:Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.

Import QbtK QauG.
Lemma Yjau {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap nc:word 64):
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
let P:=fun u=>Yaax u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t /\locals t=locals s /\Yj t ev 24=Word base /\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
destruct(Ya3 _ _ _ _ Run)as(u & Alloc & Rest);destruct(Ya3 _ _ _ _ Rest)as(v & Clear & Store).
destruct(Ycy1 s u _ fp sp(nc-cap)%w(proj1 M)(proj1(proj1 Live))Fp Sp Ord
(eval_capacity_delta s cap nc Cap New)Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2(proj1 Live)))))).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YP _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Yf3 24)=Some(ValWord base)).
{ apply(YeC u ev);[exact Ev|apply(Yca u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(Yf3 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YNX u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count
ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv & Gv & W).
pose proof(proj1(Ybi _ _ _ _ Store))as Lt;pose proof(proj2(Ybi _ _ _ _ Store))as Gt.
assert(Addr:eval v(Yfl(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply Ydy;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
pose proof(proj2(proj2(YbE _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:Y7 t).
{ destruct Au as(h & f & top & Ptr & Good);exists h,f,top;split;[unfold YaL;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[|split;[congruence|split;[|lia]]].
- pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(Yf9o s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order At);try assumption.
+ intros k I;rewrite Gt,Gv;apply Keys;exact I.
+ split;[intros a H;rewrite Wt by(apply Ypy;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu|intros a H _ Dif;exact(High a H Dif)].
- unfold Yj;rewrite High;[exact Base|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa7.Ydg ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
End QdqY.

Module QdqZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Import Qbo5 Q29 QaY Qne QgR QZ QapV QLI.
Import QbtK QaC.
Definition cap_name:=strlit "ncap".
Definition growth_choice:=match growth_arm with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition initial_capacity:=match growth_arm with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition proposed_capacity(c len:word 64):=if w2n c <? w2n len then(len+n2w 1024)%w else c.
Definition choice_state {F}(s:state 64 F)(c len:word 64):=
if w2n c <? w2n len then set_var cap_name(ValWord(len+n2w 1024)%w)s else s.
Lemma doubled_capacity {F}(s:state 64 F)cap:Ya s(strlit "cap")cap ->
eval s initial_capacity=Some(ValWord(cap*n2w 2)%w).
Proof. intro C;cbn[initial_capacity growth_arm YcX Yh guestFn_extend_memory body eval extra.OPT_MMAP];rewrite C;reflexivity. Qed.
Lemma capacity_choice_run {F}(s t:state 64 F)c len:
Ya s cap_name c ->Ya s(strlit "nlen")len ->evaluate(growth_choice,s)=(None,t) ->
t=choice_state s c len.
Proof.
intros C L E.
change(evaluate(If(Cmp Lower(Var Local cap_name)(Var Local(strlit "nlen")))
(Assign Local cap_name(Op Add[Var Local(strlit "nlen");panLang.Const(n2w 1024)]))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite C,L in E.
cbn[ValWord]in E;change(word_cmp Lower c len)with(c <+ len)%w in E;rewrite word_lo_w2n in E;unfold choice_state.
destruct(w2n c <? w2n len);cbn[ValWord]in E.
- change(bool_decide(n2w 1=n2w 0:>word 64))with false in E;cbn iota in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite L in E;cbn in E;destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(n2w 1024+n2w 0:word 64)%w with(n2w 1024:word 64)in E;injection E as <-;reflexivity.
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as <-;reflexivity.
Qed.
Lemma proposed_room c len:w2n len+1024<dimword 64 ->w2n len<=w2n(proposed_capacity c len).
Proof.
intros Fit;unfold proposed_capacity;destruct(w2n c <? w2n len)eqn:Small;[|apply N.ltb_ge in Small;exact Small].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1024:word 64))with 1024;rewrite N.mod_small by lia;lia.
Qed.

Import Qbwa QauG QdqY.
Theorem Yi9Z {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap newlen:word 64):
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
let P:=fun u=>Yaax u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t /\Yj t ev 24=Word base /\w2n base+w2n newlen<=w2n ev /\
(forall k w,k<>cap_name ->Ya s k w ->Ya t k w).
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya3 _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yav;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply Yav;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
pose proof(YaBK s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(Yjau after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc
Ma Fr Root Order ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest Pa)as(Pu & Lu & Bu & Room).
split;[unfold P;apply(YaBK u);[reflexivity|reflexivity|reflexivity|exact Pu]|].
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply YcI;[congruence|unfold Ya;rewrite Lu;apply Keep;assumption].
Qed.
End QdqZ.

Module Qdq0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Import Q29 Qbwa QaE.
Import QauG QcYg QdqZ.
Theorem Yi9M {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N)(fp sp:word 64)rv:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(YcX,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>Yaax u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YahL in Run by(rewrite YTj by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(YeC s ev 32 _ Ev(Yca s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(Yf3 40)=Some v2)in R2.
rewrite(YeC s ev 40 _ Ev(Yca s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yav;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yav;[discriminate|apply Yav;[discriminate|exact Size]]).
change(eval cstate(Y2D "len" "expand_by")=Some v3)in R3.
rewrite(Y0D _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yav;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yav;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaB(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
assert(Pe:P entry)by exact(YaBK s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
destruct(Yi9Z entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Root Order Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch Pe)as(Pm & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YP _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeC mid ev 24 _(proj1(proj1(proj2(proj2(proj1 Pm))))) (Yca mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Yf3 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Yf9p mid u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev rec root bs pl rows n bo arr tx log builder msg fence first Mm Fr Root Order A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Tail Pm)as Pu.
unfold P;apply(YaBK u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End Qdq0.

Module Qdq1.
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
Import QbQ.
Import QauG QdqX Qdq0.
Lemma Yjal {F} op(u v out:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first val:
(op=244 \/op=250) ->mapped u ->YG ev ->w2n rec+104<=w2n ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
reached(Yn0 op)u YcX v ->Yaax v ev rec root bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(locals v)(strlit "expand_by")<>Some(ValWord(n2w 0:word 64)) ->evaluate(YcX,v)=(Some(panSem.Return val),out) ->
Yab v ev ->Yaax out ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op Mu Ev Gap Fr Order R Pv Nonzero Expand(fp & Fp & Floor & Len & Cap).
pose proof(path_mapped _ _ _ _ Mu R)as Mv;destruct(Yf5x op u v Op(proj1 Mu)R)as(amount & Sz & Bound).
destruct(proj1(proj2(proj1 Pv)))as(f & sp & Fp' & Sp & Ord & Below);rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(Y8(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=Y8(memory v)ev 24)in *;set(len:=Y8(memory v)ev 32)in *;set(cap:=Y8(memory v)ev 40)in *.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybo).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybo).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybo).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(intro E;apply Nonzero;rewrite <-E;exact Sz').
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
- exact(Yi9N v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Fr Order B L C Sz' NZ Floor Within ltac:(lia)Expand Pv).
- exact(Yi9M v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Fr Order B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Pv).
Qed.
End Qdq1.

Module Qcig.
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

Import Qbz Qjb Qax Qmj Qbi.
Import QrS QaQZ QWx.
Import QNx Qbe.
Import QaE QQ QacB Qet QbQ QjF Qa7 QaJ QaF Qce.
Import Qar3 QGP Qasu Qby0 Q7S QUB.
Import QcDY QbF3 Qahc.
Import QcDZ Qagg.
Import Q71 Qatt.
Definition remaining_setup_call f:=Yb6H f &&negb(bool_decide(f=strlit "ext_code_of")).
Example remaining_setup_checks op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)remaining_setup_call(Yn0 op)=true /\
fallthrough_check buffer_setup_leaf remaining_setup_call(Yce2 op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
Import Qaul QauG Qdq1 QCX.
Theorem Yez0 {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun v=>Yaax v ev rec root bs pl rows n bo arr tx log builder msg fence first in
forall q f args,remaining_setup_call f=true ->YJ q f args ->Ybx0(Yn0 op)s(fun v=>P v /\Yab v ev)q f args.
Proof.
intros Op M Fr Gap Root Order P q f args Allow Here x p ls rt rv z R(Px & B)Entry Run.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros u v E;exact(YaBK u v ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude];pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(YiBS _ _ _ _ _ _ _ _ _ R Here Entry)as Site.
set(en:=set_locals ls(dec_clock x))in *;assert(Pen:P en)by exact(Same x en eq_refl Px).
assert(Be:Yab en ev)by exact(Yej x en ev eq_refl B).
pose proof Entry as(vs & _ & L & _);assert(Ev:YD x ev)by exact(proj1(proj1(proj2(proj2(proj1 Px))))).
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 Mx)in L;pose proof(YbP 12 f Read vs p ls rt L en z _(proj1 Mx)Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);split;[exact(YaBK en z ev rec root bs pl rows n bo arr tx log builder msg fence first Data D Byte Pen)|exact(Yej en z ev Data Be)]. }
unfold Ye61 in Named;apply Ymf in Named;destruct Named as[<-|[<-|Names]].
+ split;[exact(YbHp x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order(or_introl eq_refl)Px Entry Run)|exact(Ybzc x z(strlit "charge_gas")args p ls rt ev _ eq_refl Mx Ev Entry Run B)].
+ split;[exact(YbHp x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order(or_intror eq_refl)Px Entry Run)|].
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y5t,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
exact(Yej x z ev(YciT en z ev rv Mx Fr Ev Run)B).
+ destruct Names as[<-|[<-|[<-|[<-|[]]]]];try discriminate Exclude.
* discriminate NotExt.
* assert(Fe:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fe L)as ->.
destruct(classical_dec(FLOOKUP(locals en)(strlit "expand_by")=Some(ValWord(n2w 0:word 64))))as[Zero|NZ].
-- pose proof(YfS1 en z rv Zero Run)as Eq;split;[exact(Same en z Eq Pen)|exact(Yej en z ev(f_equal(@Yx _)Eq)Be)].
-- split;[exact(Yjal op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site Pen NZ Run Be)|exact(Yj95 op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site(proj1 Pen)NZ Run Be)].
Qed.
End Qcig.

Module Qaw5.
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


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QauD QaoL Qet QbQ.
Import Qiw Qaul Qatt.
Import QV8 QcFU.
Import QcFV Qcig QauG Qb25.
Theorem YcTZ {scope:prog 64} input ctxt s0 k sys dispatch op s t lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch(YnY op)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=244 \/op=250) ->YG ev ->w2n rec+104<=w2n ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=Ygx op in let P:=fun u=>Yaax u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yab s ev ->Ya s name(ev+n2w 240)%w ->evaluate(Yn0 op,s)=(None,t) ->
P t /\Yab t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YbDz scope dispatch(Yn0 op)s).
{ intros q x f args b ls rt At Here Enter;eapply Yn;[exact Parent|exact(Y4Z Yhe(YnY op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u /\Yab u ev).
assert(Same:forall x y:state 64 _,Yl y=Yl x ->J x ->J y).
{ intros x y E(Px & B);split;[apply(YaBK x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yej x y ev(f_equal(@Yx _)E)B)]. }
pose proof(YezW op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(Yez0 op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_ & Keeps & _);destruct(remaining_setup_checks op Op)as(Checked & Tail).
refine(YctQ(Yn0 op)s J(Ygx op)(ev+n2w 240)%w Same(buffer_warm_leaf op)remaining_setup_call _ _ _ Checked Keeps s t(reached_root _ _) (conj Ps Buf)Key Run).
- intros q Allow x y R(Px & B)Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+ exact(Leaf q M Fr Root Geo L x y R(conj Px B)E).
+ subst q;split;[exact(Yc0a x y(Ygx op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root Px Word E)|exact(Ygwc x y(Ygx op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root(proj1 Px)Word E B)].
+ subst q;destruct(proj2 Px)as(Ix & Handles).
pose proof(Ycoo op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yq;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YgLV input ctxt s0 k sys dispatch(Yn0 op)s x y lower(Ygx op)(Yce2 op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as(u & last & At & Pu & Bu & Iu & Hu & Rest & Eq).
apply(Same last y Eq);exact(YcmN(Yn0 op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call _ Tail u last At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
Qed.
End Qaw5.

Module QcYh.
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
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import Qy8 Qpd.
Import QbQ.
Import Qgf QcX5.
Import QyH.
Import QCD Qaot Qm4.
Import QcYe QNK Qaw5 Qai Qan Qa6 QAM Qcf.
Theorem Yjas {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch(Yh(Yaz op))s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=244 \/op=250) ->Yi9 ev rec tail ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
Yee s bs pl rows n bo arr tx log builder msg fence first ->
P s ->Yab s ev ->evaluate(Yh(Yaz op),s)=(Some(panSem.Return ret),t) ->
Yav6 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars & Ar & Stack & Links & a & b & G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YhiF op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto)Ms Ars Ar Geo Fr SeparatedRanges Stack(conj Buf Entries)Links G Run)
as(u & last & Suffix & Body & End & Key & Bu & ArsU & ArU & StU & LinkU & GU).
assert(Cut:prefix_target Yhe[] (YnY op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(YnY op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(Yi9n op _ u last ret Op eq_refl Cut(path_mapped _ _ _ _ Ms Suffix)Body)as(pre & en & mid & flag & Prefix & Data & Inner & Call & Args & Exit & SuffixTransfer).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu & Iu).
destruct(YcTZ input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active(Yn _ _ _ _ _ _ Handler Suffix)U Saved Time Floor Order Op(proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges(conj AtU Iu)Bu Key Prefix)as((Pre & Ipre) & Bpre).
assert(En:ready en).
{ apply(Ynw pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(YbN _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:Yee en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(YbN _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE & ArE & StE & LinkE & ac & sk & GE).
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2: { assert(Rejected:Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(YkFs en mid ev rec flag bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ien)Call Zero)as(_ & Im).
exact(Yjw last t ev rec bs pl rows n bo arr tx log builder msg fence first End(SuffixTransfer ev rec bs pl rows n bo arr tx log builder msg fence first(proj1 Geo)Im)). }
destruct Rejected as(S & It);split;[exact It|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo))S)]]].
destruct Live as((hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & _) & (f & top & Fp' & Sp' & Inside) & _).
rewrite Sp in Sp';injection Sp' as <-;lia.
}
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yjaq input ctxt s0 k _ s en mid ev rec tail bs pl rows n bo arr tx log builder msg fence first ac sk
D Site Kind(Yn _ _ _ _ _ _ Suffix Inner) (proj1 StE)ArsE ArE Geo Ien
(Ya5R en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE(proj1 Geo)LinkE)
Call Args Floor)as(Im & child & cr & Fc & Low & Gap & St).
split;[exact(YJR mid t bs pl rows n bo arr tx log builder msg fence first Eq Im)|].
exists child,cr;split;[exact Fc|split;[exact Low|split;[exact Gap|]]].
exact(YhF mid t child cr(f_equal(@Yx _)Eq)St).
Qed.
End QcYh.

Module Qaw6.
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


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QauD QaoL QbQ.
Import Qiw Qaul Qatt.

Import QavP QCX.
Import Qgf.
Import QV8.
Import QaQ QaH Qay Qbp Qca Qcf QNK QiU QaK Qa1 Qet Qkl.

Import QcYh.
Theorem Yf9I input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys driver head ->reached driver head Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=244 \/op=250) ->Yi9 ev rec tail ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s Yan=Some(ValWord(n2w op)) ->Yee s bs pl rows n bo arr tx log builder msg fence first ->
YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yab s ev ->evaluate(Yz,s)=(None,t) ->
Yav6 t bs pl rows n bo arr tx log builder msg fence first \/
(exists exn z,evaluate(dispatcher,YaY s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Cs _ _(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Drive Site)))).
pose proof(Yis driver head s t(n2w op)C Site Fetch Call)as Ds.
destruct(YaQ YI Yz s)as(j & W).
destruct(YgY s t(n2w op)j C Fetch Call W)as(z & cost & Price & [(rv & Run & -> & _)|(exn & h & Fail & _)]).
2:{ right;exists exn,z;exact Fail. }
destruct(YbVj driver head(YaY s(n2w op))z op rv Op C eq_refl Ds Run)as(en & last & ret & Hen & Entry & Body & End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx s)as Data.
pose proof(Yjas input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo(YJR s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (Ynw s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Live)(Yej s en ev Data Buf)Body)as Good.
assert(Same:Yl(set_locals(locals s)z)=Yl last)by exact End.
assert(Transfer:Yav6 last bs pl rows n bo arr tx log builder msg fence first ->Yav6(set_locals(locals s)z)bs pl rows n bo arr tx log builder msg fence first).
{ intros(I & active & ptr & F & Low & Gap & St);split;[exact(YJR last _ bs pl rows n bo arr tx log builder msg fence first Same I)|exists active,ptr;split;[exact F|split;[exact Low|split;[exact Gap|change(Ya0(Yl(set_locals(locals s)z))active ptr);now rewrite Same]]]]. }
left;exact(Transfer Good).
Qed.
End Qaw6.

Module QawP.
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
Import Qam QU QJ QT QN QaC QQ Qac QCW QTS Qwn Qdr Qbp QaK Qa1 Qgx QBO Qaa QdE Qca.
Local Opaque evaluate Yi.
Import QNK Qm4 Q9w QzF QeO Qcf.

 
Lemma YezT {F}(s z t:state 64 F)exn bs pl rows n bo arr tx log builder msg fence first:
mapped z ->Yav6 z bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yve,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
Yav6 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Ix & ev & rec & Fr & Low & Gap & Stack)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
destruct(Yg9 caught t exn(proj1 M)eq_refl Catch)
as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Yjw z entry ev rec bs pl rows n bo arr tx log builder msg fence first
eq_refl(conj Stack Ix))as((Ev & Cur & Empty & Placed) & G).
pose proof(YUx entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(YfVc entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first
M G Empty Ev Fr Cur Low Gap Arg Body)as Iu.
destruct(Yjw u t ev rec bs pl rows n bo arr tx log builder msg fence first
End(conj St Iu))as(S & I).
split;[exact I|exists ev,rec;auto].
Qed.
End QawP.

Module Qaxr.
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


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QauD QaoL QbQ.
Import Qiw Qaul Qatt.

Import QavP QCX.
Import Qgf.
Import QV8.
Import QaQ QaH Qay Qbp Qca Qcf QNK QiU QaK Qa1 Qet.
Import Qqe Qa5 Qbj Qaw4 QbE Qsr Qoq Qkl.
Import Qaw6.
Import QaaR QawP Qm4 Qaf Qaa QbZ.
Theorem YhXJ input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yah bs tx ->
let L:=fun st=>Yav6 st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->lower<=clock b ->~Yazf a ->L a -> Yee b bs pl rows n bo arr tx log builder msg fence first /\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->~Yav8 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244 /\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,Yi9 ev rec tail /\YG root /\(root=ev \/w2n ev+280<=w2n root) /\YfD a ev rec root bs pl rows n bo arr tx log builder msg fence first /\Yab a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
Yi9 ev rec tail ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(Yh(Yaz(w2n op)))en ->
YfD en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yab en ev ->Yee en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh(Yaz(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last)) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head Ycc x /\Yee x bs pl rows n bo arr tx log builder msg fence first /\(Yal Yap x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
apply(Yi9I head ended rv lower bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Hd))Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary & Layout & Exit).
destruct(classic(w2n op=244 \/w2n op=250))as[Call|Different];[|apply Ordinary;tauto].
destruct(Layout Call)as(ev & rec & tail & root & Sep & Fr & Geo & Ready & Buf).
destruct(Yf9I input ctxt s0 k sys head(w2n op)a b lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr Geo Fetch(proj1 La)Ready Buf Step)as[Done|[exn[z Fail]]];[exact Done|].
assert(Ma:mapped a)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd At)))).
pose proof(Yis Yz a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YbDw Yz a(YaY a(n2w(w2n op)))z(w2n op)exn Call
(proj1 Ma)eq_refl Ds Fail)as(en & last & Hen & Entry & Body & End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx a)as Data.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hen Step Body)as TimeLast.
pose proof(Exit Call ev rec tail root en last exn Sep Fr Geo(Yn _ _ _ _ _ _ At Hen)
(Ynw a en ev rec root bs pl rows n bo arr tx log builder msg fence first Data
(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready)
(Yej a en ev Data Buf)
(YJR a en bs pl rows n bo arr tx log builder msg fence first Entry(proj1 La))
Body(N.le_trans _ _ _ Bound TimeLast))as(I & child & ptr & F & Low & Gap & Stack).
destruct(YaQ YI Yz a)as(j & W).
destruct(YgY a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)
as(z' & cost & Price & [(val & Run' & _)|(err & h & Run' & Catch & _)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as <- <-.
refine(YezT a z b exn bs pl rows n bo arr tx log builder msg fence first
(YP _(YaY a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
destruct(Yjw last z child ptr bs pl rows n bo arr tx log builder msg fence first
End(conj Stack I))as(Sz & Iz).
split;[exact Iz|exists child,ptr;auto].
Qed.
End Qaxr.

Module QcYi.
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
Import QdN QQX Qcf.
Import Qma Qeg.
Import Qgx QjR Qci Qbu QaM QjN.
Import Qh1 QnL QeN QO3 QQ QQy QTa Qrq Qak QaF.
Import QSV Qat QeK.
Import Qb1 QWY Qbd.
Import Qy8 Qbca QbQ.
Import Qgf.
Import QiY QeV QaC.
Import extra.

Local Example masked_quiet:Yeu(strlit "to_address_masked")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YhhL {F} key sh f args q root(start s t:state 64 F)err price:
Yrh f=Some price ->code s=Yi ->
reached root start(DecCall key sh f args q)s ->
evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")err),t) ->
Yx t=Yx s \/
exists mid last,Yw5 s mid key f args /\reached root start q mid /\
evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),last) /\Yl t=Yl last.
Proof.
intros Price C Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
- destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
right;exists(set_var key v(set_locals(locals s)z)),last;split.
+ exists vs,b,ls,rt,v,z;exact(conj A(conj L(conj Call eq_refl))).
+ split;[eapply reached_child;[exact Site|eapply continuation_run;eassumption]|exact(conj Tail eq_refl)].
- injection E as -> -> <-.
unfold Yrh in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
+ apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as Eq;subst b.
left;exact(YNo(set_locals ls(dec_clock s))z _ _ C Call).
+ destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate Price].
exfalso;exact(Yjh(b,set_locals ls(dec_clock s))C
(Yrw _ _ _ _ _ _ C Entry masked_quiet)_ _ Call err eq_refl).
Qed.
End QcYi.

Module Qdq2.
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
Import QdN QQX Qcf.
Import Qma Qeg.
Import Qgx QjR Qci Qbu QaM QjN.
Import Qh1 QnL QeN QO3 QQ QQy QTa Qrq Qak QaF.
Import QSV Qat QeK.
Import Qb1 QWY Qbd.
Import Qy8 Qbca QbQ.
Import Qgf.
Import QcYi Qm4 QyH.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem Yk3c {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->YG ev ->
(Yab s ev /\Yee s bs pl rows count bo arr tx log builder msg fence first) ->Yg2 s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->Ya s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
Yd0 t ev rec bs pl rows count bo arr tx log builder msg fence first \/
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last /\
(Yab u ev /\Yee u bs pl rows count bo arr tx log builder msg fence first) /\Yg2 u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\YoX s u ev /\globals u=globals s /\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YU9 Scan s t:=right;injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YU9 Scan s t.
- destruct p;try solve[YU9 Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(Yrh f)as[cost|]eqn:Price;[|YU9 Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(YhhL _ _ _ _ _ _ _ _ _ _ _ Price(proj1 M)Site Run)
as[Same|(mid & last & Bind & At & Body & End)].
{ left;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);split.
- exact(YhF s t ev rec Same(proj1 Live)).
- exact(lookup_handles_data s t _ _ _ _ _ _ _ _ _ _ _ _(proj2 Buf)Same D B). }
destruct(YV9 s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs & body & ls & rt & val & z & _ & _ & Call & ->);exact(YP _ _ _ _ Call M)).
pose proof(Ya2o operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YaXs s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(YYa s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as[Early|(u & fin & Reach & Eval & Data & Bu & Group & High & Gend & To)].
{ left;exact(Yjw last t ev rec _ _ _ _ _ _ _ _ _ _ _ _ End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
Theorem YlxQ {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YG ev ->(Yab s ev /\Yee s bs pl rows n bo arr tx log builder msg fence first) ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yh(Yaz op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first \/
exists u last,reached(Yh(Yaz op))s(YnY op)u /\
evaluate(YnY op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last /\
(Yab u ev /\Yee u bs pl rows n bo arr tx log builder msg fence first) /\Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first a b /\YoX s u ev /\globals u=globals s /\Ya u(Ygx op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold YnY,YdGH.
destruct(scan_message_operands 8(Yh(Yaz op)))as[q price]eqn:Cut;cbn.
destruct(Yk3c(Ygx op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as[Early|(u & last & R & E & Frame & Bu & G & Hi & Gl & Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End Qdq2.

Module Qaxs.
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
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag Qlo.
Import QFh QjR Qgx.
Import Qy8.
Import QcFM QbQ.
Import Qgf QcFN.
Import Qdq2 Qm4.
Theorem YhhK {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->YG root ->
(root=ev \/w2n ev+280<=w2n root) ->Ya0 s ev rec ->(Yab s ev /\Yee s bs pl rows n bo arr tx log builder msg fence first) ->Ybf s ev msg ->
YcZ s bs pl rows n bo arr tx log builder msg fence first root a b ->
evaluate(Yh(Yaz op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first \/
exists u last,reached(Yh(Yaz op))s(YnY op)u /\
evaluate(YnY op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last /\
Ya u(Ygx op)(ev+n2w 240)%w /\(Yab u ev /\Yee u bs pl rows n bo arr tx log builder msg fence first) /\Y7 u /\child_arena u rec /\Ya0 u ev rec /\Ybf u ev msg /\
YcZ u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(Ya5R s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(YlxQ op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)
as[Done|(u & last & R & Body & Eq & Bu & (St & New) & High & Gl & Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h & f & top & Ptr & Ord);exists h,f,top;split;[unfold YaL in *;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in *;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdfS s u ev root High Fr Above)as(KeepA & KeepB).
assert(Share:Ybf u root msg).
{ destruct G as(_ & (floor & A & B & _) & _);destruct New as(_ & (hp & Pa & Pb & _) & (At & Bt));unfold Ybf;split;congruence. }
exact(Ya5R u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End Qaxs.

Module QaxZ.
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


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR.
Import QzG QoB QaM Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QH1 QauD QaoL QbQ.
Import Qiw Qaul Qatt.

Import QavP QCX.
Import Qgf.
Import QV8.
Import QaQ QaH Qay Qbp Qca Qcf QNK QiU QaK Qa1 Qet.
Import Qqe Qa5 Qbj Qaw4 QbE Qsr Qoq Qkl.
Import Qaw6.
Import QaaR QawP Qm4 Qaf Qaa QbZ.
Import Qaxr Qaxs QTa Qy8 Qgx Qbu.
Theorem YjR9 input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yah bs tx ->
let L:=fun st=>Yav6 st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->lower<=clock b ->~Yazf a ->L a -> Yee b bs pl rows n bo arr tx log builder msg fence first /\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->~Yav8 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244 /\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,Yi9 ev rec tail /\YG root /\(root=ev \/w2n ev+280<=w2n root) /\YfD a ev rec root bs pl rows n bo arr tx log builder msg fence first /\Yab a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
Yi9 ev rec tail ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(YnY(w2n op))en ->
Ya en(Ygx(w2n op))(ev+n2w 240)%w ->
YfD en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yab en ev ->Yee en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YnY(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last)) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head Ycc x /\Yee x bs pl rows n bo arr tx log builder msg fence first /\(Yal Yap x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
apply(YhXJ input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary & Layout & Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars & Ar & Stack & Links & ac & sk & G).
destruct(YhhK(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)
as[(S & I)|(u & z & Reach & Eval & End & Key & (Bu & Iu) & Au & Cu & Su & Lu & Gu)].
- split;[exact I|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo))S)]]].
destruct Ready as((hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & _) & (f & top & Fp' & Sp' & Inside) & _).
rewrite Sp in Sp';injection Sp' as <-;lia.
- pose proof(Ya4 _ _ _ _ _ _ _ _ Reach Body Eval)as Tz.
destruct(Exit Call ev rec tail root u z exn Geo Fr Place
(Yn _ _ _ _ _ _ Site Reach)Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval(N.le_trans _ _ _ TimeLast Tz))
as(I & child & ptr & F & Low & Gap & St).
destruct(Yjw z last child ptr bs pl rows n bo arr tx log builder msg fence first
End(conj St I))as(S & J).
split;[exact J|exists child,ptr;auto].
Qed.
End QaxZ.

Module Qax0.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Open Scope N_scope.
Import finite_map.
Import QN QkZ QJ Qa8 Qbl.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QG2 QjN Qat Qac QcQ QU.
Import QTA QeT QbCw QJw.
Import QoB.
Import Qci QjR Qag.
Import Qab Qap Qm4 Qer QeL Qd6 Qbr Qaa.
Import QeV QCD QRJ.
Local Example YfdH:evm_free Yeu after_started=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yfd9 {F} op(s t:state 64 F)err:
(op=244 \/op=250) ->mapped s ->
evaluate(YnY op,s)=(Some(Exception(strlit "EvmErr")err),t) ->
evaluate(Yn0 op,s)=(Some(Exception(strlit "EvmErr")err),t) \/
exists pre en mid,evaluate(Yn0 op,s)=(None,pre) /\Yx pre=Yx en /\
reached(YnY op)s(Yh guestFn_generic_call)en /\
YlW en /\
evaluate(Yh guestFn_generic_call,en)=(Some(Exception(strlit "EvmErr")err),mid) /\
Yl t=Yl mid.
Proof.
intros Kind M Run.
assert(Cut:prefix_target Yhe[] (YnY op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(YnY op)))after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YCt _ _ _ Cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(site & last & Path & Site & Bind)];[left;exact Early|right].
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
assert(Q:YlW(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(YlG _ _ _ _ Site)).
pose proof(Yam9 op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlG _ _ _ _ Site),(proj1 M)in Fn;apply YajO in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(Yj9(YnY op)))(Yh guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(Yh guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_ && _)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as -> _.
exfalso;refine(Yjh(after_started,_)_ YfdH _ _ Tail err eq_refl).
exact(proj1(YP _ _ _ _ Body(path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
exists pre,(set_locals ls(dec_clock site)),mid;exact(conj Exec(conj Data(conj At(conj Q(conj Body Exit))))).
Qed.
End Qax0.

Module Qayu.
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


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR.
Import QzG QaM Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QH1 QauD QaoL QbQ.
Import Qiw Qaul Qatt.

Import QavP QCX.
Import Qgf.
Import QV8.
Import QaQ QaH Qay Qbp Qca Qcf QNK QiU QaK Qa1 Qet.
Import Qqe Qa5 Qbj Qaw4 QbE Qsr Qoq Qkl.
Import Qaw6.
Import QaaR QawP Qm4 Qaf Qaa QbZ.
Import Qaxr Qaxs QTa Qy8 Qgx Qbu.
Import QaxZ Qax0 Qaw5 QoB QyH.
Theorem YlVD input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yah bs tx ->
let L:=fun st=>Yav6 st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->lower<=clock b ->~Yazf a ->L a -> Yee b bs pl rows n bo arr tx log builder msg fence first /\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->~Yav8 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244 /\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,Yi9 ev rec tail /\YG root /\(root=ev \/w2n ev+280<=w2n root) /\YfD a ev rec root bs pl rows n bo arr tx log builder msg fence first /\Yab a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
Yi9 ev rec tail ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(YnY(w2n op))en ->
Ya en(Ygx(w2n op))(ev+n2w 240)%w ->
YfD en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yab en ev ->Yee en bs pl rows n bo arr tx log builder msg fence first ->
(evaluate(Yn0(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last) /\
(forall g,reached(YnY(w2n op))en Ybm g ->
YfD g ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yab g ev ->Yee g bs pl rows n bo arr tx log builder msg fence first ->
YlW g ->evaluate(Ybm,g)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last))) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head Ycc x /\Yee x bs pl rows n bo arr tx log builder msg fence first /\(Yal Yap x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
apply(YjR9 input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary & Layout & Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
destruct(Yfd9(w2n op)en last exn Call Me Body)
as[Early|(pre & g & mid & Prefix & Data & Reach & Quiet & Throw & End)].
- exact(proj1(Exit Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix)Early TimeLast).
- destruct(YcTZ input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)
as((Pre & Ipre) & Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(YbN _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(Ya4 _ _ _ _ _ _ _ _ Reach Body Throw)as Tmid.
destruct(proj2(Exit Call ev rec tail root en mid exn Geo Fr Place Site Key Ready Buf Ix)
g Reach(Ynw pre g ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data)Dom Byte Pre)
(Yej pre g ev(eq_sym Data)Bpre)
(lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data)Dom Byte)
Quiet Throw(N.le_trans _ _ _ TimeLast Tmid))as(I & child & ptr & F & Low & Gap & St).
destruct(Yjw mid last child ptr bs pl rows n bo arr tx log builder msg fence first
End(conj St I))as(S & J).
split;[exact J|exists child,ptr;auto].
Qed.
End Qayu.

Module Qdq3.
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
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Ql3.
Import QWz Qb21 Qb22 Qqs Qv6 Qqk QaB Qm4.
Import Qaim Qajf QeV.
Local Example refund_quiet:evm_free Yeu Yo2=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjaL {F}(s t:state 64 F)ev rec rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YOy,s)=(Some(Exception evm_tag rv),t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YEM(Yt5 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM(Yt5 72 "reservoir")_ u t rv(proj1(YP _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(YEM Yo2 _ v t rv(proj1(YP _ _ _ _ B(YP _ _ _ _ A M)))refund_quiet End)as(w & Cond & Push).
pose proof(YdAn s u ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr I A)as Iu.
pose proof(YdAn u v ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(Yf9G v w ev rec bs pl rows n bo arr tx log builder msg fence first Mv Fr Iv Cond)as Iw.
exact(Yqa YHU w t ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first reject_push_effect(YP _ _ _ _ Cond Mv)Fr Iw Push eq_refl).
Qed.
End Qdq3.

Module Qdq4.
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
Import MessageFields Qm4 Ql3 QdO QMG QlO QdX QaE Qcf.
Local Opaque evaluate Yi.
Lemma Yi9o {F}(s t:state 64 F)ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first:
code s=Yi ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yake s gas bank ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return val),t) ->
(exists m,val=ValWord m) /\ Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fr((Ev & Cur & (empty & Empty) & Stack) & Ix)Args Run.
pose proof Stack as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Floor & Ord & Top).
destruct(YOX s t fp sp val C Sp Fp Ord Run)as(m & V & Low & High & Globals).
destruct(YUk s t fp sp gas bank val C Sp Fp Ord Args Run)
as(region & Above & End & Keep).
assert(Key:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Globals,FLOOKUP_UPDATE;match goal with |-context[if ?b then _ else _]=>destruct b eqn:E end;[congruence|reflexivity]. }
split;[now exists m|split].
- unfold Ya0,YD;rewrite Key by discriminate;split;[exact Ev|].
rewrite Key by discriminate;split;[exact Cur|split].
+ exists empty;rewrite Key by discriminate;exact Empty.
+ apply(YaC0 s t ev Stack).
* intros a(i & In & ->);apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* exists fp,m;split;[rewrite Key by discriminate;exact Fp|].
rewrite Globals,FLOOKUP_UPDATE;split;[reflexivity|lia].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(YQG s t bs pl rows n bo arr tx log builder msg fence first Ix _ D B _).
+ intros k In;apply Key;destruct In as[<-|[<-|[<-|[]]]];discriminate.
+ intros a H;apply Keep;left;lia.
Qed.
End Qdq4.
