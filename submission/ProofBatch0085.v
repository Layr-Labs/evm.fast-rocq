From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0018 ProofBatch0007 ProofBatch0046 ProofBatch0054 ProofBatch0030 ProofBatch0009 ProofBatch0004 ProofBatch0019 ProofBatch0016 ProofBatch0014 ProofBatch0005 ProofBatch0055 ProofBatch0013 ProofBatch0015 ProofBatch0056 ProofBatch0023 ProofBatch0027 ProofBatch0003 ProofBatch0006 ProofBatch0036 ProofBatch0024 ProofBatch0011 ProofBatch0057 ProofBatch0063 ProofBatch0001 ProofBatch0077 ProofBatch0084 ProofBatch0035 ProofBatch0042 ProofBatch0037 ProofBatch0058 ProofBatch0066 ProofBatch0026 ProofBatch0081 ProofBatch0067 ProofBatch0034 ProofBatch0028 ProofBatch0045 ProofBatch0041 ProofBatch0043 ProofBatch0082 ProofBatch0012 ProofBatch0083 ProofBatch0038 ProofBatch0080 ProofBatch0073 ProofBatch0074 ProofBatch0078 ProofBatch0044 ProofBatch0051 ProofBatch0062 ProofBatch0075 ProofBatch0059 ProofBatch0033 ProofBatch0020 ProofBatch0047 ProofBatch0061 ProofBatch0079 ProofBatch0072 ProofBatch0070 ProofBatch0025 ProofBatch0065 ProofBatch0052 ProofBatch0053 ProofBatch0076 ProofBatch0049 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0060 ProofBatch0010 ProofBatch0064 ProofBatch0008 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0071.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics Require ast.
From Stdlib Require ZArith.

Module QanC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QvO.
Import Qef QafW QgM Qct.
Import QhS QYC Qpx QCa.
Import Qmg.
Import lemmas.
Import Qak QG QmC QGn QOQ QeN Qpy Qqr Qasx Qbz.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Definition balance_fee:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Const(n2w 5)].
Definition balance_field(e:exp 64):exp 64:=panLang.Load One(Op asm.Add[e;panLang.Const(n2w 32)]).
Definition balance_target:=balance_field(gas_load(strlit "ev")112).
Definition balance_tail:prog 64:=match function_body guestFn_op_selfbalance with Seq _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example balance_shape:function_body guestFn_op_selfbalance=Seq balance_fee(DecCall(strlit "a")One(strlit "get_account")[balance_target]balance_tail).
Proof. reflexivity. Qed.
Lemma balance_fee_word {F}(s t:state 64 F) ev r addr:
mapped s ->active_child s ev ->(forall i,List.In i mark_safe_slots ->addr<>(ev+n2w i)%w) ->
evaluate(balance_fee,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Sep Run;destruct mark_slot_programs as(Calls & Globals).
pose proof(frame_slots_separate balance_fee s ev (member_name mark_slot_helpers) mark_safe_slots addr (proj1 M) Ev
(slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) eq_refl Sep)as Safe.
exact(run_memory_cell balance_fee s addr (proj1 M) Safe (balance_fee,s)(reached_root _ _) eq_refl r t Run).
Qed.
Lemma balance_input {F}(s:state 64 F)ev msg target vs:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 112=Word msg ->gas_cell s msg 32=Word target ->
extra.OPT_MMAP(eval s)[balance_target]=Some vs ->vs=[ValWord target].
Proof.
intros M Fr Ev Ptr Field;pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ ev 112 Ev)(scalar_frame_access s ev 112 M Fr ltac:(lia) eq_refl) Ptr)as Msg.
change(eval s(gas_load(strlit "ev")112)=Some(ValWord msg))in Msg.
unfold balance_target,balance_field;cbn[extra.OPT_MMAP eval];rewrite Msg;cbn[extra.OPT_MMAP];
change(match mem_load One (msg+(n2w 32+n2w 0))%w (memaddrs s) (memory s) (structs s) with Some v=>Some[v]|None=>None end=Some vs ->vs=[ValWord target]).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(memory s(msg+n2w 32)%w=Word target)in Field;rewrite Field;intros[= <-];reflexivity|discriminate].
Qed.
End QanC.

Module QalC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QvO.
Import Qef QafW QgM Qct.
Import QhS QYC Qpx QCa.
Import Qmg.
Import Qak QG QmC QGn QOQ QeN Qpy Qqr Qasx Qbz.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Import Qa8 Qap Qai QbJ Qay QanC.
 
Theorem selfbalance_body_preserves {F} root (start s t:state 64 F) ev msg target r
(P:state 64 F->Prop):
reached root start (function_body guestFn_op_selfbalance) s ->mapped s ->frame_record ev ->
w2n msg+40<=scratchStart ->gas_cell s ev 112=Word msg ->gas_cell s msg 32=Word target ->
(forall x,P x ->active_child x ev) ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall stmt x y o fuel,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->P x ->evaluate(stmt,x)=(o,y) ->launch_flow o ->P y) ->
(forall en z v,reached root start (function_body guestFn_get_account) en ->
has_word en (strlit "addr") target ->P en ->
evaluate(function_body guestFn_get_account,en)=(Some(Return v),z) ->P z) ->
P s ->evaluate(function_body guestFn_op_selfbalance,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_fee,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(Phrase balance_fee s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good || contradiction. }
pose proof(Phrase balance_fee s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=mapped_preserved _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:gas_cell mid ev 112=Word msg).
{ unfold gas_cell;rewrite(balance_fee_word s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:gas_cell mid msg 32=Word target).
{ unfold gas_cell;rewrite(balance_fee_word s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[balance_target]balance_tail)in *.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[balance_target])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(balance_input mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(function_body guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[balance_target](function_body guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(function_body guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(function_body guestFn_get_account,set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(function_body guestFn_get_account,en))in Run.
destruct(evaluate(function_body guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl (Frame mid en eq_refl Lmid) Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as <- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl (mapped_preserved _ _ _ _ Body Mm) (Frame z last eq_refl Lz) Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(no_dispatch_nonfee_error (strlit "get_account") eq_refl _ _ _ _ Look en z ex (proj1 Mm) Body).
Qed.
End QalC.

Module QEg.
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
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk Qah ProtectedGlobal QbK Qae.
Import QeH.
Import Qaj QeK Qiu QiA QiG QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5.
Import QdZ Qiv QbM Qjn QbC Qag.
Import Qir QiU Qht.

Import Qef QJa QKP.
Import QmO QgM.
Import QNM QN1.
Import QKX QN7 QKQ Qu2.
Import Qks QjJ Qsc.
Import QH2 Qmy Qwz Q1u QBf Qg1.
Import Qqd QacR QTC QAk QdP Qeg.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import QbS QaC Qcm Qlt QwQ Qca Qbz.
Import QcY.
Import QIi Qwk.
Import Qkd Qfc QEV QFX.
Import Qp7 Qeq Qaf Qav QbA QdF QbF.
Import QDb QJ0.
Import QIY QFY Qqn QjC Qnb QEW QpN.
Import QIr Qada Qaag Qx9 Qee Qff Qjt QfD QaT QaF.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Q3l QDa Qr5 Qct QnF.
Import Qrb QnS QbE.

Import Qa9 QGD QaP Qad Qdm.
Import QLC Qbf Qfm QiD Qh3 QuO Qc6.
Import QsZ Ql7 Qih Qro QpQ Qi0 Qam QIP QcQ Qiy.
Import Q4N Qx5 QkP QhB Qay Qdl QbD QiZ Qnw Qb1 Qdv Qai QG Qaa Qak QQ QaN.
Import Qul Qhf QFz.
Import SourceSemantics.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QaN QfP.
Import QuP QJ QHn.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QcV QaZ Q5S.

Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qg4 Qs6.
Import Qdl.

Import QDb.
Import Qlp QeH Qiv.
Import QdZ QIh QPh Qc6.
Import QOp QAS QH2 QBI.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QGD QpQ QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad QwD QAk Qeg Qct QdP QnF QiG Qmy Qa4.
Import QeK Qiu QaK.

Import QTC Qi0.
Import QLT QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk Qqd Qxq.

Import Q7e ProtectedGlobal QUK Q1m QXS Qzn QWn Q5L.
Import QiV QgD QIP Qiy Qro QIr Ql7 Qih.
Import QadL Qaai QaW Qb5 Qxl QIN QpA Qae QbP Qhx QdS Qbl Qbt Q5K Qach Q3J QyP Qgf QjZ Qa7 QbC QHO QiD QiZ Qnw Qh3 QEs QqO QAd Qjj.
Import Qig Qcq Qea QCa Qxe QP0 Qrb Qdm.
Import Q7o QaT QmC QFz Qee Qjt QLC QhB QfD Qac QpR Qhf.
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qwi ProtectedGlobal Qar QaX Qeh Qb2.
Import Qad6 Q8G Qcq.
Import QJw Qqj Qp6 Qac Qag QadG Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qafz QcQ Ql7 QdR Qqu Qaq Qi7 Qhe Qbs QLC.
Import Q2e QGd Qpr QnD Qpg QUg Qor QaP.
Import Qadv QoT Qex Qa4 QN QT QJ Qah Qcm QaK Qaa Qab Qan QZ1 Qqo.
Import QFz QafN QuH Qlm Qhf Qih QIP QQ Qk3.
Open Scope N_scope.
Import Qacj QqL QWV QacT QNx Qadw QmC Q3B QaT QrD Qbz QcP QaO Qul.
Import QcY Qbf QbO Qmq QiR QaB Qjf.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qank QPL QWo Q3B QmC.

Import Qao QU QJ QT QN QaB QQ Qac QFu QPg Qsr Qdk QbO QaT Qbf Qjf QBs Qaa Qdd QcY.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qbo Qdd QhJ QaG QhQ Qec QaR.
Import QiH Qco Qbk QbK.


Import Qgc Qel Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.

Import QJa QKP.

Import QNM QN1.
Import QN7.
Import Qks QjJ Qsc.

Import QacR.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qlt QwQ.

Import QIi Qwk.
Import Qkd Qfc QEV QFX.
Import Qp7 Qeq Qav.
Import QJ0.
Import QIY QFY Qqn QjC Qnb QEW QpN.
Import Qada Qaag Qx9 Qff.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qj6.
Import Q3l QDa.




Import QsZ.
Import Qb1 Qai.

Import Qdf Qdk Qhv.
Import Qgz Qcu.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QfP.
Import QuP QHn.


Import QTR QUx QhP.
Import Q4Z QgE Qi6 Qfo Qa9 QcS Qhl QaD Qkw Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV Qdt Q4Y Q1t QFn QB4 QrN QGG Q5J QIS QkN QpI Q5k.
Import QNb QjE QUr Qcg QUs Qsy QiN QGV QCv QsK QDi.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qg4 Qs6.


Import QDb.
Import Qlp Qiv.
Import QdZ QIh QPh.
Import QOp QAS QH2 QBI.
Import Qr5.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QGD QpQ Qam QiA Qwz Q1u QBf QwD QAk Qeg QdP QnF QiG Qmy.
Import QeK Qiu.

Import QTC Qi0.
Import QLT.
Import Qa3 QaS Qaw Qa2 QaH Qdh.
Import QKk Qqd Qxq.

Import Q7e QXS Qzn.
Import QiV QgD Qro QIr.
Import QadL Qaai Qxl QIN QpA Qae QbP Qhx QdS Qbl Q5K Qach Q3J QyP Qgf QjZ QbC QHO Qnw Qh3 QEs QAd Qjj.
Import Qig Qea QCa QP0 Qrb.
Import Q7o Qee Qjt QfD QpR.
Import Qqs Qg1 Qaj Qa1.
Import QU QY QhI Qc7 Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import QrZ QaL Qbu Qb6 Qce Qu1 Qa5 Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf QbE Qfv Qak QZ Qjl QbM Qqg QG QbS.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qkl Qbh Qbg QqM QvD Qwq Qef Qgh Qwi ProtectedGlobal Qar QaX Qeh Qb2.
Import Qad6 Q8G.
Import QJw Qqj Qp6 Qag QadG Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qafz QcQ QdR Qqu Qaq Qi7 Qhe Qbs QLC.
Import Q2e QGd Qpr QnD Qpg QUg Qor QaP.
Import Qadv QoT Qex Qa4 QN QT QJ Qah Qcm QaK Qaa Qab Qan QZ1 Qqo.
Import QFz QafN QuH Qlm Qhf Qih QIP QQ Qk3.
Import Qacj QqL QWV QacT QNx QmC Q3B QcP QaO Qul.
Import QcY QbO Qmq QiR QaB Qjf.
Import QmN QmK Qbt Qb5 Qtr QbD Qdl QaT QaF QaN.
Import QdF.
Import QVm Qbz Qi2 Qct Qc6 Qfm Qp9 Qc5 QDP QNG.
Import QkP QRh QE1 Qdm Ql7.
Import QwJ QiZ Qx5 Qbf Qiy QiD.
Import Qlo QFk QLw.
Import QuO Q4N QhB Qadw.
Import QI1 QFZ QrD QbF.
Import Q51 QWL QsE QaQ Qqy QEE.
Import QXT QMt.
Import Qaay QLD Qaz.
Import Qx6 QMC QxO Qcq Qay Qdv.
Import QzM QCC QyT.
Import QqO QqX.
Import Qxe.
Import QLY.
Import QHk.
Import Qanj QHr QQA.
Import Q5L QWn QUK Q1m Qa7 Qac.
Local Opaque guest_table guestAst evaluate dispatcher.


Import QhI Qrm QuR.
Import Qko Qhj.
Import Qfn.
Import Qce Qu1 Qa5 QeC Qcz Qeo QlS.
Import Qte.
Import Qu5 QvR Qv1 Qqg.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QqM QvD Qwq Qgh Qc5 Qwi Qar QaX Qeh Qb2.
Import Qad6 Q8G.
Import Quo.
Import QjA QaeE.
Import Qafz Qi7.
Import Q69.
Import Qab2.
Import QadG.
Import Qqk.

Import Qbo QbO Qdd QhJ QhQ Qec QaR.
Import QiH Qco Qbk QbK.


Import Qgc Qao Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.
Import QvO.
Import QCm.
Import QuD Qoz QsR.
Import Qlt Qca.
Import QcY.
Import QIi.
Import QEV QFX.
Import Qp7 Qdv Qai Qeq Qb1 QG Qaf Qav Qak QdF QbF.
Import QeB QoS.
Import QP6 QxJ.

Import QF6 Qua Qsp Qj0 Qiz Qax QiP QFW Qcn QcO.
Import QahY.
Import QahD QG5 Qhb.

Import QsB.
Import QFP QvY Qkn Qd7.
Import Qjl Qhe Qkl QaG QbM Qkd QwQ.

Import QfA QNC Qsr QkE.

Import QJw.
Import Qq3.

Import QrZ QmY Qa1 QrW QzA QDW.

Import QcP QaO Qtr.
Import Q2e QGd Qpr QnD QUg Qor.
Import Qadv QoT Qex Qah Qcm Qan QZ1 Qqo.
Import QuH.
Import Qadw.


Import Qld.
Import Qef QJa QKP.

Import QNM QN1.
Import QN7 Qwk.
Import Qks QjJ Qsc Qfc.

Import QacR.
Import QJ0.
Import QIY QFY Qqn QEW QpN.
Import Qada Qaag Qx9 Qff.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qj6.
Import Q3l QDa.



Import Qx5 QkP Qbf Qfm QuO.
Import QsZ.

Import QacT Q4N QafN QNx Qah1.
Import QAy QEZ Qqj.


Import Qul.
Import Qdf Qdk Qhv Qfv QaM.
Import Qgz.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QfP.
Import QuP QJ QHn.


Import QTR QUx QhP.
Import Q4Z QgE Qi6 Qfo Qaj QU Qaq QcS Qhl QaD QY Qa8 Qkw QaU QaB QN QT Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV Qdt Q4Y Q1t QFn QB4 QrN QGG Q5J QIS QkN QpI Q5k.
Import QNb QjE QUr Qcg QUs Qsy QiN QGV QCv QsK QDi.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qg4 Qs6.
Import Qdl QbD.

Import QDb.
Import Qlp Qiv.
Import QdZ QIh QPh Qc6 Qk3.
Import QOp QAS Qqs QH2 QBI Qc7.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ Qu2.
Import QKX QGD QpQ QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad QwD QAk Qeg QnF Qg1 QiG Qmy Qa4.
Import QeK Qiu.

Import QTC Qi0.
Import QLT QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk Qxq.

Import Q7e ProtectedGlobal QUK Q1m QWn Q5L.
Import QiV QIP Qiy Qro QIr Ql7 Qih.
Import QadL Qaai Qxl QIN Qae QbP Qat Qhx QQ Q5K Qach Q3J Qgf QjZ QbC QiZ Qnw Qh3 QAd Qjj.
Import QZ Qab Qaa QCa Qxe QP0 Qrb Qdm.
Import Q7o QaT QmC QFz Qee Qjt QLC QhB QfD Qac QpR QaN.
Import Qafy QahF Q8o QRx Qlm QrT.
Import QbE QnS.
Import Q9Y QaC QAJ Q7R QaW Qbz QdR Qel Qaby QnI Qrr QXS QHO.
Import QiD.

Import Qzn Qay Qcq QmK QmG QiK Qkz QEs QqO Qea Qbt QaI Qa9 QhG QpA Qig Qa7.
Import QFt Qp6.
Import Qaci Qhf Q6x Qqd.

Import MessageFields Qmg QtC QeH QGK QqG QdP QaK Qct.
Import QahG QgM Qh7 QagI.
Import Qnc Qyo QgD.
Import QyP QmN QaL Qb5.
Import Qo5 Qau QeT.
Import QdS Q8g QaeG QahN.

Import Qacj QqL QWV QPL Qcu QaA QbS Qbs Qbg.
Import QYm QjC Qnb Qqr Q2Y Qag Qbl Q4V QkS Qb6 Qjr.
Import QCJ Qbu.
Local Opaque guest_table guestAst evaluate dispatcher.


Import Qrm QuR.
Import Qko Qhj.
Import Qfn.
Import Qbu Qce Qu1 Qa5 QeC Qcz Qeo QlS.
Import Qte.
Import Qu5 QvR Qv1 Qqg.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QqM QvD Qwq Qgh Qc5 Qwi Qar QaX Qeh Qb2.
Import Qad6 Q8G.
Import Quo.
Import QjA QaeE.
Import Qafz Qi7.
Import Q69.
Import Qab2.
Import QadG.
Import Qqk.

Import Qdd QhJ QhQ Qec QaR.
Import QiH Qco Qbk.


Import Qgc Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.
Import QvO.
Import QCm.
Import QuD Qoz QsR.
Import Qlt Qca.

Import QIi.
Import QEV QFX.
Import Qp7 Qdv Qai Qeq Qb1 Qav Qak QdF.
Import QeB QoS.
Import QP6.

Import QF6 Qua Qsp Qj0 Qiz Qax QiP QFW Qcn QcO.
Import QahY.
Import QahD.

Import QsB.
Import QFP QvY Qkn Qd7.
Import Qjl Qhe Qkl QaG QwQ.

Import QfA QNC Qsr QkE.

Import QJw.
Import Qq3.

Import QrZ QmY Qa1.

Import QcP QaO Qtr.
Import Q2e QGd Qpr QnD QUg Qor.
Import Qadv QoT Qex QZ1 Qqo.
Import QuH.
Import Qadw.


Import Qld.
Import Qef QJa QKP.

Import QNM QN1.
Import QN7 Qwk.
Import Qks Qsc.

Import QacR.
Import QJ0.
Import QIY QFY Qqn QEW QpN.
Import Qada Qaag Qx9 Qff.
Import QEc QEi QDC QFs Qnd QFg Qj6.
Import Q3l QDa.



Import Qx5 QkP Qfm QuO.
Import QsZ.

Import QacT Q4N QafN QNx Qah1.
Import QAy QEZ Qqj.


Import Qul.
Import Qdk Qhv Qfv.
Import Qgz.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QfP.
Import QuP QHn.


Import QTR QUx QhP.
Import Q4Z QgE Qi6 Qfo QcS Qhl QaD Qa8 Qkw QaU Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV Qdt Q4Y Q1t QFn QB4 QrN QGG Q5J QIS QkN QpI Q5k.
Import QNb QjE QUr Qcg QUs Qsy QiN QGV QCv QsK QDi.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qg4 Qs6.


Import QDb.
Import Qlp Qiv.
Import QdZ QIh QPh Qk3.
Import QOp QAS Qqs QH2 QBI.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ Qu2.
Import QKX QGD QpQ QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad QwD QAk Qeg QnF Qg1 QiG Qmy.
Import QeK Qiu.

Import QTC Qi0.
Import QLT QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk Qxq.

Import Q7e QUK Q1m QWn Q5L.
Import QiV QIP Qiy Qro QIr Ql7 Qih.
Import QadL Qaai Qxl QIN Qae QbP Qat Qhx Q5K Qach Q3J Qgf QjZ QiZ Qnw Qh3 QAd Qjj.
Import QZ Qab QCa Qxe QP0 Qrb Qdm.
Import Q7o QmC QFz Qee Qjt QLC QhB QfD QpR QaN.
Import Qafy QahF Q8o QRx Qlm QrT.
Import QbE QnS.
Import Q9Y QAJ Q7R QdR Qel Qaby Qrr QXS QHO.
Import QiD.

Import Qzn Qay Qcq QmK QmG QiK Qkz QEs QqO Qea Qbt QaI Qa9 QhG QpA Qig Qa7.
Import QFt Qp6.
Import Qaci Qhf Q6x Qqd.

Import MessageFields Qmg QtC QeH QGK QqG QdP QaK Qct.
Import QahG QgM QYm Qh7 QagI.
Import Qnc Qyo QgD.
Import QCJ QyP QmN Qbl QaL Qb6.
Import Qo5 Qau QjC QeT Qnb Qqr Q2Y.
Import QdS QkS Q8g QaeG QahN Qjr.
Import Q4V.
Import Qacj QqL QWV QWo Qcu QaA Qbs Qbg.

Import QN QT QJ Qaf QU.
Import QpT.
Import QaM.
Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QY.
Import Qdf QDW Qao.
Import QrW Qhb QbS.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qac QaB.

Import Qa4.
Import Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj.
Import QFe QhI.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QaW QJf ProtectedGlobal QUw Qwd Q8A Q0x Qwc Qag Qdl QvW.

Import QPL Q6K.
Import Qahf QTM QY1.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qao5 Qm6 Q17 QaaO QPS.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Q4y Q2T Qm6.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma handler_return_gen {F} root (start s z:state 64 F) op fname hbody ret:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf(fname)))) ->
FLOOKUP guest_table(fname)=Some([], (hbody,One)) -> code s=guest_table ->has_word s(strlit "op")(n2w op) ->
reached root start dispatcher s -> evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->
exists en t value,reached root start(hbody)en /\
state_frame en=state_frame s /\evaluate(hbody,en)=(Some(panSem.Return value),t) /\state_frame z=state_frame t.
Proof.
intros Route Fn C O At Run.
destruct Route as(n & R).
pose proof(reached_dispatch_route _ _ _ _ _ _ _ R O At)as Leaf.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Same & _);rewrite Same in Run.
destruct(call_then_return _ _ _ _ _ _ Run)as(vs & p & ls & sh & val & t & [= <-] & L & Body & Post).
assert(Tick:clock s<>0).
{ pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body) as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn [evaluate_body extra.OPT_MMAP] in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(fname)[](hbody)ls sh)by(exists [];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _ <-;reflexivity]].
Qed.
Lemma handler_exception_gen {F} root (start s z:state 64 F) op fname hbody exn:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf(fname)))) ->
FLOOKUP guest_table(fname)=Some([], (hbody,One)) -> code s=guest_table ->has_word s(strlit "op")(n2w op) ->
reached root start dispatcher s -> evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->
exists en t,reached root start(hbody)en /\
state_frame en=state_frame s /\evaluate(hbody,en)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t.
Proof.
intros Route Fn C O At Run.
destruct Route as(n & R).
pose proof(reached_dispatch_route _ _ _ _ _ _ _ R O At)as Leaf.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Same & _);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _)) in Run.
cbn [evaluate_body extra.OPT_MMAP] in Run;rewrite C in Run.
destruct(lookup_code (a:=64) guest_table (fname) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Entry:QJ.entry_call s(fname)[]p ls sh)by(exists [];rewrite C;auto).
assert(B:p=hbody).
{ assert(Look:lookup_code(code s)(fname)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look). }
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

 
Definition simple_ops:list N:=[71;49;59;63;60;84;93].
Definition simple_decl(op:N):decl 64:=match op with
|71=>guestFn_op_selfbalance|49=>guestFn_op_balance|59=>guestFn_op_extcodesize|63=>guestFn_op_extcodehash
|60=>guestFn_op_extcodecopy|84=>guestFn_op_sload|_=>guestFn_op_tstore end.
Definition simple_name(op:N):mlstring:=match op with
|71=>strlit "op_selfbalance"|49=>strlit "op_balance"|59=>strlit "op_extcodesize"|63=>strlit "op_extcodehash"
|60=>strlit "op_extcodecopy"|84=>strlit "op_sload"|_=>strlit "op_tstore" end.






Lemma simple_route op:List.In op simple_ops ->exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf(simple_name op))).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];eexists;reflexivity. Qed.
Lemma simple_fn op:List.In op simple_ops ->FLOOKUP guest_table(simple_name op)=Some([], (function_body(simple_decl op),One)).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.








 



 
End QEg.

Module QanQ.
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
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk Qah ProtectedGlobal QbK Qae.
Import QeH.
Import Qaj QeK Qiu QiA QiG QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5.
Import QdZ Qiv QbM Qjn QbC Qag.
Import Qir QiU Qht.

Import Qef QJa QKP.
Import QmO QgM.
Import QNM QN1.
Import QKX QN7 QKQ Qu2.
Import Qks QjJ Qsc.
Import QH2 Qmy Qwz Q1u QBf Qg1.
Import Qqd QacR QTC QAk QdP Qeg.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import QbS QaC Qcm Qlt QwQ Qca Qbz.
Import QcY.
Import QIi Qwk.
Import Qkd Qfc QEV QFX.
Import Qp7 Qeq Qaf Qav QbA QdF QbF.
Import QDb QJ0.
Import QIY QFY Qqn QjC Qnb QEW QpN.
Import QIr Qada Qaag Qx9 Qee Qff Qjt QfD QaT QaF.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Q3l QDa Qr5 Qct QnF.
Import Qrb QnS QbE.

Import Qa9 QGD QaP Qad Qdm.
Import QLC Qbf Qfm QiD Qh3 QuO Qc6.
Import QsZ Ql7 Qih Qro QpQ Qi0 Qam QIP QcQ Qiy.
Import Q4N Qx5 QkP QhB Qay Qdl QbD QiZ Qnw Qb1 Qdv Qai QG Qaa Qak QQ QaN.
Import Qul Qhf QFz.
Import SourceSemantics.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QaN QfP.
Import QuP QJ QHn.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QcV QaZ Q5S.

Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qg4 Qs6.
Import Qdl.

Import QDb.
Import Qlp QeH Qiv.
Import QdZ QIh QPh Qc6.
Import QOp QAS QH2 QBI.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QGD QpQ QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad QwD QAk Qeg Qct QdP QnF QiG Qmy Qa4.
Import QeK Qiu QaK.

Import QTC Qi0.
Import QLT QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk Qqd Qxq.

Import Q7e ProtectedGlobal QUK Q1m QXS Qzn QWn Q5L.
Import QiV QgD QIP Qiy Qro QIr Ql7 Qih.
Import QadL Qaai QaW Qb5 Qxl QIN QpA Qae QbP Qhx QdS Qbl Qbt Q5K Qach Q3J QyP Qgf QjZ Qa7 QbC QHO QiD QiZ Qnw Qh3 QEs QqO QAd Qjj.
Import Qig Qcq Qea QCa Qxe QP0 Qrb Qdm.
Import Q7o QaT QmC QFz Qee Qjt QLC QhB QfD Qac QpR Qhf.
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qwi ProtectedGlobal Qar QaX Qeh Qb2.
Import Qad6 Q8G Qcq.
Import QJw Qqj Qp6 Qac Qag QadG Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qafz QcQ Ql7 QdR Qqu Qaq Qi7 Qhe Qbs QLC.
Import Q2e QGd Qpr QnD Qpg QUg Qor QaP.
Import Qadv QoT Qex Qa4 QN QT QJ Qah Qcm QaK Qaa Qab Qan QZ1 Qqo.
Import QFz QafN QuH Qlm Qhf Qih QIP QQ Qk3.
Open Scope N_scope.
Import Qacj QqL QWV QacT QNx Qadw QmC Q3B QaT QrD Qbz QcP QaO Qul.
Import QcY Qbf QbO Qmq QiR QaB Qjf.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qank QPL QWo Q3B QmC.

Import Qao QU QJ QT QN QaB QQ Qac QFu QPg Qsr Qdk QbO QaT Qbf Qjf QBs Qaa Qdd QcY.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qbo Qdd QhJ QaG QhQ Qec QaR.
Import QiH Qco Qbk QbK.


Import Qgc Qel Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.

Import QJa QKP.

Import QNM QN1.
Import QN7.
Import Qks QjJ Qsc.

Import QacR.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qlt QwQ.

Import QIi Qwk.
Import Qkd Qfc QEV QFX.
Import Qp7 Qeq Qav.
Import QJ0.
Import QIY QFY Qqn QjC Qnb QEW QpN.
Import Qada Qaag Qx9 Qff.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qj6.
Import Q3l QDa.




Import QsZ.
Import Qb1 Qai.

Import Qdf Qdk Qhv.
Import Qgz Qcu.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QfP.
Import QuP QHn.


Import QTR QUx QhP.
Import Q4Z QgE Qi6 Qfo Qa9 QcS Qhl QaD Qkw Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV Qdt Q4Y Q1t QFn QB4 QrN QGG Q5J QIS QkN QpI Q5k.
Import QNb QjE QUr Qcg QUs Qsy QiN QGV QCv QsK QDi.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qg4 Qs6.


Import QDb.
Import Qlp Qiv.
Import QdZ QIh QPh.
Import QOp QAS QH2 QBI.
Import Qr5.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QGD QpQ Qam QiA Qwz Q1u QBf QwD QAk Qeg QdP QnF QiG Qmy.
Import QeK Qiu.

Import QTC Qi0.
Import QLT.
Import Qa3 QaS Qaw Qa2 QaH Qdh.
Import QKk Qqd Qxq.

Import Q7e QXS Qzn.
Import QiV QgD Qro QIr.
Import QadL Qaai Qxl QIN QpA Qae QbP Qhx QdS Qbl Q5K Qach Q3J QyP Qgf QjZ QbC QHO Qnw Qh3 QEs QAd Qjj.
Import Qig Qea QCa QP0 Qrb.
Import Q7o Qee Qjt QfD QpR.
Import Qqs Qg1 Qaj Qa1.
Import QU QY QhI Qc7 Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import QrZ QaL Qbu Qb6 Qce Qu1 Qa5 Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf QbE Qfv Qak QZ Qjl QbM Qqg QG QbS.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qkl Qbh Qbg QqM QvD Qwq Qef Qgh Qwi ProtectedGlobal Qar QaX Qeh Qb2.
Import Qad6 Q8G.
Import QJw Qqj Qp6 Qag QadG Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qafz QcQ QdR Qqu Qaq Qi7 Qhe Qbs QLC.
Import Q2e QGd Qpr QnD Qpg QUg Qor QaP.
Import Qadv QoT Qex Qa4 QN QT QJ Qah Qcm QaK Qaa Qab Qan QZ1 Qqo.
Import QFz QafN QuH Qlm Qhf Qih QIP QQ Qk3.
Import Qacj QqL QWV QacT QNx QmC Q3B QcP QaO Qul.
Import QcY QbO Qmq QiR QaB Qjf.
Import QmN QmK Qbt Qb5 Qtr QbD Qdl QaT QaF QaN.
Import QdF.
Import QVm Qbz Qi2 Qct Qc6 Qfm Qp9 Qc5 QDP QNG.
Import QkP QRh QE1 Qdm Ql7.
Import QwJ QiZ Qx5 Qbf Qiy QiD.
Import Qlo QFk QLw.
Import QuO Q4N QhB Qadw.
Import QI1 QFZ QrD QbF.
Import Q51 QWL QsE QaQ Qqy QEE.
Import QXT QMt.
Import Qaay QLD Qaz.
Import Qx6 QMC QxO Qcq Qay Qdv.
Import QzM QCC QyT.
Import QqO QqX.
Import Qxe.
Import QLY.
Import QHk.
Import Qanj QHr QQA.
Import Q5L QWn QUK Q1m Qa7 Qac.
Local Opaque guest_table guestAst evaluate dispatcher.


Import QhI Qrm QuR.
Import Qko Qhj.
Import Qfn.
Import Qce Qu1 Qa5 QeC Qcz Qeo QlS.
Import Qte.
Import Qu5 QvR Qv1 Qqg.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QqM QvD Qwq Qgh Qc5 Qwi Qar QaX Qeh Qb2.
Import Qad6 Q8G.
Import Quo.
Import QjA QaeE.
Import Qafz Qi7.
Import Q69.
Import Qab2.
Import QadG.
Import Qqk.

Import Qbo QbO Qdd QhJ QhQ Qec QaR.
Import QiH Qco Qbk QbK.


Import Qgc Qao Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.
Import QvO.
Import QCm.
Import QuD Qoz QsR.
Import Qlt Qca.
Import QcY.
Import QIi.
Import QEV QFX.
Import Qp7 Qdv Qai Qeq Qb1 QG Qaf Qav Qak QdF QbF.
Import QeB QoS.
Import QP6 QxJ.

Import QF6 Qua Qsp Qj0 Qiz Qax QiP QFW Qcn QcO.
Import QahY.
Import QahD QG5 Qhb.

Import QsB.
Import QFP QvY Qkn Qd7.
Import Qjl Qhe Qkl QaG QbM Qkd QwQ.

Import QfA QNC Qsr QkE.

Import QJw.
Import Qq3.

Import QrZ QmY Qa1 QrW QzA QDW.

Import QcP QaO Qtr.
Import Q2e QGd Qpr QnD QUg Qor.
Import Qadv QoT Qex Qah Qcm Qan QZ1 Qqo.
Import QuH.
Import Qadw.


Import Qld.
Import Qef QJa QKP.

Import QNM QN1.
Import QN7 Qwk.
Import Qks QjJ Qsc Qfc.

Import QacR.
Import QJ0.
Import QIY QFY Qqn QEW QpN.
Import Qada Qaag Qx9 Qff.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qj6.
Import Q3l QDa.



Import Qx5 QkP Qbf Qfm QuO.
Import QsZ.

Import QacT Q4N QafN QNx Qah1.
Import QAy QEZ Qqj.


Import Qul.
Import Qdf Qdk Qhv Qfv QaM.
Import Qgz.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QfP.
Import QuP QJ QHn.


Import QTR QUx QhP.
Import Q4Z QgE Qi6 Qfo Qaj QU Qaq QcS Qhl QaD QY Qa8 Qkw QaU QaB QN QT Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV Qdt Q4Y Q1t QFn QB4 QrN QGG Q5J QIS QkN QpI Q5k.
Import QNb QjE QUr Qcg QUs Qsy QiN QGV QCv QsK QDi.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qg4 Qs6.
Import Qdl QbD.

Import QDb.
Import Qlp Qiv.
Import QdZ QIh QPh Qc6 Qk3.
Import QOp QAS Qqs QH2 QBI Qc7.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ Qu2.
Import QKX QGD QpQ QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad QwD QAk Qeg QnF Qg1 QiG Qmy Qa4.
Import QeK Qiu.

Import QTC Qi0.
Import QLT QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk Qxq.

Import Q7e ProtectedGlobal QUK Q1m QWn Q5L.
Import QiV QIP Qiy Qro QIr Ql7 Qih.
Import QadL Qaai Qxl QIN Qae QbP Qat Qhx QQ Q5K Qach Q3J Qgf QjZ QbC QiZ Qnw Qh3 QAd Qjj.
Import QZ Qab Qaa QCa Qxe QP0 Qrb Qdm.
Import Q7o QaT QmC QFz Qee Qjt QLC QhB QfD Qac QpR QaN.
Import Qafy QahF Q8o QRx Qlm QrT.
Import QbE QnS.
Import Q9Y QaC QAJ Q7R QaW Qbz QdR Qel Qaby QnI Qrr QXS QHO.
Import QiD.

Import Qzn Qay Qcq QmK QmG QiK Qkz QEs QqO Qea Qbt QaI Qa9 QhG QpA Qig Qa7.
Import QFt Qp6.
Import Qaci Qhf Q6x Qqd.

Import MessageFields Qmg QtC QeH QGK QqG QdP QaK Qct.
Import QahG QgM Qh7 QagI.
Import Qnc Qyo QgD.
Import QyP QmN QaL Qb5.
Import Qo5 Qau QeT.
Import QdS Q8g QaeG QahN.

Import Qacj QqL QWV QPL Qcu QaA QbS Qbs Qbg.
Import QYm QjC Qnb Qqr Q2Y Qag Qbl Q4V QkS Qb6 Qjr.
Import QCJ Qbu.
Local Opaque guest_table guestAst evaluate dispatcher.


Import Qrm QuR.
Import Qko Qhj.
Import Qfn.
Import Qbu Qce Qu1 Qa5 QeC Qcz Qeo QlS.
Import Qte.
Import Qu5 QvR Qv1 Qqg.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QqM QvD Qwq Qgh Qc5 Qwi Qar QaX Qeh Qb2.
Import Qad6 Q8G.
Import Quo.
Import QjA QaeE.
Import Qafz Qi7.
Import Q69.
Import Qab2.
Import QadG.
Import Qqk.

Import Qdd QhJ QhQ Qec QaR.
Import QiH Qco Qbk.


Import Qgc Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.
Import QvO.
Import QCm.
Import QuD Qoz QsR.
Import Qlt Qca.

Import QIi.
Import QEV QFX.
Import Qp7 Qdv Qai Qeq Qb1 Qav Qak QdF.
Import QeB QoS.
Import QP6.

Import QF6 Qua Qsp Qj0 Qiz Qax QiP QFW Qcn QcO.
Import QahY.
Import QahD.

Import QsB.
Import QFP QvY Qkn Qd7.
Import Qjl Qhe Qkl QaG QwQ.

Import QfA QNC Qsr QkE.

Import QJw.
Import Qq3.

Import QrZ QmY Qa1.

Import QcP QaO Qtr.
Import Q2e QGd Qpr QnD QUg Qor.
Import Qadv QoT Qex QZ1 Qqo.
Import QuH.
Import Qadw.


Import Qld.
Import Qef QJa QKP.

Import QNM QN1.
Import QN7 Qwk.
Import Qks Qsc.

Import QacR.
Import QJ0.
Import QIY QFY Qqn QEW QpN.
Import Qada Qaag Qx9 Qff.
Import QEc QEi QDC QFs Qnd QFg Qj6.
Import Q3l QDa.



Import Qx5 QkP Qfm QuO.
Import QsZ.

Import QacT Q4N QafN QNx Qah1.
Import QAy QEZ Qqj.


Import Qul.
Import Qdk Qhv Qfv.
Import Qgz.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QfP.
Import QuP QHn.


Import QTR QUx QhP.
Import Q4Z QgE Qi6 Qfo QcS Qhl QaD Qa8 Qkw QaU Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV Qdt Q4Y Q1t QFn QB4 QrN QGG Q5J QIS QkN QpI Q5k.
Import QNb QjE QUr Qcg QUs Qsy QiN QGV QCv QsK QDi.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qg4 Qs6.


Import QDb.
Import Qlp Qiv.
Import QdZ QIh QPh Qk3.
Import QOp QAS Qqs QH2 QBI.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ Qu2.
Import QKX QGD QpQ QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad QwD QAk Qeg QnF Qg1 QiG Qmy.
Import QeK Qiu.

Import QTC Qi0.
Import QLT QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk Qxq.

Import Q7e QUK Q1m QWn Q5L.
Import QiV QIP Qiy Qro QIr Ql7 Qih.
Import QadL Qaai Qxl QIN Qae QbP Qat Qhx Q5K Qach Q3J Qgf QjZ QiZ Qnw Qh3 QAd Qjj.
Import QZ Qab QCa Qxe QP0 Qrb Qdm.
Import Q7o QmC QFz Qee Qjt QLC QhB QfD QpR QaN.
Import Qafy QahF Q8o QRx Qlm QrT.
Import QbE QnS.
Import Q9Y QAJ Q7R QdR Qel Qaby Qrr QXS QHO.
Import QiD.

Import Qzn Qay Qcq QmK QmG QiK Qkz QEs QqO Qea Qbt QaI Qa9 QhG QpA Qig Qa7.
Import QFt Qp6.
Import Qaci Qhf Q6x Qqd.

Import MessageFields Qmg QtC QeH QGK QqG QdP QaK Qct.
Import QahG QgM QYm Qh7 QagI.
Import Qnc Qyo QgD.
Import QCJ QyP QmN Qbl QaL Qb6.
Import Qo5 Qau QjC QeT Qnb Qqr Q2Y.
Import QdS QkS Q8g QaeG QahN Qjr.
Import Q4V.
Import Qacj QqL QWV QWo Qcu QaA Qbs Qbg.

Import QN QT QJ Qaf QU.
Import QpT.
Import QaM.
Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QY.
Import Qdf QDW Qao.
Import QrW Qhb QbS.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qac QaB.

Import Qa4.
Import Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj.
Import QFe QhI.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QaW QJf ProtectedGlobal QUw Qwd Q8A Q0x Qwc Qag Qdl QvW.

Import QPL Q6K.
Import Qahf QTM QY1.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qao5 Qm6 Q17 QaaO QPS.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Q4y Q2T Qm6 QEg.
Local Opaque guest_table guestAst evaluate dispatcher.


 
Definition simple2_ops:list N:=[85;255].
Definition simple2_decl(op:N):decl 64:=match op with 85=>guestFn_op_sstore |_=>guestFn_op_selfdestruct end.
Definition simple2_name(op:N):mlstring:=match op with 85=>strlit "op_sstore" |_=>strlit "op_selfdestruct" end.








Lemma simple2_route op:List.In op simple2_ops ->exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf(simple2_name op))).
Proof. intros[<-|[<-|[]]];eexists;reflexivity. Qed.
Lemma simple2_fn op:List.In op simple2_ops ->FLOOKUP guest_table(simple2_name op)=Some([], (function_body(simple2_decl op),One)).
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.





Lemma rj_store_keep2 {F}(x z o:state 64 F) root stack ev rec tail l bs tx msg fence first a e r:
slot_write[96;104]a e=true ->nested_frames root stack((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first x ->evaluate(panLang.Store a e,x)=(r,z) ->launch_flow r ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros Sq N(Lx & Cx & Ox) Run Flow.
pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(nested_frame_geometry _ _ _ N)as((Fe & _) & _).
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B0 & _).
refine(frame_keep x z o root stack ev rec tail l bs tx msg fence first N(proj2(store_keeps_bindings _ _ _ _ Run))D B0 _ Lx Cx Ox).
intros addr Aw;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j & J & E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.







 
End QanQ.

Module QamK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import QgM Qef Q76.
Import Qaok QaoH Qaol QeR QLm Qbq Qax Qame Qb5.
Import QYZ QOz Qaox Qxl Qct Qlp.
Import Qrb Qnw QiD QhB QnS QnF QRS Qbl QeP.
Import SourceSemantics.
Import QpK QarM Qaqy Q1d Qr6 QcW QhR Qnr QpA QapI QjC QaP Qak Qav Qah.


 
Import Q51 QWL QaqR.
 
Definition division_boundary2(f:mlstring):=division_boundary f ||bool_decide(f=strlit "u256_addmod") ||bool_decide(f=strlit "calculate_blob_gas_price").
Definition division_dispatch_check2 op:=opcode_effect_check division_boundary2 5 op.




Import QWL Qlo Qqd Q4h QfD Qjt QND Qdm QcW QmC QFu QaT.
 
Lemma arith_cell_writer2 input ctxt s0 k(s:state 64 HostMemory.HostMemory) ev rec a v ws site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
division_boundary2 f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros D start Root Fr Gap Cls Ws Fa B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold division_boundary2,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Stack|Div]|Mul]|Add]|Blob].
- exact(packet_stack_writer frame_dispatch_call s ev rec a v Ms Fr Gap Cls site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(function_body guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s(function_body guestFn_u256_divmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(initialized_arithmetic_frame input ctxt s0 k divide_words _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(path_code _ _(proj1 M)_ _ Root)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Ba & Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+ rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(function_body guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s(function_body guestFn_u256_mulmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(initialized_arithmetic_frame input ctxt s0 k multiply_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(path_code _ _(proj1 M)_ _ Root)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Ba & Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+ rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(function_body guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s(function_body guestFn_u256_addmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(initialized_arithmetic_frame input ctxt s0 k add_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(path_code _ _(proj1 M)_ _ Root)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Ba & Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+ rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(function_body guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s(function_body guestFn_calculate_blob_gas_price)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(initialized_arithmetic_frame input ctxt s0 k blob_price _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(path_code _ _(proj1 M)_ _ Root)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Ba & Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+ rewrite(Keep a Fa);exact Old.
Qed.


 
Theorem arith_dispatch_cell2 input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec a ws op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->division_dispatch_check2 op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->handler_outside ev rec a ->
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Check Fetch Fr Gap Cls Hand Ws Fa Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Body Good.
unfold division_dispatch_check2,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(checked_effects_sound frame_dispatch_call s P Transport _(checked_function_invocation _ _ P Transport division_boundary2
(fun site f args B H=>arith_cell_writer2 input ctxt s0 k s ev rec a(memory s a)ws site f args D Root Fr Gap Cls Ws Fa B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Lemma arith_place_writer2 input ctxt s0 k(s:state 64 HostMemory.HostMemory) ev rec l ws site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->
division_boundary2 f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s(fun x=>placeP x ev rec l)site f args.
Proof.
intros D start Root Fr Gap Ws B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold division_boundary2,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Stack|Div]|Mul]|Add]|Blob].
- exact(placement_stack_writer frame_dispatch_call s ev rec l Ms Fr Gap site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(function_body guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s(function_body guestFn_u256_divmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(initialized_arithmetic_frame input ctxt s0 k divide_words _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(path_code _ _(proj1 M)_ _ Root)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Pl & L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+ rewrite(scratch_frame_slots x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(function_body guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s(function_body guestFn_u256_mulmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(initialized_arithmetic_frame input ctxt s0 k multiply_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(path_code _ _(proj1 M)_ _ Root)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Pl & L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+ rewrite(scratch_frame_slots x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(function_body guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s(function_body guestFn_u256_addmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(initialized_arithmetic_frame input ctxt s0 k add_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(path_code _ _(proj1 M)_ _ Root)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Pl & L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+ rewrite(scratch_frame_slots x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(function_body guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s(function_body guestFn_calculate_blob_gas_price)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(initialized_arithmetic_frame input ctxt s0 k blob_price _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(path_code _ _(proj1 M)_ _ Root)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
destruct L as(W & Pl & L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+ rewrite(scratch_frame_slots x z ev Fr K 88 ltac:(lia));exact L88.
Qed.

Theorem arith_dispatch_place2 input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec l ws op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->division_dispatch_check2 op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->
placeP s ev rec l ->evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Check Fetch Fr Gap Ws Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>placeP x ev rec l).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Body Good.
unfold division_dispatch_check2,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(checked_effects_sound frame_dispatch_call s P Transport _(checked_function_invocation _ _ P Transport division_boundary2
(fun site f args B H=>arith_place_writer2 input ctxt s0 k s ev rec l ws site f args D Root Fr Gap Ws B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import QsE Qc0 Qvw QaQ Qhf Qiy Qh3 QcQ QEE.
 
Theorem arith_reserved2 input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->division_dispatch_check2 op=true ->priced_arithmetic_byte op=true ->
eval a frame_opcode_fetch=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(frame_dispatch_call,a)=(None,out) ->
(forall owns,runtime_tables_owning a bs tx msg fence first owns ->runtime_tables_owning out bs tx msg fence first owns) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call Tables C.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
destruct(initialized_dispatch_after_digits input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof C as(owns & Rt & _).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
rewrite Bs in B;injection B as <-.
change(w2n heap_limit)with scratchStart in Hi.
apply(active_cells_reserved a out root stack ev rec tail l bs tx msg fence first N Live Tables).
- exact(proj2(arithmetic_frame_banks input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
exact(arith_dispatch_cell2 input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hand W ltac:(lia)(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.

Import QpK Qr6 QcW QhR QcJ QjX QQ QG QN QT Qak Qav QJ Qad Qae.
Import Parameters.
Import QHu Qxl QOz Qel Qea QdZ Qlp Qaqx Qir QdP Qct QaW QpA QmC QY Qaq QZ Qbz Qbt Qab Qaa Qac Qag Qaj QaF Qao QU Qah ProtectedGlobal QaK QaT Qbf Qaf Qa4 QbO Qar QcY QaM Qbq Qb6 Qan.

Import QalK.
 
Theorem arith_interval_dispatch2 input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec op ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->division_dispatch_check2 op=true ->
eval s frame_opcode_fetch=Some(ValWord op) ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack s ev rec ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n ws+640<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Site Check Fetch Fr Rec Gap St Ws Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(dispatch_frame_interval s t ev rec _(w2n ws+640)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>catalog_interval s x ev rec(w2n ws+640)).
intros z r Run Good.
refine(checked_opcode_effects frame_dispatch_call s P
(fun x y D0 _ _=>catalog_interval_data s x y ev rec(w2n ws+640)D0)division_boundary2 _ Ms 5 op
(dispatch_entry s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx & Kx & Wx)Enter Body Flow.
unfold division_boundary2,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Basic|Div]|Mul]|Add]|Blob].
- destruct(stack_call_catalog_observation frame_dispatch_call s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(function_body guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached frame_dispatch_call s (function_body guestFn_u256_divmod) en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(initialized_arithmetic_frame input ctxt s0 k divide_words en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
assert(Field:forall off,off<=232 ->gas_cell u ev off=gas_cell x ev off).
{ intros off H;unfold gas_cell;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold active_child in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(function_body guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached frame_dispatch_call s (function_body guestFn_u256_mulmod) en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(initialized_arithmetic_frame input ctxt s0 k multiply_mod en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
assert(Field:forall off,off<=232 ->gas_cell u ev off=gas_cell x ev off).
{ intros off H;unfold gas_cell;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold active_child in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(function_body guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached frame_dispatch_call s (function_body guestFn_u256_addmod) en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(initialized_arithmetic_frame input ctxt s0 k add_mod en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
assert(Field:forall off,off<=232 ->gas_cell u ev off=gas_cell x ev off).
{ intros off H;unfold gas_cell;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold active_child in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(function_body guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached frame_dispatch_call s (function_body guestFn_calculate_blob_gas_price) en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(initialized_arithmetic_frame input ctxt s0 k blob_price en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G & ws' & Ws' & Sc & Keep).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as <-.
assert(Field:forall off,off<=232 ->gas_cell u ev off=gas_cell x ev off).
{ intros off H;unfold gas_cell;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold active_child in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.

Import QI1 Qro QIr Ql7 Qih QGD QAk Qi0 Qam QpQ.
 
Theorem arith_xinv2 input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->division_dispatch_check2 op=true ->priced_arithmetic_byte op=true ->
eval a frame_opcode_fetch=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(initialized_dispatch_after_digits input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
rewrite Bs in B;injection B as <-.
change(w2n heap_limit)with scratchStart in Hi.
destruct(arith_dispatch_place2 input ctxt s0 k a out ev rec l ws op D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(arith_interval_dispatch2 input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_ & Keys & Wint).
pose proof(proj2(arithmetic_frame_banks input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
 
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n ws+640<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X].
+ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
+ pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:kept_class ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(arith_dispatch_cell2 input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
Qed.

Import QLT Qhq QQQ Qar8 Qbh.
 
Lemma arith_runtime2 {F}(s t:state 64 F) bs tx msg fence first owns P lo:
runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning s bs tx msg fence first P ->
P(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,heap_ptr_at s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Low Kh BG TG Dom Be Keep.
pose proof(combine_runtime_regions s bs tx msg fence first owns P Ro Rp)as RU.
pose proof RU as(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Rest).
apply(runtime_table_restriction t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
apply(reserved_tables_across_layout_frame s t bs tx msg fence first hp hp _ RU H);
[unfold heap_ptr_at in *;rewrite Kh;exact H|exact A|lia|exact BG|exact TG|exact Dom|exact Be|].
intros old fresh warm B T W Gr a[C|[C|[C|(r & b & len & I & S & Cell)]]];apply(Keep hp H);unfold contained_word in *;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Stride & Live);destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Stride b len S)as(L & Size & End);try lia.
all:pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len(or_intror Pfx)S)as Away;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.

 
Theorem arith_reserved_witness2 input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->division_dispatch_check2 op=true ->priced_arithmetic_byte op=true ->
eval a frame_opcode_fetch=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(frame_dispatch_call,a)=(None,out) ->
(exists P,runtime_tables_owning a bs tx msg fence first P /\P(n2w 88)(w2n bs+80-88)) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P & Rp & Pfx) C.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(initialized_dispatch_after_digits input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in B;injection B as <-.
destruct(arith_interval_dispatch2 input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
apply(arith_reserved2 input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first D Site Check Priced Fetch M N Live Call);[|exact C].
intros owns Ro.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _).
change(w2n heap_limit)with scratchStart in Hi.
apply(arith_runtime2 a out bs tx msg fence first owns P(w2n ws+640)Ro Rp Pfx Fit);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros hp Hp x X Y;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-;exact(Wint x X ltac:(lia)).
Qed.
End QamK.

Module QamL.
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
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk Qah ProtectedGlobal QbK Qae.
Import QeH.
Import Qaj QeK Qiu QiA QiG QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5.
Import QdZ Qiv QbM Qjn QbC Qag.
Import Qir QiU Qht.

Import Qef QJa QKP.
Import QmO QgM.
Import QNM QN1.
Import QKX QN7 QKQ Qu2.
Import Qks QjJ Qsc.
Import QH2 Qmy Qwz Q1u QBf Qg1.
Import Qqd QacR QTC QAk QdP Qeg.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import QbS QaC Qcm Qlt QwQ Qca Qbz.
Import QcY.
Import QIi Qwk.
Import Qkd Qfc QEV QFX.
Import Qp7 Qeq Qaf Qav QbA QdF QbF.
Import QDb QJ0.
Import QIY QFY Qqn QjC Qnb QEW QpN.
Import QIr Qada Qaag Qx9 Qee Qff Qjt QfD QaT QaF.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Q3l QDa Qr5 Qct QnF.
Import Qrb QnS QbE.

Import Qa9 QGD QaP Qad Qdm.
Import QLC Qbf Qfm QiD Qh3 QuO Qc6.
Import QsZ Ql7 Qih Qro QpQ Qi0 Qam QIP QcQ Qiy.
Import Q4N Qx5 QkP QhB Qay Qdl QbD QiZ Qnw Qb1 Qdv Qai QG Qaa Qak QQ QaN.
Import Qul Qhf QFz.
Import SourceSemantics.
Import Qdf Qdk Qac Qat Qhv Qfv QaM.
Import QkN Qgz Qcu.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QaN QfP.
Import QuP QJ QHn.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qg4 Qs6.
Import Qdl.

Import QDb.
Import Qlp QeH Qiv.
Import QdZ QIh QPh Qc6.
Import QOp QAS QH2 QBI.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QGD QpQ QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad QwD QAk Qeg Qct QdP QnF QiG Qmy Qa4.
Import QeK Qiu QaK.

Import QTC Qi0.
Import QLT QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk Qqd Qxq.

Import Q7e ProtectedGlobal QUK Q1m QXS Qzn QWn Q5L.
Import QiV QgD QIP Qiy Qro QIr Ql7 Qih.
Import QadL Qaai QaW Qb5 Qxl QIN QpA Qae QbP Qhx QdS Qbl Qbt Q5K Qach Q3J QyP Qgf QjZ Qa7 QbC QHO QiD QiZ Qnw Qh3 QEs QqO QAd Qjj.
Import Qig Qcq Qea QCa Qxe QP0 Qrb Qdm.
Import Q7o QaT QmC QFz Qee Qjt QLC QhB QfD Qac QpR Qhf.
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qca.
Import QqM QvD Qwq Qgh Qwi QaX Qeh Qb2.
Import Qad6 Q8G.
Import Quo.
Import QjA QaeE.
Import Qafz Qi7.
Import Q2e QGd Qpr QUg Qor.
Import Qadv QoT.
Import QFz QuH Qk3.


Import Qank Q3B.
Import QBs Qdd.
Import QaN.
Import QdF.
Import QVm Qfm Qp9 Qc5 QDP QNG.
Import QRh QE1.
Import QwJ QiZ.
Import QFk QLw.

Import QFZ QrD.
Import Qqy.
Import QXT QMt.
Import Qaay QLD Qaz.
Import Qx6 QMC QxO Qdv.
Import QzM QCC QyT.
Import QqX.
Import Qxe.
Import QLY.
Import QHk.
Import Qanj QHr QQA.
Import Q5L QWn QUK Q1m.
Import Q69.
Import Qab2.
Import QadG.
Import Qpg QwD Qxq QZ1 Qqk Qqo QLC.

Import Qx5 QeB QoS Qu2.
Import QnD QP6.

Import QF6 Qua Qsp Qj0 Qiz QiP QFW Qcn QcO Qex.
Import QahY.
Import QahD.

Import QsB.
Import QFP QvY Qkn Qd7.
Import QuO Qqu Qjl Qhe Qkl Qsc QaG Qa8 QwQ.

Import QfA QNC Qsr Qdk QkE QaU.

Import QJw.
Import Qq3.

Import QrZ QmY Qa1.

Import QcP QaO Qtr.
Import QkP Qadw QIP.

Import Qs6 QNm QsK Que QNb QIq QcV QaD.

Import QacT Q4N QafN Qah1.
Import QAy QEZ Qqj.


Import Qul.
Import Qafy QahF Q8o QRx Qlm QrT.
Import QbE.
Import Q9Y QAJ Q7R QdR Qaby Qrr QXS QHO.


Import Qzn Qay Qcq QmK QmG QiK Qkz QEs QqO QhG Qig Qa7.
Import QFt Qp6.
Import Qaci Q6x.

Import MessageFields Qmg QtC QeH QGK QqG.
Import QahG Qh7 QagI.
Import Qnc Qyo QgD.
Import QyP QmN QaL.
Import Qo5 Qau QeT.
Import QdS Q8g QaeG QahN.


Import QYm Qnb Qqr Q2Y Q4V QkS Qjr.
Import QCJ Qbu.
Import Qacj QqL QWV QWo Qcu QaA Qbs Qbg.


Import QpT.

Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO.
Import Ql1 QrP QET.
Import QjM QlD.
Import QiO Qbp QEP.
Import Qdf QDW.
Import QrW Qhb QbS.
Import QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD.
Import QeV Qbc QbF QoN.
Import QgU.
Import QG8 Qmq QiR QjH.


Import Qbo Qno QbK Qkd.
Import Q3d QmZ.
Import QaaH.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV QmE Qc7 QjJ Qfc QaC.
Import QFe QhI.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QJf QUw Qwd Q8A Q0x Qwc Qdl QvW.

Import QPL Q6K.
Import Qahf QTM QY1.
Import Qao5 Q17 QaaO QPS.
Import Q4y Q2T Qm6 QEg.
Import Qeg QBI QhC QgV QAS QaI QaB Qa9.
Import QgM Qef Q76.
Import Qaok QaoH Qaol QeR QLm Qax Qame Qb5.
Import QYZ Qaox.
Import Qrb Qnw QiD QhB QnS QnF QRS Qbl QeP.
Import QarM Qaqy Q1d Qnr QapI QjC QaP.

Import Q51 QaqR.
Import QWL Qlo Qqd Q4h QfD Qjt QND Qdm QFu.
Import QsE Qc0 Qvw QaQ Qhf Qiy Qh3 QcQ QEE.
Import QpK Qr6 QcW QhR QcJ QjX QQ QG QN QT Qak Qav QJ Qad Qae.
Import QHu Qxl QOz Qel Qea QdZ Qlp Qaqx Qir QdP Qct QaW QpA QmC QY Qaq QZ Qbz Qbt Qab Qaa Qac Qag Qaj QaF Qao QU Qah ProtectedGlobal QaK QaT Qbf Qaf Qa4 QbO Qar QcY QaM Qbq Qb6 Qan.
Import QalK.
Import QI1 Qro QIr Ql7 Qih QGD QAk Qi0 Qam QpQ.
Import QLT Qhq QQQ Qar8 Qbh.
Import QanQ QamK QNx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Definition arith2_bytes:list N:=[8;74].
Lemma arith2_byte_checks(b:N):List.In b arith2_bytes ->
division_dispatch_check2(n2w b)=true /\priced_arithmetic_byte(n2w b)=true.
Proof. intros[<-|[<-|[]]];vm_compute;split;reflexivity. Qed.
End QamL.

Module QarP.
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
Import QvW Qb5 Qr3.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import QpW QoN.
Import Qcl Qow QaR Qcn Qau QeV Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qadv QUg QZ1 Qih Qpg QLC QoT Qaa Qab QaK Qaq Qad QaP Qcn QmC.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 



Import extra.
Import option.
Import QgT QU QbK Qaj QY.
Local Transparent evaluate.
 
Lemma snapshot_store_effect {F}(z x:state 64 F) rec w:
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->has_word z(strlit "snapshot")w ->
evaluate(snapshot_store,z)=(None,x) ->globals x=globals z /\forall a,a<>(rec+n2w 24)%w ->memory x a=memory z a.
Proof.
intros Cur Snap E;unfold snapshot_store in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
match type of E with context[eval ?u (gas_addr _ _)]=>rewrite(gas_address_eval u _ _ 24 Cur) in E end.
cbn [eval] in E;unfold has_word in Snap;rewrite Snap in E;cbn [ValWord flatten] in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem) as [m|] eqn:Store end;[|discriminate E].
injection E as <-.
split;[reflexivity|intros addr Sep];apply(misses_words_sound addr (rec+n2w 24)%w [Word w] (memaddrs z) (memory z) m);[split;[exact Sep|exact I]|exact Store].
Qed.
Local Opaque evaluate.

 
Theorem snapshot_packet {F}(z x:state 64 F) ev rec w:
mapped z ->mapped x ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->has_word z(strlit "snapshot")w ->
evaluate(snapshot_store,z)=(None,x) ->frame_record ev ->w2n rec+104<=w2n ev ->full_packet z ev rec ->
(forall a,owned_packet_cell z ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a /\w2n a<w2n ev)) ->
full_packet x ev rec /\(forall a,owned_packet_cell x ev a ->owned_packet_cell z ev a) /\
forall j,(j=8 \/j=88 \/j=232) ->memory x(ev+n2w j)%w=memory z(ev+n2w j)%w.
Proof.
intros Mz Mx Cur Snap Run Fr Gap Pk Where.
destruct(snapshot_store_effect z x rec w Cur Snap Run)as(G & Keep).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R24:w2n(rec+n2w 24)%w=w2n rec+24)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,owned_packet_cell z ev a ->memory x a=memory z a).
{ intros a A;apply Keep;intro E;subst a;destruct(Where _ A)as[E|[E|(Lo & _)]];
[apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by lia;lia|apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by lia;lia|rewrite R24 in Lo;lia]. }
split;[|split].
- apply(full_packet_frame z x ev rec Pk(mapped_addrs z x Mz Mx));[intros low L;unfold allocated_through in *;rewrite G;exact L|exact Kp].
- intros a A;exact(owned_cell_transfer z x ev rec a Pk Kp A).
- intros j J;apply Keep;intro E;apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by(destruct J as[->|[->| ->]];lia);destruct J as[->|[->| ->]];lia.
Qed.
End QarP.

Module Qbc1.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qan Qbt.
Import QwG QJc QJy Qg0 Qd4 Qaw QaJ Qcg Qar Qam Qbn Qca QaK.
Import Qbx QaA QfB QhH QaD Qaj.
Import Qarb QOk.
Import Q2b QaqO Qams.
Import Q3V Qcq QgD.
Import QL7 QL8 Qg2.
Import Qaz Qi5 QZV Qand QalW Qsl QhL Qast.
Import Q21 Qbzo Qa9d.
Theorem warm_address_handle_order {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:
frame_record child ->frame_record root ->mapped s ->message_setup_state s child rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->has_word s(strlit "addr")addr ->supported_warm_entry s child ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
ordered_message_handles t bs msg.
Proof.
intros Fr Root M Live Handles Addr Supported Run.
pose proof Live as(_ & _ & _ & _ & aa & bb & R & _).
pose proof(warm_account_setup s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Supported Run)as(_ & _ & _ & _ & a0 & b0 & Rt & _).
set(tab:=load_table(memory s)child 168)in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(scalar_frame_access s child 168 M Fr);[lia|reflexivity]).
pose proof(load_cell_word s child 168)as Slot.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(At:message_setup_state en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(message_setup_same s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_ & _ & _ & (Av & Sv) & a & b & Tables & Rest).
assert(Field:gas_cell en msg 152=Word tab)by(change(gas_cell s msg 152=Word tab);change(load_table(memory s)child 168=load_table(memory s)msg 152)in Av;unfold tab;rewrite Av;apply load_cell_word).
unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
apply(handles_data fin t bs msg(f_equal (@memory_globals _)FrT)).
exact(warm_set_keeps_handle_order en fin bs pl rows n bo arr tx log builder msg fence first tab addr (n2w 1) rv Tables Handles Field M eq_refl eq_refl eq_refl SetCall).
Qed.
End Qbc1.

Module QbW8.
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


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QwA QW1 QJt Qacv.
Import QG2 Qaow Qaic QgD Qcq.
Import QjU Qaom Qane.
Import Qbzl Q21 QbE Qaq.
Import Qa9d QSl QamI Qbc1.
Lemma original_warm_price_entry {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->price_entry_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
has_word s name(ev+n2w 240)%w ->evaluate(original_warm name,s)=(None,t) ->price_entry_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Root (Live & Ix & Handles) Word E.
pose proof(original_warm_returns s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Pen:message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
pose proof(masked_warm_entry en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr)as W.
assert(K:lookup_key en bs tx(ev+n2w 240)%w).
{ left;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart;lia. }
pose proof(warm_address_lookup_indexes en z ev rec root bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w rv Fr Root M Pen (lookup_indexes_data s en bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl) K Addr W Run)as(Iz & _).
pose proof(warm_address_handle_order en z ev rec root bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w rv Fr Root M Pen Handles Addr W Run)as Hz.
split;[exact Pt|split;[exact(lookup_indexes_data z t bs pl rows n bo arr tx log builder msg fence first Iz(f_equal (@memory_globals _) Frame)(f_equal (@memaddrs _ _) Frame)(f_equal (@be _ _) Frame))|exact(handles_data z t bs msg(f_equal (@memory_globals _)Frame) Hz)]].
Qed.
End QbW8.

Module Qawg.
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


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QwA QW1 QJt Qacv.
Import QG2 Qaow Qaic QgD Qcq.
Import QjU Qaom Qane.
Import Q9X Qid Qb6 Qbu QaF QQ.
Definition price_site(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost")|_=>false end.
Definition price_callees:=Eval vm_compute in grow_preparation 18(source_callees(setup_prefix 244)++source_callees(setup_prefix 250)).
Definition price_descendants f:=existsb(fun g=>bool_decide(f=g))price_callees.
Example price_spine_checked:forallb(excluded_entry price_site price_descendants)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition price_prefix op:=before_mark price_site(setup_prefix op).
Definition before_price_leaf op(p:prog 64):=arithmetic_read_only(arithmetic_reader 5)p ||match p with
|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=original_warm(masked_operand_name op))
|_=>false end.
Definition before_price_allow f:=arithmetic_reader 12 f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2").
Example price_prefix_checked op:op=244 \/op=250 ->
checked_binding_spine price_site price_descendants(setup_prefix op)=true /\
fallthrough_check(before_price_leaf op)before_price_allow(price_prefix op)=true /\
keeps_operand_on_descent(masked_operand_name op)(before_price_leaf op)(price_prefix op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity] end;auto. Qed.
End Qawg.

Module Qdis.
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


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QwA QW1 QJt Qacv.
Import QG2 Qaow Qaic QgD Qcq.
Import QjU Qaom Qane.
Import Qbzl Q21 QbE Qaq.
Import Qa9d QSl QamI Qbc1.
Import QbW8 Qawg Qbl.
Theorem before_price_entry {F} op(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let J:=fun x=>price_entry_state x ev rec root bs pl rows n bo arr tx log builder msg fence first in
J s ->has_word s(masked_operand_name op)(ev+n2w 240)%w ->evaluate(price_prefix op,s)=(None,t) ->J t.
Proof.
intros Op M Fr Root Geo J Js Word Run.
assert(Same:forall x y:state 64 F,state_frame y=state_frame x ->J x ->J y).
{ intros x y E;apply(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal (@memory_globals _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)). }
destruct(price_prefix_checked op Op)as(_ & Checked & Keeps).
refine(operand_leaf_check_sound (price_prefix op)s J (masked_operand_name op)(ev+n2w 240)%w Same (before_price_leaf op)before_price_allow _ _ _ Checked Keeps s t(reached_root _ _) Js Word Run).
- intros q Q x y At Px Key E;apply orb_true_iff in Q as[Read|Warm].
+ pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Read x y None (path_code _ _ (proj1 M) _ _ At) E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+ assert(Orig:q=original_warm(masked_operand_name op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;exact(original_warm_price_entry x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M At) Fr Root Px Key E).
- intros site f args Q Here x body ls rt rv y At Px Key Enter E.
unfold before_price_allow in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+ destruct Enter as(vs & _ & Look & _);pose proof(path_code _ _ (proj1 M) _ _ At)as C;rewrite C in Look.
pose proof(arithmetic_reader_sound 12 f Pure vs body ls rt Look (set_locals ls(dec_clock x)) y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+ apply bool_decide_spec in Charge;eapply gas_price_entry;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+ apply bool_decide_spec in Cost;eapply gas_price_entry;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
End Qdis.

Module QapN.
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


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QwA QW1 QJt Qacv.
Import QG2 Qaow Qaic QgD Qcq.
Import QjU Qaom Qane.
Import Qbzl Q21 QbE Qaq.
Import Qa9d QSl QamI Qbc1.
Import QbW8 Qawg Qbl.
Import Qdis Qb6 Q9X QHT.
Theorem reached_price_entry {F} op(s x:state 64 F) goal ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
price_entry_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->has_word s(masked_operand_name op)(ev+n2w 240)%w ->
reached(setup_prefix op)s goal x ->price_site goal=true ->price_entry_state x ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site price_descendants price_spine_checked _ (proj1(price_prefix_checked op Op)) s x goal (proj1 M) At Mark)as Path.
destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & Mem).
pose proof(before_price_entry op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(price_entry_data t x ev rec root bs pl rows n bo arr tx log builder msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QHT.reached_byte_order _ _ _ _ At)|exact Jt].
Qed.
End QapN.

Module QaqT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import Qb1 QJu QIH QjA.
Theorem indexed_driver_prefix {F}(s t:state 64 F)rv lower bs pl rows n bo arr tx log builder msg fence first:
let L:=fun u=>indexed_driver_live u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>lookup_handles u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->L s ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->~unmodified_root a ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(~indexed_opcode_case a op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
forall x,driver_prefix s x ->reached driver s frame_loop x /\ G x /\(enters_loop frame_guard x=true -> L (dec_clock x)).
Proof.
intros L G M Start Finish Other Run Time x Past.
assert(Lf:forall u v:state 64 F,state_frame v=state_frame u ->L u ->L v).
{ intros u v E (R & ev & rec & Fr & Low & Gap & Stack);split.
- exact(indexed_handles_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame v)ev rec);now rewrite E]]]. }
induction Past as [|u v Past IH On Iter].
- split;[apply reaches_frame_loop|];split.
+ exact(indexed_handles_frame s (initial_frames s) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (proj1 Start)).
+ intros _;exact(Lf s (dec_clock(initial_frames s)) eq_refl Start).
- destruct IH as(At & R & Live);destruct(frame_loop_enter u On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(source_work_total statement_steps frame_iteration (dec_clock u))as(j & W).
destruct(indexed_driver_iteration s lower bs pl rows n bo arr tx log builder msg fence first M Finish Other _ _ j Inside Iter W ltac:(lia) (Live On))as(Gv & Lv).
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter (or_introl eq_refl))]|].
split;[exact Gv|intro Next;exact(Lf v (dec_clock v) eq_refl (Lv Next))].
Qed.
End QaqT.

Module QbMp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qef QKP Qct.
Import QmO QgM.
Import Qjf QmN Qb6 Qbu QaL Qjr.
Import QiK Qqg QeK QJa Qca QQ QSj Qafq QtG Qaj QaC.
Import QgD Qcq.
Lemma operand_binding_buffer {F}(s t:state 64 F) key f args ev cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
binding_reaches s t key f args ->placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros Price M Fr Ev (vs & p & ls & sh & val & z & Args & Look & Run & ->) B.
set(en:=set_locals ls(dec_clock s))in *.
change(placed_frame_buffer z ev).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
exact(pop_buffer en z ev _ M Fr Ev Run Logic.I B).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(to_address_masked_writes en z ev val (proj1 M) Ev ltac:(lia) Run)as(Gl & Mem).
assert(Header:forall i,i<=232 ->gas_cell z ev i=gas_cell s ev i)by(intros;unfold gas_cell;apply Mem;left;rewrite frame_slot_offset by lia;lia).
apply(buffer_fields_transfer s z ev);[now rewrite Gl|intros j J;apply Header;unfold buffer_offset in J;intuition lia|exact B].
Qed.
End QbMp.

Module QcyJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qef QKP Qct.
Import QmO QgM.
Import Qjf QmN Qb6 Qbu QaL Qjr.
Import QiK Qqg QeK QJa QQ QSj Qafq QtG Qaj QaC.
Import QV7 Qat QeC.
Import Qca QYO Qba.
Import QwA QbMp Qcq.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem scanned_buffered_operands {F} fuel p root(start s t:state 64 F) ev rec ret tail n (bound:bool) bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
placed_frame_buffer s ev ->linked_frame_state s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->has_word s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
placed_frame_buffer u ev /\linked_frame_state u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\(scanned_to operand_name fuel p bound=true ->has_word u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac same_operands Scan s t:=injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- same_operands Scan s t.
- destruct p;try solve[same_operands Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn [scanned_to];cbn [scan_message_operands]in Scan;destruct(operand_binding_price f)as[cost|]eqn:Price;[|same_operands Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in * end.
lazymatch type of Site with reached _ _ (DecCall ?key _ _ ?es _) _=>assert(Bind:binding_reaches s mid key f es)by(exists vs,body,ls,rt,val,z;auto) end.
destruct(linked_operand_binding s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
pose proof(binding_tracks_to operand_name s mid ev bound _ f _ M (proj1(proj1 Live)) Bind Prev)as NextTo.
pose proof(operand_binding_buffer s mid _ f _ ev cost Price M Fr (proj1(proj1 Live)) Bind Buf)as Bmid.
destruct(IH rest mid last q consumed _ Next Mid Fr Bmid New At NextTo Body)as(u & fin & Reach & Eval & Data & Bu & Group & High & Gend & To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
End QcyJ.

Module QcyK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qef QKP Qct.
Import QmO QgM.
Import Qjf QmN Qb6 Qbu QaL Qjr.
Import QiK Qqg QeK QJa QQ QSj Qafq QtG Qaj QaC.
Import QV7 Qat QeC.
Import Qca QYO Qba.
Import QwA QbMp Qcq.
Import QjA.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem scanned_lookup_operands {F} fuel p root(start s t:state 64 F) ev rec ret tail n (bound:bool) bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
(placed_frame_buffer s ev /\lookup_handles s bs pl rows count bo arr tx log builder msg fence first) ->linked_frame_state s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->has_word s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
(placed_frame_buffer u ev /\lookup_handles u bs pl rows count bo arr tx log builder msg fence first) /\linked_frame_state u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\(scanned_to operand_name fuel p bound=true ->has_word u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac same_operands Scan s t:=injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- same_operands Scan s t.
- destruct p;try solve[same_operands Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn [scanned_to];cbn [scan_message_operands]in Scan;destruct(operand_binding_price f)as[cost|]eqn:Price;[|same_operands Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in * end.
lazymatch type of Site with reached _ _ (DecCall ?key _ _ ?es _) _=>assert(Bind:binding_reaches s mid key f es)by(exists vs,body,ls,rt,val,z;auto) end.
destruct(linked_operand_binding s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
pose proof(binding_tracks_to operand_name s mid ev bound _ f _ M (proj1(proj1 Live)) Bind Prev)as NextTo.
pose proof(operand_binding_buffer s mid _ f _ ev cost Price M Fr (proj1(proj1 Live)) Bind (proj1 Buf))as Bmid.
pose proof(operand_binding_lookup_handles s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr (proj1(proj1 Live)) Bind (proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr (conj Bmid Hmid) New At NextTo Body)as(u & fin & Reach & Eval & Data & Bu & Group & High & Gend & To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
Theorem tracked_lookup_operand_prefix {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->frame_record ev ->(placed_frame_buffer s ev /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first) ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(function_body(opcode_decl op),s)=(Some(panSem.Return ret),t) ->
exists u last,reached(function_body(opcode_decl op))s(operand_suffix op)u /\
evaluate(operand_suffix op,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
(placed_frame_buffer u ev /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first) /\linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\has_word u(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold operand_suffix,message_operands.
destruct(scan_message_operands 8(function_body(opcode_decl op)))as[q price]eqn:Cut;cbn.
destruct(scanned_lookup_operands (masked_operand_name op) 8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live (reached_root _ s) ltac:(discriminate) Run)as(u & last & R & E & Frame & Bu & G & Hi & Gl & Key).
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QcyK.

Module QcQW.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag QpV.
Import QzW QmN Qjf.
Import QwA.
Import QcyJ Qcq.
Import QjA QcyK.
Theorem tracked_lookup_root_live {F} op(s t:state 64 F) ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->frame_record root ->
(root=ev \/w2n ev+280<=w2n root) ->startup_stack s ev rec ->(placed_frame_buffer s ev /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first) ->child_message_links s ev msg ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first root a b ->
evaluate(function_body(opcode_decl op),s)=(Some(panSem.Return ret),t) ->
exists u last,reached(function_body(opcode_decl op))s(operand_suffix op)u /\
evaluate(operand_suffix op,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
has_word u(masked_operand_name op)(ev+n2w 240)%w /\(placed_frame_buffer u ev /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first) /\guest_arenas u /\child_arena u rec /\startup_stack u ev rec /\child_message_links u ev msg /\
linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(linked_memory_shared_child s bs pl rows n bo arr tx log builder msg fence first root ev a b G (proj1 Geo) Links)as Child.
destruct(tracked_lookup_operand_prefix op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M (proj1 Geo) Buf (conj Stack Child) Run)
as(u & last & R & Body & Eq & Bu & (St & New) & High & Gl & Key).
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h & f & top & Ptr & Ord);exists h,f,top;split;[unfold arena_pointers in *;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in *;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(above_frame_keeps_handles s u ev root High Fr Above)as(KeepA & KeepB).
assert(Share:child_message_links u root msg).
{ destruct G as(_ & (floor & A & B & _) & _);destruct New as(_ & (hp & Pa & Pb & _) & (At & Bt));unfold child_message_links;split;congruence. }
exact(linked_memory_shared_child u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QcQW.

Module QcbI.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QaK QnD QbQy Qhb MessageFields QdP Qc5 QgM.
Import QmO.
Import QtC QjA.
Lemma resume_indexed_stack {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:
reached root start after_open s ->mapped s ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first child a b ->
scalar_locals s(strlit "csnap"::resume_args) ->evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists en last out,reached root start(function_body guestFn_frame_start)en /\mapped en /\
startup_stack en child rec /\(lookup_handles en bs pl rows n bo arr tx log builder msg fence first /\linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child a b) /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return out),last) /\memory_globals t=memory_globals last /\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap (Ev & Cur & Empty & Stack) Ix G Keys Run.
destruct(resume_record_frame root start s t rec ret Site M Cur Keys Run)as(en & last & out & R & Me & Gl & _ & _ & Keep & Body & End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(Outside:forall addr,w2n addr<w2n rec \/w2n child<=w2n addr ->memory en addr=memory s addr).
{ intros addr Where;apply Keep;intros(off & Size & ->);rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Header:forall off,off<=272 ->memory en(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros;apply Outside;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(StackEn:startup_stack en child rec).
{ split;[unfold active_child in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & sp & cap & fp & top & Base & Height & Cap & Rest);exists base,sp,cap,fp,top.
unfold gas_cell in *;rewrite !Header by lia;rewrite Gl;auto. }
exists en,last,out;split;[exact R|split;[exact Me|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]].
split.
{ apply(lookup_handles_heap_words s en bs pl rows n bo arr tx log builder msg fence first Ix).
- intros;now rewrite Gl.
- now rewrite(reached_domain _ _ _ _ R),(reached_domain _ _ _ _ Site).
- now rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site).
- intros addr Bound;apply Outside;left;lia. }
apply(opened_shared_child_memory s en bs pl rows n bo arr tx log builder msg fence first child child a b G Fr).
- intros hp H;unfold heap_ptr_at in *;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- rewrite(reached_domain _ _ _ _ R),(reached_domain _ _ _ _ Site);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros addr Hi;apply Outside;left;lia.
- unfold load_table;rewrite Header by lia;reflexivity.
- unfold load_table;rewrite Header by lia;reflexivity.
Qed.
End QcbI.

Module QbHP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QX9 Q2r.
Import QaaN Qvp Qrc Qs2 Qr4 Qow Qff Qel QHC Qbt Qbl QeR Qan QdM Qee QbS QIV Qex.
Import Qqj Qbm3 QaM.
Definition creation_transfer_call(f:funname):=bool_decide(f=strlit "move_ether") || bool_decide(f=strlit "emit_transfer_log").
Local Example transfer_prefix_checked:invariant_check(arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f ||creation_transfer_call f)prologue_prefix=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_prologue_result {F}(en z:state 64 F) ev msg r (P:state 64 F->Prop):
mapped en ->active_child en ev ->memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=Word msg ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x,P x ->gas_cell x msg 104=Word(n2w 0)) ->
(forall site f args,creation_transfer_call f=true ->calls_here site f args ->
preserves_invocation prologue_prefix (prologue_entry en msg) P site f args) ->
P en ->evaluate(prologue,en)=(r,z) ->finish_or_error r ->P z.
Proof.
intros M Active Dom Link Move Code Actions Init Run Good.
pose proof(prologue_loads_message en ev msg Active Dom Link)as Read.
set(st:=prologue_entry en msg).
assert(Plan:preserves_phrase prologue_prefix st P prologue_prefix).
{ refine(mapped_invariant_check prologue_prefix st P _ _ prologue_prefix M Move _ _ transfer_prefix_checked).
- intros q Q x o y Here Px Ex Flow;pose proof(path_mapped _ _ _ _ (M:mapped st) Here)as Mx.
destruct(evaluate_invariants _ _ _ _ Ex)as(D & _ & B & _);refine(Move x y Mx _ D B Px).
exact(arithmetic_read_only_sound prologue_reads (@prologue_reader_sound F) q Q x y o (proj1 Mx) Ex).
- intros site f args K Here;apply orb_true_iff in K as[ReadFn|Write];[|exact(Actions site f args Write Here)].
intros x b ls rt o y Visit Px Enter Ex Flow.
pose proof(path_mapped _ _ _ _ (M:mapped st) Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
destruct(evaluate_invariants _ _ _ _ Ex)as(D & _ & B & _);refine(Move x y Mx _ D B Px).
exact(prologue_reader_sound f ReadFn vs b ls rt L (set_locals ls(dec_clock x)) y o (proj1 Mx) Ex). }
assert(Pst:P st)by(exact(Move en st M eq_refl eq_refl eq_refl Init)).
rewrite evaluate_eqn in Run;cbn [prologue function_body guestFn_frame_prologue body evaluate_body] in Run;
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;unfold gas_load,gas_addr in Read;rewrite Read in Run.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in Run.
change(match evaluate(Seq prologue_prefix prologue_dispatch,st)with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals en)(strlit "msg")))u)end=(r,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(prologue_prefix,st))as[[out|]mid]eqn:Prefix.
- injection Run as <- <-;pose proof(Plan st _ mid (reached_root _ _) Pst Prefix Good)as Pmid.
eapply(Move mid);[exact(mapped_preserved _ st _ _ Prefix M)|reflexivity|reflexivity|reflexivity|exact Pmid].
- pose proof(Plan st _ mid (reached_root _ _) Pst Prefix Logic.I)as Pmid.
destruct(evaluate(prologue_dispatch,mid))as[o last]eqn:Tail;injection Run as -> <-.
assert(Named:has_word mid(strlit "msg")msg)by(exact(framed_sound (strlit "msg") prologue_prefix eq_refl st mid _ Prefix Logic.I)).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
eapply(Move mid);[exact(mapped_preserved _ st _ _ Prefix M)|exact(no_code_dispatch_memory mid last msg r Named (Code mid Pmid) Tail)|exact D|exact B|exact Pmid].
Qed.
End QbHP.

Module Qb3F.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qatx Qfq QY Qad Qae.

Open Scope N_scope.

Theorem transfer_frame_log_storage {F}(s t:state 64 F) ev l hp stop (P Q:word 64->Prop):
frame_log_storage s ev l hp P ->heap_ptr_at t stop ->w2n hp<=w2n stop<=scratchStart ->
(forall a,Q a ->P a) ->
(forall off,off=0 \/off=8 \/off=16 ->gas_cell t l off=gas_cell s l off) ->
frame_log_storage t ev l stop Q.
Proof.
intros (data & n & cap & _ & _ & (Data & Len & Cap) & Shape & Bound & Low & High & End & Sep) Heap Room Sub Header.
exists data,n,cap;split;[exact Heap|split;[lia|split]].
- unfold vector_words;rewrite !Header by lia;auto.
- split;[exact Shape|split;[exact Bound|split;[exact Low|split;[exact High|split;[exact End|]]]]];intros a Own;specialize(Sep a(Sub a Own));lia.
Qed.
End Qb3F.

Module QcQX.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qaq QQ QN QT QU QY Qlt QZ Qff QfD Qca QbM Qs2 Qad QaG Qab Qatx Qb3F QaW Qah QeN Qbz QaK.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QSw Qfq.
Lemma startup_scratch_vector_frame {F}(s t:state 64 F) ev rec:
frame_record ev ->scratch_log_vector_from s ev (w2n rec+104) ->
(forall a,handler_outside ev rec a ->memory t a=memory s a) ->
scratch_log_vector_from t ev (w2n rec+104).
Proof.
intros Fr(l & data & n & cap & Field & Vec & Pos & Fit & Before & Span & End) Out.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(K:forall base off,(base=ev /\off=88) \/(base=l /\off<=16) ->
gas_cell t base off=gas_cell s base off).
{ intros base off Case;unfold gas_cell;apply Out;split.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Case as[(-> & ->)|(-> & Off)];cbn [List.In]in I;
repeat destruct I as[<-|I];try contradiction;
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Case as[(-> & ->)|(-> & Off)];
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists l,data,n,cap;rewrite(K ev 88 ltac:(auto));split;[exact Field|].
split;[unfold vector_words;rewrite !K by(right;split;[reflexivity|lia]);exact Vec|].
exact(conj Pos(conj Fit(conj Before(conj Span End)))).
Qed.
Theorem exception_scratch_vector {F}(s t:state 64 F) ev rec err rv:
mapped s ->empty_word s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratch_log_vector_from s ev (w2n rec+104) ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->scratch_log_vector_from t ev (w2n rec+104).
Proof.
intros M Empty Fr Ev Cur Live Err Run;apply(startup_scratch_vector_frame s t ev rec Fr Live);intros a Safe.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
destruct Live as(l & data & n & cap & _ & _ & _ & _ & Lo & Span & End).
exact(proj2(proj2(mapped_handler_cell s t ev rec err rv a _ M Empty (conj Ev(conj Cur eq_refl)) ltac:(lia) Cells Safe Err Run))).
Qed.
Import Qvp Qct.
Theorem tail_scratch_vector {F}(s t:state 64 F) ev rec rv:
frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratch_log_vector_from s ev (w2n rec+104) ->
evaluate(startup_tail,s)=(Some(panSem.Return rv),t) ->scratch_log_vector_from t ev (w2n rec+104).
Proof.
intros Fr Cur Live Run;apply(startup_scratch_vector_frame s t ev rec Fr Live);intros a Safe.
destruct(startup_tail_writes s t rec rv Cur Run)as(_ & [Equal|(_ & Keep)]);
[now rewrite Equal|exact(Keep a(proj2 Safe))].
Qed.
End QcQX.

Module QbiH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QX9 Q2r.
Import QaaN Qvp Qrc Qs2 Qr4 Qow Qff Qel QHC Qbt Qbl QeR Qan QdM Qee QbS QIV Qex.
Import QbHP QyN Qjt QfD.
Import QqG.
Import QSw QcQX.
Import Qa8.
Definition startup_observed_field(child a:word 64):=operand_stack_field child a \/a=(child+n2w 112)%w.
Lemma startup_field_offset child rec a:frame_record child ->w2n rec+104<=w2n child ->
startup_observed_field child a ->handler_outside child rec a /\w2n child<=w2n a.
Proof.
intros Fr Gap [Field| ->];[exact(operand_stack_field_offset child rec a Fr Gap Field)|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
split;[split|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i In Eq;apply(f_equal w2n)in Eq;cbn[List.In]in In;
repeat destruct In as[<-|In];try contradiction;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section RegisteredStart.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step := (registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition registered_start_sites(s:state 64 F) lower:=forall en,
reached (function_body guestFn_frame_start) s prologue en ->state_frame en=state_frame s ->
forall site f args x body ls rt r z,prologue_mutates f=true ->calls_here site f args ->
reached prologue en site x ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->lower<=clock z ->step x z.

Definition creation_start_sites(s:state 64 F) lower:=forall en,
reached (function_body guestFn_frame_start) s prologue en ->state_frame en=state_frame s ->
lower<=clock(snd(evaluate(prologue,en))) ->reg en ->
forall site f args x body ls rt r z,creation_transfer_call f=true ->calls_here site f args ->
reached prologue_prefix (prologue_entry en msg) site x ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->lower<=clock z ->reg x ->
(reg z /\forall a,watch a ->memory z a=memory x a) /\
forall owner rec,active_child en owner ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
scratch_log_vector_from z owner (w2n rec+104).

Theorem registered_start_with_vector(track:Prop)(s t:state 64 F) child rec ret lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet \/startup_observed_field child a) ->
active_child s child ->frame_record child ->empty_word s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->((registered_start_sites s lower /\ ~track) \/
(watch(msg+n2w 104)%w /\gas_cell s msg 104=Word(n2w 0) /\gas_cell s child 112=Word msg /\creation_start_sites s lower)) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->
(track ->scratch_log_vector_from s child (w2n rec+104)) ->
reg t /\ (forall a,watch a ->memory t a=memory s a) /\ (track ->scratch_log_vector_from t child (w2n rec+104)).
Proof.
intros M Owned Room Before Active Fr Empty Cur Low Gap Sites Run Time Init Seed.
assert(Scratch:forall q (x y:state 64 F) r,mapped x ->scratch_frame x y ->evaluate(q,x)=(r,y) ->
(forall w,startup_observed_field child w ->memory y w=memory x w) ->step x y).
{ intros q x y r Mx Foot Ex High R.
destruct(scratch_registered_step q x y r bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun w=>w2n w+8<=w2n packet) Mx Owned Room (fun _ H=>H) Foot Ex R)as(Ry & Words).
split;[exact Ry|intros w W;destruct(Before w W)as[B|B];[exact(Words w B)|exact(High w B)]]. }
set(Live:=fun x:state 64 F=>track ->scratch_log_vector_from x child (w2n rec+104)).
set(G:=fun x:state 64 F=>reg x /\ (forall a,watch a ->memory x a=memory s a) /\ Live x).
assert(Initial:G s)by(split;[exact Init|split;[reflexivity|exact Seed]]).
assert(Same:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W & V);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|intro T;exact(scratch_vector_same x y child _ (f_equal memory E)(V T))]. }
assert(Pass:forall x y,step x y ->(Live x ->Live y) ->G x ->G y).
{ intros x y Step Copy (R & W & V);destruct(Step R)as(End & Move);split;[exact End|split;[intros a A;exact(eq_trans(Move a A)(W a A))|exact(Copy V)]]. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->G x ->G y).
{ intros x y Mx Eq Dom Byte (R & W & V);pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
injection Eq as Mem Gl.
assert(H:table_heap_frame x y h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mx R Owned Room H _ _);now rewrite Gl|split;[intros;now rewrite Mem;apply W|intro T;exact(scratch_vector_same x y child _ Mem(V T))]]. }
destruct(frame_start_bound_result s t ret (proj1 M) Run)as(en & z & before & last & Entry & C & At & Path & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Men.
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->finish_or_error r ->G z).
{ intros r Ev Good;destruct Sites as[(Sites & Off)|(Watched & Zero & Link & Sites)].
2:{ assert(LinkEn:gas_cell en child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>gas_cell z child 112)Entry)Link)).
assert(Aen:active_child en child)by(change(active_child(state_frame en)child);now rewrite Entry).
assert(Den:memaddrs en(child+n2w 112)%w)by(exact(scalar_frame_access en child 112 Men Fr ltac:(lia) eq_refl)).
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en (Seq prologue_prefix prologue_dispatch)(prologue_entry en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(prologue_loads_message en child msg Aen Den LinkEn)|reflexivity]]. }
assert(Pre:reached prologue en prologue_prefix(prologue_entry en msg))by(eapply reached_child;[exact Both|constructor]).
refine(creation_prologue_result en z child msg r G Men Aen Den LinkEn Move _ _ (Same s en Entry Initial) Ev Good).
- intros x (_ & W & _);unfold gas_cell;rewrite(W _ Watched);exact Zero.
- intros site f args Q Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(reached_return_time _ _ _ _ At)as PrologueTime;rewrite Run in PrologueTime;cbn[snd]in PrologueTime.
pose proof(proj1 Px:reg x)as Rx.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Pre(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)))as Nested.
pose proof(reached_return_time _ _ _ _ Nested)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites en At Entry ltac:(lia) (proj1(Same s en Entry Initial)) site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia) Rx)as((Ry & Keep) & Logs).
split;[exact Ry|split;[intros a A;exact(eq_trans(Keep a A)(proj1(proj2 Px)a A))|]].
intros _;apply(Logs child rec Aen);rewrite(f_equal (@globals _ _) Entry:globals en=globals s);exact Cur. }
assert(Check:preserves_phrase prologue en G prologue).
{ refine(mapped_invariant_check prologue en G _ _ prologue Men Move _ _ reflected_prologue).
- intros q Q x o y Here Px Ex Flow;pose proof(path_mapped _ _ _ _ Men Here)as Mx.
destruct(evaluate_invariants _ _ _ _ Ex)as(D & _ & B & _);refine(Move x y Mx _ D B Px).
exact(arithmetic_read_only_sound prologue_reads (@prologue_reader_sound F) q Q x y o (proj1 Mx) Ex).
- intros site f args K Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(path_mapped _ _ _ _ Men Visit)as Mx;apply orb_true_iff in K as[Read|Write].
+ pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
destruct(evaluate_invariants _ _ _ _ Ex)as(D & _ & B & _);refine(Move x y Mx _ D B Px).
exact(prologue_reader_sound f Read vs b ls rt L (set_locals ls(dec_clock x)) y o (proj1 Mx) Ex).
+ apply(Pass x y);[|intros _ T;contradiction|exact Px]. apply(Sites en At Entry site f args x b ls rt o y Write Here Visit Enter Ex Flow).
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ At(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)))as T.
rewrite Run,Ex in T;cbn[snd]in T;lia. }
apply(Check en r z (reached_root _ _) (Same s en Entry Initial) Ev);destruct r;[exact Good|contradiction]. }
assert(Work:G before /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before).
{ destruct Path as[(v & Ev & Done & E)|(err & handler & Ev & Err & E & Hcode & Catch)].
- split;[exact(Same z before E (Body _ Ev Logic.I))|].
split;[rewrite(f_equal (@globals _ _) E:globals before=globals z),(proj2(prologue_active_globals en z _ C Ev)),(f_equal (@globals _ _) Entry:globals en=globals s);exact Cur|].
change(mapped(state_frame before));rewrite E;exact(mapped_preserved _ _ _ _ Ev Men).
- destruct(caught_handler_body handler before err Hcode Err Catch)as(v & ls & u & rv & _ & Arg & Hand & Res).
set(h:=set_locals ls(dec_clock handler))in *.
assert(Eh:state_frame h=state_frame z)by exact E.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite Eh;exact(mapped_preserved _ _ _ _ Ev Men)).
pose proof(prologue_active_globals en z _ C Ev)as(A & K).
assert(Ah:active_child h child)by(unfold active_child;rewrite(f_equal (@globals _ _) Eh:globals h=globals z),A,(f_equal (@globals _ _) Entry:globals en=globals s);exact Active).
assert(Kh:FLOOKUP(globals h)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eh:globals h=globals z),K,(f_equal (@globals _ _) Entry:globals en=globals s);exact Cur).
assert(Em:empty_word h)by(change(empty_word(state_frame h));rewrite Eh;refine(global_word_after _ en z _ _ _ Ev);change(empty_word(state_frame en));now rewrite Entry).
pose proof(exception_scratch_frame h u child rec v rv Mh Em Ah Kh Fr Low Gap Arg Hand)as Foot.
pose proof(proj2(exception_frame_keys h u child rec v rv startup_catalog_keys handler_catalog_keys Mh Em Ah Kh Fr Gap Arg Hand))as Keep.
split;[apply(Same u before Res);apply(Pass h u);[exact(Scratch _ h u _ Mh Foot Hand
(fun w W=>Keep w(proj1(startup_field_offset child rec w Fr Gap W))))|intros V H;exact(exception_scratch_vector h u child rec v rv Mh Em Fr Ah Kh (V H) Arg Hand)|exact(Same z h Eh(Body _ Ev eq_refl))]|].
split;[rewrite(f_equal (@globals _ _) Res:globals before=globals u);exact(proj1(proj2(handler_stops_pc h u child rec rv (proj1 Mh) Ah Kh Hand)))|].
change(mapped(state_frame before));rewrite Res;exact(mapped_preserved _ _ _ _ Hand Mh). }
destruct Work as(Gb & Kb & Mb);apply(Same last t End);apply(Pass before last);[|intros V H;exact(tail_scratch_vector before last child rec ret Fr Kb (V H) Tail)|exact Gb].
destruct(startup_tail_writes before last rec ret Kb Tail)as(Gl & Stores).
apply(Scratch startup_tail before last (Some(panSem.Return ret)) Mb);[|exact Tail|].
- split;[intros;now rewrite Gl|].
intros a LowA;destruct Stores as[E|(_ & Writes)];[now rewrite E|apply Writes;intro Eq;subst a].
destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
rewrite frame_slot_offset in LowA by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros w W;destruct Stores as[E|(_ & Keep)];[now rewrite E|exact(Keep w(proj2(proj1(startup_field_offset child rec w Fr Gap W))))].
Qed.






End RegisteredStart.
End QbiH.

Module QbkS.
Import QqG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qiz Qb7 QT Qd7 QcC Qax QiE QbR QhN Qbc QiP QcG QQ QcO Qat QgY Qex Qaf QJ QN Qj0 QFW QG Qis Qae.

Open Scope N_scope.

Import Qan.
Import QSY Qdv Qai Qay QbiH Qct QdP QaK QbS QbM Qaq QZ Qac Qrc Qah Qsp Qer QaR Qav Qaa QY.
Local Abbreviation startup:=(function_body guestFn_frame_start).
Local Example driver_arenas_checked:
forallb(excluded_entry driver_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry driver_mark init_only)(functions guestAst)=true /\
excludes_site driver_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example startup_checked:
excludes_site sp_unsafe neutral startup=true /\check_live false startup=true /\directly_safe startup /\
keeps_key(strlit "ev")leaves_frame_ptr startup=true /\keeps_key(strlit "cur_cont")leaves_frame_ptr startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Lemma startup_active_child {F}(en mid:state 64 F) child rv:
mapped en ->active_child en child ->evaluate(startup,en)=(Some(panSem.Return rv),mid) ->active_child mid child.
Proof.
intros M A Run;destruct startup_checked as(_ & _ & _ & Key & _).
exact(eq_trans(run_keeps_key _ _ (proj1 closed_active_frame)(startup,en)(proj1 M) Key _ _ Run) A).
Qed.
Lemma startup_continuation {F}(en mid:state 64 F) rec rv:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(startup,en)=(Some(panSem.Return rv),mid) ->
FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros M Cur Run;destruct startup_checked as(_ & _ & _ & _ & Key).
exact(eq_trans(run_keeps_key _ _ (proj2 closed_active_frame)(startup,en)(proj1 M) Key _ _ Run) Cur).
Qed.
Theorem start_driver_stack_layout {F}(start en mid head:state 64 F) lower child rec rv:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->lower<=clock head ->state_frame head=state_frame mid ->
mapped en ->startup_stack en child rec ->frame_record child ->scratchStart<=w2n rec ->
w2n rec+104<=w2n child ->evaluate(startup,en)=(Some(panSem.Return rv),mid) ->
(forall a,operand_stack_field child a ->memory mid a=memory en a) ->driver_stack_placed head.
Proof.
intros M Base U P Head Cut Frame Me (Active & Cur & Empty & base & sp & cap & fp & top & B & S & C & Size & Limit & Floor & Fit & Top & Fp & Lo & Order & Hi) Fr Low Gap Run Cells.
destruct driver_arenas_checked as(A & I & Init).
destruct(paired_source_arena driver_mark start head driver lower A I eq_refl eq_refl Init ltac:(intros tag;destruct tag;reflexivity)
ltac:(intros;reflexivity) M Base U P eq_refl Head Cut)as(h & fp1 & top1 & (_ & Fp1 & _) & Arenas).
destruct startup_checked as(No & Marks & Safe & Ke & Kc).
assert(Start:scratch_order(w2n child)(globals en))by(exists fp,top;auto).
destruct(cap_run startup en mid (w2n child) _ (proj1 Me) No Marks Safe Start Run Logic.I)as(fp2 & top2 & Fp2 & Top2 & Ordered).
pose proof(f_equal (@globals 64 F) Frame:globals head=globals mid)as G.
rewrite G in Fp1;rewrite Fp2 in Fp1;injection Fp1 as <-.
assert(Em:empty_word mid)by(exact(global_word_after _ en mid _ _ Empty Run)).
assert(W:forall i,List.In i [8;16;232] ->gas_cell mid child i=gas_cell en child i).
{ intros i In;apply Cells;exists i;auto. }
exists child,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(startup_stack(state_frame head)child rec);rewrite Frame;change(startup_stack mid child rec).
split;[unfold active_child;rewrite(run_keeps_key _ _ (proj1 closed_active_frame)(startup,en)(proj1 Me)Ke _ _ Run);exact Active|].
split;[rewrite(run_keeps_key _ _ (proj2 closed_active_frame)(startup,en)(proj1 Me)Kc _ _ Run);exact Cur|split;[exact Em|]].
exists base,sp,cap,fp2,top2;rewrite !W by(cbn;auto);unfold ordered_arenas in Arenas;intuition lia.
Qed.
End QbkS.

Module Qb3G.
Import QqG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qiz Qb7 QT Qd7 QcC Qax QiE QbR QhN Qbc QiP QcG QQ QcO Qat QgY Qex Qaf QJ QN Qj0 QFW QG Qis Qae.

Open Scope N_scope.

Import Qan.
Import QSY Qdv Qai Qay QbiH Qct QdP QaK QbS QbM Qaq QZ Qac Qrc Qah Qsp Qer QaR Qav Qaa QY.
Import QsB QGK QbkS QAy QEZ Qqj QdR QbE Qao.
Local Opaque evaluate guest_table guestAst.
Local Example child_start_cap:
excludes_site sp_unsafe neutral (function_body guestFn_frame_start)=true /\
check_live false (function_body guestFn_frame_start)=true /\directly_safe(function_body guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem initialized_quiet_start_stack input ctxt s0 k head last child rec ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) (function_body guestFn_frame_start) head ->
mapped head -> startup_stack head child rec -> frame_record child -> w2n rec+104<=w2n child ->
quiet_transfer head (load_table(memory head)child 112) ->
evaluate(function_body guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->
startup_stack last child rec.
Proof.
intros D Root M (Ev & Cur & Em & Placed) Fr Gap Quiet Run.
split;[exact(startup_active_child head last child ret M Ev Run)|split].
- exact(startup_continuation head last rec ret M Cur Run).
- split;[exact(global_word_after _ head last _ _ Em Run)|].
apply(placed_stack_from_fields head last child Placed).
+ intros a Field.
destruct(operand_stack_field_offset child rec a Fr Gap Field)as(Away & High).
refine(proj2(startup_protected_cell head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
set(msg:=QbE.load_table(memory head)child 112)in *.
assert(Ptr:gas_cell en child 112=panSem.Word msg).
{ change(gas_cell(state_frame en)child 112=panSem.Word msg);rewrite Frame;exact(QdR.load_cell_word head child 112). }
assert(Q:quiet_transfer en msg)by(change(quiet_transfer(state_frame en)msg);now rewrite Frame).
refine(initialized_quiet_prologue_observed input ctxt s0 k en child msg a r t D
(reached_trans _ _ _ _ _ _ Root Site) Active Fr _ _ Ptr Q Body Flow).
* exact(N.le_trans _ _ _ (proj1 Fr) High).
* destruct Field as(i & Off & Eq);right;exists i;split;[right|exact Eq].
destruct Off as[<-|[<-|[<-|[]]]];auto.
+ destruct Placed as(base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Floor & Order & Hi).
destruct child_start_cap as(Ex & Live & CapSafe).
assert(Init:scratch_order (w2n child)(globals head))by(exists fp,top;auto).
destruct(cap_run _ head last _ _ (proj1 M) Ex Live CapSafe Init Run Logic.I)
as(f & sp & Fptr & Sp & Range).
pose proof Fptr as Fpost.
change(FLOOKUP(globals last)frame_ptr_key=Some(ValWord f))in Fptr.
rewrite(unchanged_frame_pointer (function_body guestFn_frame_start) head last _ (proj1 M) eq_refl Run)in Fptr.
unfold frame_ptr_key in Fptr;rewrite Fp in Fptr;injection Fptr as <-.
exists fp,sp;intuition lia.
Qed.
End Qb3G.

Module QcyL.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QJw Qp6 Qqj.
Import Qad6 QcbI QJu QjA.
Theorem indexed_generic_start input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
lookup_handles s bs pl rows n bo arr tx log builder rootmsg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists head last out child cr,reached begin_generic s(function_body guestFn_frame_start)head /\
frame_record child /\w2n child+280<=w2n ev /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
lookup_handles head bs pl rows n bo arr tx log builder rootmsg fence first /\linked_frame_state head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b /\
evaluate(function_body guestFn_frame_start,head)=(Some(panSem.Return out),last) /\memory_globals t=memory_globals last /\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off [144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(quiet_generic_arguments s -> quiet_transfer head (load_table(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run.
destruct(indexed_generic_open input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(en & opened & child & _ & _ & Open & Active & Fr & SeparatedRanges & _ & _ & (cr & Low & Gap & Stack) & (Io & Rows) & ready & endcall & rv & After & AF & Scalars & Resumed & Last & HighReady & cm & Ptr & Csep & Room & Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(linked_frame_transfer opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF (conj Stack Rows))as(St & Gr).
destruct(resume_indexed_stack begin_generic s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site After))Fr Low Gap St (indexed_handles_frame opened ready bs pl rows n bo arr tx log builder rootmsg fence first AF Io) Gr Scalars Resumed)as(head & last & out & R & Map & S & (Ihead & Gout) & Body & End & HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj SeparatedRanges(conj Low(conj Gap(conj Ihead(conj(conj S Gout)(conj Body(conj(eq_trans Last End) _))))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:load_table(memory head)child 112=cm).
{ unfold load_table;rewrite HighHead.
- unfold gas_cell in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(upper_quiet_transfer ready head cm (w2n child) Room ltac:(lia));[rewrite(reached_domain _ _ _ _ R),(reached_domain _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End QcyL.

Module QcQY.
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
Import QT QN Qk3 Qbz Qlm Qay QG QJ QY Qaq.
Open Scope N_scope.
Import QQ Qak Qaf Qav Qaa Qan QbR Qcv Qcf QgR Qf2 Qax Qe6 QcC Qae Qad Qdc Qql Qah QuW QjA QKc Qdh Qap.

Local Abbreviation startup:=(function_body guestFn_frame_start).
Local Example start_heap_checks:
check_marks [] startup=true /\writes_other_heap startup=true /\
excludes_site mem_init_mark after_memory_init startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Theorem start_interval_lookup input ctxt s0 k head last out bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) startup head ->
lookup_handles head bs pl rows n bo arr tx log builder msg fence first ->
w2n sponge_frontier<=w2n bs ->
evaluate(startup,head)=(Some(panSem.Return out),last) ->
(forall hp,heap_ptr_at head hp ->w2n hp<=scratchStart ->
forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory head a) ->
lookup_handles last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D Site Ix Floor Run Words.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.declaration_base _ _ _ D).
pose proof(path_code _ _ (proj1 M) _ _ Site)as C.
destruct(lookup_layout_exists head bs pl rows n bo arr tx log builder msg fence first Ix)
as(hp & old & fresh & warm & (H & Al & Lim & BT & TF & FM & Top & End & _) & _).
destruct start_heap_checks as(Marks & Pure & No).
destruct(returning_marked_heap_floor startup head last (w2n hp) out C Marks Pure No
(ex_intro _ hp (conj H (conj (N.le_refl _) Lim))) Run)as(stop & Ptr & Span).
assert(Range:heap_in_range head).
{ exists hp;split;[exact H|split;[|exact(conj Lim Al)]].
change(w2n sponge_frontier)with 2701132496 in Floor;unfold sourceBase;lia. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base (source_release_marks start M Base)
(startup,head) Site Pure _ _ Run Logic.I (N.le_0_l _) Range)as(other & Ptr' & _ & _ & Align).
rewrite Ptr in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(lookup_handles_interval head last bs pl rows n bo arr tx log builder msg fence first hp stop
Ix H Ptr Align Span _ _ Dom Byte (Words hp H Lim)).
- exact(run_keeps_key _ _ (proj1 Qdc.block_pointer_after_init)(startup,head) C eq_refl _ _ Run).
- exact(run_keeps_key _ _ (proj1 Qql.message_transaction_pointer)(startup,head) C eq_refl _ _ Run).
Qed.
End QcQY.

Module QcQZ.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QJw Qp6 Qqj.
Import Qad6 QcbI QJu QjA.
Import Qb3G QcyL QGn.
 
Theorem indexed_quiet_generic_stack input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
lookup_handles s bs pl rows n bo arr tx log builder rootmsg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
quiet_generic_arguments s ->
exists head last out child cr,
reached begin_generic s(function_body guestFn_frame_start)head /\
frame_record child /\w2n child+280<=w2n ev /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
lookup_handles head bs pl rows n bo arr tx log builder rootmsg fence first /\
linked_frame_state head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b /\
quiet_transfer head (load_table(memory head)child 112) /\
evaluate(function_body guestFn_frame_start,head)=(Some(panSem.Return out),last) /\
memory_globals t=memory_globals last /\ startup_stack t child cr /\
(lookup_handles last bs pl rows n bo arr tx log builder rootmsg fence first ->
indexed_driver_live t bs pl rows n bo arr tx log builder rootmsg fence first).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run Q.
destruct(indexed_generic_start input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)
as(head & last & out & child & cr & R & Fr & Sep & Low & Gap & Ih & Live & Body & End & _ & Quiet).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
pose proof(initialized_quiet_start_stack input ctxt s0 k head last child cr out D At
(path_mapped _ _ _ _ M At) (proj1 Live) Fr Gap (Quiet Q) Body)as Placed.
pose proof(startup_stack_data last t child cr End Placed)as St.
exists head,last,out,child,cr.
split;[exact R|split;[exact Fr|split;[exact Sep|split;[exact Low|split;[exact Gap|]]]]].
split;[exact Ih|split;[exact Live|split;[exact(Quiet Q)|split;[exact Body|split;[exact End|split;[exact St|]]]]]].
intro Il;split;[|exists child,cr;auto].
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
pose proof(evaluate_invariants _ _ _ _ Body)as(Dl & _ & Bl & _).
apply(lookup_handles_data last t bs pl rows n bo arr tx log builder rootmsg fence first Il End).
- rewrite Dl,Dt,(reached_domain _ _ _ _ R);reflexivity.
- rewrite Bl,Bt,(reached_byte_order _ _ _ _ R);reflexivity.
Qed.
End QcQZ.

Module Qdit.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbl QT QU Qax QcO Qex Qag Qaf Qan QaqN QJ Qbt QN Qao.

Local Definition run_site (p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.

Local Definition dispatch_callees:=
Eval vm_compute in call_closure 5000 [](QcO.callees prologue_dispatch).
Local Definition dispatch_callee f:=existsb(fun k=>bool_decide(f=k))dispatch_callees.

Local Example dispatch_before_run_checked:
forallb(excluded_entry run_site dispatch_callee)(functions guestAst)=true /\
reached_prefix_check run_site dispatch_callee
(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem dispatch_before_run_memory {F}(en caller:state 64 F)site args:
code en=guest_table ->reached prologue_dispatch en site caller ->
calls_here site(strlit "run_precompile")args ->memory_globals caller=memory_globals en.
Proof.
intros Code Visit Called.
assert(Mark:run_site site=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
destruct dispatch_before_run_checked as(Closed & Prefix).
refine(reached_prefix_sound run_site dispatch_callee
(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue_dispatch en
(fun s=>memory_globals s=memory_globals en)
(fun s t Same Prior=>eq_trans Same Prior) _ _ Closed prologue_dispatch Prefix
en site caller Code(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
rewrite(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 3) p Pure u t outcome
(path_code _ _ Code _ _ At)Run);exact Prior.
- intros p f args0 Pure Called0 u body ls rt outcome t At Prior (vs & Args & Lookup & Tick) Run Flow.
pose proof(path_code _ _ Code _ _ At)as Cu;rewrite Cu in Lookup.
change(memory_globals t=memory_globals en).
rewrite(arithmetic_reader_sound 3 f Pure vs body ls rt Lookup (set_locals ls(dec_clock u))t outcome Cu Run).
exact Prior.
Qed.
End Qdit.

Module Qa9F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qao QeR Qbt Qag Qex QO0 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjv QKY Qxd Qaq Qah Qcm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qaj Qqj QY Q16 Qdit Qac QsB QaK QQ QbM QfD.

 
Definition precompile_word_at {F} (head:state 64 F) (a:word 64) :=
forall site s args ls rt r t,
reached (function_body guestFn_frame_start) head site s ->
calls_here site (strlit "run_precompile") args ->
QJ.entry_call s (strlit "run_precompile") args precompile_dispatch ls rt ->
memory_globals s=memory_globals head ->
evaluate(precompile_dispatch,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
memory t a=memory s a.

Lemma dispatch_word_at {F}(head mid last:state 64 F) a r:
code mid=guest_table ->
reached (function_body guestFn_frame_start) head prologue_dispatch mid ->
memory_globals mid=memory_globals head ->precompile_word_at head a ->
evaluate(prologue_dispatch,mid)=(r,last) ->launch_flow r ->
memory last a=memory mid a.
Proof.
intros C Site Data Word Run Flow.
set(P:=fun s:state 64 F=>memory s a=memory mid a).
assert(Same:forall s t,memory_globals t=memory_globals s ->P s ->P t).
{ intros s t E;unfold P;now rewrite(f_equal fst E:memory t=memory s). }
assert(Keep:preserves_phrase prologue_dispatch mid P prologue_dispatch).
{ refine(invariant_check_sound _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(read_only_sound _ index_allow_sound p Q s t rr (path_code _ _ C _ _ At) E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=path_code _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+ destruct Enter as(vs & _ & L & _);rewrite Cs in L;apply(Same s t);[|exact H].
exact(index_allow_sound _ Read _ _ _ _ L (set_locals ls(dec_clock s)) t rr Cs Body).
+ apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP guest_table(strlit "run_precompile")=Some([(strlit "idx",One)],(precompile_dispatch,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args precompile_dispatch ls rt)by(exists vs;auto).
pose proof(dispatch_before_run_memory mid s p args C At Here)as Before.
unfold P in *. rewrite(Word p s args ls rt rr t (reached_trans _ _ _ _ _ _ Site At)
Here Enter (eq_trans Before Data) Body Good);exact H. }
exact(Keep mid r last (reached_root _ _)eq_refl Run Flow).
Qed.

Theorem quiet_start_word_at {F}(head last:state 64 F) child rec ret a:
mapped head ->empty_word head ->active_child head child ->
FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->w2n rec+104<=w2n child ->handler_outside child rec a ->
quiet_transfer head (QbE.load_table(memory head)child 112) ->
precompile_word_at head a ->
evaluate(function_body guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->
memory last a=memory head a.
Proof.
intros M Em Ev Cur Fr Gap Away Quiet Word Run.
refine(proj2(startup_protected_cell head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
pose proof(path_code _ _ (proj1 M) _ _ Site)as C.
assert(Active:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
set(msg:=QbE.load_table(memory head)child 112)in *.
assert(Ptr:gas_cell en child 112=panSem.Word msg).
{ change(gas_cell(state_frame en)child 112=panSem.Word msg);rewrite Frame;exact(QdR.load_cell_word head child 112). }
assert(Q:quiet_transfer en msg)by(change(quiet_transfer(state_frame en)msg);now rewrite Frame).
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(quiet_prologue_dispatch en t child msg r C Active Ptr Q Good Body)as[(_ & Same)|(mid & final & Prefix & Msg & Same & Dispatch & End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(prologue_domains en t child msg r Active Ptr Body Good)as(Domain & _).
pose proof(prologue_loads_message en child msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en (Seq prologue_prefix prologue_dispatch)(prologue_entry en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached (function_body guestFn_frame_start) head prologue_dispatch mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory final).
rewrite(dispatch_word_at head mid final a r (path_code _ _ (proj1 M) _ _ Actual) Actual
(eq_trans Same (f_equal (@memory_globals _) Frame)) Word Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow || contradiction.
Qed.
End Qa9F.

Module Qbnz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qbl QT QU Qax QcO Qex Qag Qaf Qan QaqN QJ Qbt QN Qao.

Import Qjv Qlw QaM Qbc Qbq.

Local Definition names:=Eval vm_compute in call_closure 5000 [](QcO.callees precompile_dispatch).
Local Definition allow f:=existsb(fun k=>bool_decide(f=k))names.
Local Definition off:=excludes_site portable_precompile_call allow.

 
Local Definition guarded (p:prog 64):bool:=
match p with If _ (Seq _ (panLang.Return (panLang.Const _))) panLang.Skip=>true|_=>false end.
Local Fixpoint spine (p:prog 64):bool:=
if off p then true else match p with
| Seq a b=>spine a && spine b && (off b || guarded a)
| If _ a b=>spine a && spine b
| Call (Some(_,None)) f _=>allow f
| _=>false end.
Local Example checked:
forallb(excluded_entry portable_precompile_call allow)(functions guestAst)=true /\
spine precompile_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Lemma unchanged {F} p (s t:state 64 F):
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

Local Lemma origin {F} p:spine p=true ->forall(s:state 64 F) q t,
code s=guest_table ->reached p s q t ->portable_precompile_call q=true ->t=s.
Proof.
pose proof(proj1 checked)as Closed.
induction p;intros Check st site fin C At Mark;cbn[spine]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach _ _ Closed _ _ _ _ C Safe At);congruence];try discriminate Check;
destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try reflexivity;
pose proof(child_code _ _ _ _ C Edge)as Cu;
repeat rewrite andb_true_iff in Check.
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ rewrite(IHp2 R _ _ _ Cu Tail Mark).
apply orb_true_iff in Prefix as[Bad|Good].
* pose proof(excluded_reach _ _ Closed _ _ _ _ Cu Bad Tail);congruence.
* eapply unchanged;eassumption.
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst [handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Closed _ _ _ _ _ _ C E Check)as No end.
pose proof(excluded_reach _ _ Closed _ _ _ _ Cu No Tail);congruence.
Qed.

Theorem portable_call_origin {F}(en s:state 64 F)site f args:
code en=guest_table ->reached precompile_dispatch en site s ->calls_here site f args ->
portable_precompile f=true ->s=en.
Proof.
intros Code Visit Called Name.
refine(origin _ (proj2 checked) en site s Code Visit _).
destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Name.
Qed.
End Qbnz.

Module QbeN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Import QuE Qxx LinRel QbzN QaA5 Qc8 Qdy Qgf Qa7 Qmv QaW QyG Qaaj.

Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
 










 


 
Definition sg:exp 64:=Cmp asm.NotLower(kv "len")(Op asm.Add[kv "i";panLang.Const(n2w 64)]).






















Definition SP {F}(nw:word 64)(u:state 64 F):=
(forall v,FLOOKUP(locals u)(strlit "i")=Some v ->exists w,v=ValWord w /\w2n w<=w2n nw) /\
(forall v,FLOOKUP(locals u)(strlit "rem")=Some v ->exists w,v=ValWord w /\w2n w<64) /\
(forall v,FLOOKUP(locals u)(strlit "total")=Some v ->v=ValWord(n2w 64) \/v=ValWord(n2w 128)) /\
FLOOKUP(locals u)(strlit "len")=Some(ValWord nw).
Lemma SP_locals {F} nw(s u:state 64 F):locals u=locals s ->SP nw s ->SP nw u.
Proof. intros L;unfold SP;rewrite L;exact(fun x=>x). Qed.
















Definition SI {F} nw(q:prog 64)(u:state 64 F):=SP nw u /\(is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+64).








Example s_decl:FLOOKUP guest_table(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_sha256,One)).
Proof. vm_compute;reflexivity. Qed.


 
End QbeN.

Module Qbp1.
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
Import QT QN Qk3 Qbz Qlm Qay QG QJ QY Qaq.
Open Scope N_scope.
Import Qai QaK Qef Qc5 QyI QdR QbE.
Import Qac Qp6.
Import QpV Qaa Qag Qab QQ Qak Qa9F Qct QgM QaH Qqj.

Import Qbnz Q1l QaG Qjv Qlw QqN Qa4 Qan QiS QB1 QaP Qaf Qad Qc8.


Import Qbep Qb3d Qts QtH Qap QbeN Qaaj QeT QU Qae Qbo Qa7 Qzk Qhk QwO QkI Qya QZ Qaj.
Local Opaque evaluate guest_table.

Local Example quiet_sha:evm_quiet_fn(strlit "sha256")=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem sha_older_invocation {F}(s:state 64 F) src len dst body ls rt out a:
mapped s ->sha_globals s sha_state_address sha_pad_address ->
QJ.entry_call s(strlit "sha256")[src;len;dst]body ls rt ->
eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
w2n sponge_frontier<=w2n a ->w2n a+8<=w2n out ->
invocation_cell_post a s body ls.
Proof.
intros M G Call D Fit Above Below r t Run Flow.
pose proof(quiet_callee _ _ _ _ _ _ (proj1 M) Call quiet_sha)as Free.
destruct r as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(evm_free_sound (body,set_locals ls(dec_clock s))(proj1 M) Free _ _ Run payload eq_refl). }
pose proof Call as(vs & Args & _).
destruct(Qaaj.entry3 s _ _ _ _ _ _ _ _ _ _ (proj1 M) s_decl Args Call)
as(p & n & o & -> & -> & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval s src)in Args;[|discriminate Args];destruct(eval s len)in Args;[|discriminate Args].
injection Args as _ _ Eq;subst o.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
assert(L:has_word en(strlit "len")n)by reflexivity.
pose proof(returning_sha256_length en t n ret L Run)as Bound.
assert(N:has_word en(strlit "len")(n2w(w2n n)))by(rewrite n2w_w2n;exact L).
destruct(sha256_frame en t sha_state_address sha_pad_address out(w2n n)ret M G eq_refl N Bound
ltac:(vm_compute;discriminate) ltac:(vm_compute;reflexivity) Fit Run)as(_ & Frame).
apply Frame;destruct sha_buffers_before_sponge as(A & B).
unfold sha_outside,outside_bytes;repeat split;[right;lia|right;lia|left;exact Below].
Qed.
End Qbp1.

Module QcQ0.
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
Import QT QN Qk3 Qbz Qlm Qay QG QJ QY Qaq.
Open Scope N_scope.
Import Qai QaK Qef Qc5 QyI QdR QbE.
Import Qac Qp6.
Import QpV Qaa Qag Qab QQ Qak Qa9F Qct QgM QaH Qqj.

Import Qbnz Q1l QaG Qjv Qlw QqN Qa4 Qan QiS QB1 QaP Qaf Qad Qc8.


Import Qbep Qb3d Qts QtH Qap QbeN Qaaj QeT QU Qae Qbo Qa7 Qzk Qhk QwO QkI Qya QZ Qaj.
Local Opaque evaluate guest_table.

Import QkA QlH Qdy Qmv Qbl Qbp1.
Local Definition pre_sha:=function_body guestFn_pre_sha256.

Definition sha_alloc_floor {F}(en:state 64 F) low:Prop:=
forall z y sh xs tail,
reached pre_sha en (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp,heap_ptr_at z hp /\ low<=w2n hp<=scratchStart.

Lemma sha_alloc_result {F}(s t:state 64 F) body ls rt v hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=scratchStart ->
QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 32)]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
v=ValWord hp /\w2n hp+32<=dimword 64.
Proof.
intros C Ptr High (vs & [= <-] & L & _) E.
assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
destruct(heap_alloc_return entry t (n2w 32) v C eq_refl E)as(p & P & Size & Fit & V & _).
change(heap_ptr_at s p)in P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
split;[exact V|assert(Room:scratchStart+32<=dimword 64)by(vm_compute;discriminate);lia].
Qed.

Theorem sha_output_at {F}(en s:state 64 F) low site args:
code en=guest_table ->sha_alloc_floor en low ->lreach pre_sha en site s ->
calls_here site(strlit "sha256")args ->
exists out,has_word s(strlit "out")out /\low<=w2n out /\w2n out+32<=dimword 64.
Proof.
intros C Floor R Here.
destruct(lreach_dec_inv _ _ _ _ _ _ _ R)as[(-> & _)|(v & E & Sh & A)];[contradiction|].
destruct(lreach_dec_inv _ _ _ _ _ _ _ A)as[(-> & _)|(v1 & E1 & Sh1 & B)];[contradiction|].
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ B)as[(-> & _)|(bd & ls & rt & val & u & Enter & Run & Sv & Sr & SeqAt)];[destruct Here as[Bad _];discriminate Bad|].
destruct(lreach_seq_inv _ _ _ _ _ SeqAt)as[(-> & _)|[Left|(m & Pay & Alloc)]];[contradiction| |].
{ pose proof(lreach_sub _ _ _ _ Left)as[<-|[]];destruct Here as[Bad _];discriminate Bad. }
assert(Seen:reached pre_sha en (DecCall(strlit "out")One(strlit "alloc")[panLang.Const(n2w 32)]
(match function_body guestFn_pre_sha256 with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ rest))))=>rest|_=>panLang.Skip end)) m).
{ apply lreach_reached;eapply lrs;[|apply l_seqr;exact Pay].
eapply lrs;[|eapply l_cont;[exact Enter|exact Run|exact Sv|exact Sr]].
eapply lrs;[|eapply l_dec;[exact E1|exact Sh1]].
eapply lrs;[apply lr0|eapply l_dec;[exact E|exact Sh]]. }
destruct(Floor _ _ _ _ _ Seen)as(hp & Ptr & Low & High).
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Alloc)as[(-> & _)|(ab & al & ar & ret & fin & Ent & Eval & _ & _ & Tail)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(sha_alloc_result m fin ab al ar ret hp (path_code _ _ C _ _ Seen) Ptr High Ent Eval)as(-> & Fit).
exists hp;split;[|auto].
unfold has_word;lazymatch type of Tail with lreach ?root _ _ _=>rewrite(lreach_lkeep(strlit "out") root _ _ _ ltac:(vm_compute;reflexivity) Tail)end;reflexivity.
Qed.
End QcQ0.

Module Qa63.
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
Import QT QN Qk3 Qbz Qlm Qay QG QJ QY Qaq.
Open Scope N_scope.
Import Qai QaK Qef Qc5 QyI QdR QbE.
Import Qac Qp6.
Import QpV Qaa Qag Qab QQ Qak Qa9F Qct QgM QaH Qqj.

Import Qbnz Q1l QaG Qjv Qlw QqN Qa4 Qan QiS QB1 QaP Qaf Qad Qc8.


Import Qbep Qb3d Qts QtH Qap QbeN Qaaj QeT QU Qae Qbo Qa7 Qzk Qhk QwO QkI Qya QZ Qaj.
Local Opaque evaluate guest_table.

Import QkA QlH Qdy Qmv Qbl Qbp1 QcQ0.
Local Definition pre_sha:=function_body guestFn_pre_sha256.

Local Lemma direct {F} root (start:state 64 F) b en p s:
act (fun _=>true) root start b en p s ->lreach root start p s.
Proof. induction 1;[assumption|discriminate]. Qed.

Theorem pre_sha_older {F}(caller:state 64 F) args ls rt ev a low:
mapped caller ->sha_globals caller sha_state_address sha_pad_address ->
QJ.entry_call caller(strlit "pre_sha256")args pre_sha ls rt ->
active_child caller ev ->frame_record ev ->w2n a<w2n ev ->
w2n sponge_frontier<=w2n a ->w2n a+8<=low ->
sha_alloc_floor (set_locals ls(dec_clock caller)) low ->
invocation_cell_post a caller pre_sha ls.
Proof.
intros M G Enter Active Fr Below Above Bound Floor r t Run Flow.
pose proof(proj1 M)as C.
assert(Name:portable_precompile(strlit "pre_sha256")=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller))in *.
refine(activation_keeps_cell (fun _=>true) pre_sha en a C
(checked_callee _ _ _ _ _ _ C Enter)
(portable_precompile_handlers _ _ _ _ _ _ C Name Enter) _ _ r t Run _).
- intros b be p s At.
pose proof(lreach_sub _ _ _ _(direct _ _ _ _ _ _ At))as I.
cbn[pre_sha function_body guestFn_pre_sha256 body subs app]in I.
repeat(destruct I as[<-|I];[try exact Logic.I|]);[..|destruct I].
all:intros dst v Addr Value;refine(portable_precompile_ev_store caller s _ _ _ _ _ _ _ _ dst v ev a
C Name Enter Active (act_reached _ _ _ _ _ _ _ At) Fr (or_introl Below) _ Addr Value);reflexivity.
- intros b be p s f actual bd als art At Called _ Invoke.
pose proof(direct _ _ _ _ _ _ At)as R.
pose proof(lreach_code pre_sha en _ _ C R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I.
cbn[pre_sha function_body guestFn_pre_sha256 body subs app]in I.
repeat(destruct I as[<-|I];[cbn[calls_here]in Called;try contradiction|]);[..|destruct I].
all:pose proof Called as Site;destruct Called as[<- <-].
+ intros res last Eval _;destruct Invoke as(vs & _ & L & _);rewrite Cs in L.
exact(f_equal(fun x=>fst x a)(arithmetic_reader_sound 3 (strlit "words_of")
ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals als(dec_clock s)) last res Cs Eval)).
+ pose proof(portable_precompile_keeps_active _ _ _ _ _ _ ev C Name Enter Active _ _
(act_reached _ _ _ _ _ _ _ At))as Current.
intros res last Eval Kind.
refine(charge_gas_keeps_cell s last _ bd als art res ev Cs Current Invoke Eval Kind a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq
by(destruct Fr as(_ & Roof & _);unfold scratchEnd in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+ intros res last Eval _;exact(heap_helper_keeps_cell s last (strlit "alloc") _ _ _ _ _ Cs
ltac:(vm_compute;reflexivity) Invoke Eval a).
+ destruct(sha_output_at en s low _ _ C Floor R (conj eq_refl eq_refl))as(out & L & Low & Fit).
refine(sha_older_invocation s _ _ _ bd als art out a (path_mapped pre_sha en _ _ M (lreach_reached _ _ _ _ R))
_ Invoke L Fit Above ltac:(lia)).
destruct G as(Gs & Gp);split.
* rewrite(lreach_gkeep(strlit "sha_st")12 pre_sha en _ _ C ltac:(vm_compute;reflexivity) R);exact Gs.
* rewrite(lreach_gkeep(strlit "sha_pad")12 pre_sha en _ _ C ltac:(vm_compute;reflexivity) R);exact Gp.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End Qa63.

Module Qdiu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ Qah QvU QmX QiS.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QcP6 QaJd Qcy QU Qa1 Qts QaA QaU QaZ Qau QcM QmG QbQ Qdb Qa9 Qls Qes Qgf Qx4 QZ Qah QmX QdG.
Import QcxQ.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QBR.
 
Theorem rmd_out_outside {F}(s t:state 64 F)o i:
code s=guest_table ->has_word s(strlit "out")o ->has_word s(strlit "i")(n2w i) ->i<=5 ->w2n o+20<=dimword 64 ->
evaluate(rmd_out,s)=(None,t) ->forall a:word 64,(w2n a+8<=w2n o \/ w2n o+20<=w2n a) ->memory t a=memory s a.
Proof.
remember(5-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i -> C O I Le Fit E.
assert(G:eval s(Cmp asm.Less(loc "i")(Const(n2w 5)))=Some(ValWord(if i<?5 then n2w 1 else n2w 0))).
{ cbn[eval loc];unfold has_word in I;rewrite I;cbn[asm.word_cmp ValWord];rewrite small_lt by lia;destruct(i<?5);reflexivity. }
unfold rmd_out in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(N.ltb_spec i 5)as[More|Done].
2:{ injection E as <-;intros a _;reflexivity. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(rmd_out_step,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(byte_flow_sound rmd_out_step eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(seq_done _ _ _ _ Row)as(v & Call & Inc).
assert(D:eval s(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w)).
{ unfold has_word in O,I;cbn[eval loc extra.OPT_MMAP];rewrite O,I;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(W4:w2n(o+(n2w i*n2w 4))%w=w2n o+4*i).
{ assert(Mi:w2n(n2w i:word 64)=i) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd;rewrite wmul_small;rewrite ?Mi;change(w2n(n2w 4:word 64))with 4;try lia. }
destruct(scalar_writer_range _ _ _ _ _ little_word_decl ltac:(discriminate) st_le32_range F(dec_clock s)v _ _ _ C(D:eval(dec_clock s)(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w)) ltac:(rewrite W4;lia) Call)as(L & Wv).
assert(Iv:has_word v(strlit "i")(n2w i))by(unfold has_word;rewrite L;exact I).
destruct(assignment_state _ _ _ _ Inc)as(y & Add & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in Add;injection Add as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))v)in *.
assert(On:has_word next(strlit "out")o) by(unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _) as[Q|_];[discriminate Q|exact O]).
pose proof(IH(5-(i+1))ltac:(lia)next(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)On eq_refl ltac:(lia)Fit E)as Wt.
intros a Ba;change(memory t a=memory s a);rewrite(Wt a Ba);change(memory v a=memory(dec_clock s)a);apply Wv;rewrite W4;lia.
Qed.
Definition rmd_separate(a h x pad o:word 64):=w2n h+40<=w2n a /\w2n x+128<=w2n a /\w2n pad+128<=w2n a /\(w2n a+8<=w2n o \/ w2n o+20<=w2n a).

Lemma rmd_final_outside {F}(s t:state 64 F)h x pad o total ret:
code s=guest_table ->rmd_globals s h x pad ->has_word s(strlit "total")(n2w total) ->has_word s(strlit "out")o ->
(total=64 \/total=128) ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(rmd_final,s)=(Some(panSem.Return ret),t) ->forall a,rmd_separate a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Tot O Size PadFit OutFit Run a(Ah & Ax & Ap & Ao).
pose proof RG as(Gh & Gx & Gp).
destruct(returning_sequence(discard "st_le64" _)_ s t ret eq_refl Run)as(u & St & R).
assert(D:eval s(Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)])=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold has_word in Tot;cbn[eval extra.OPT_MMAP loc rg];rewrite Gp,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply frame_slot_offset;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(scalar_writer_range _ _ _ _ _ st64_decl ltac:(discriminate) st_le64_range F s u _ _ _ C D ltac:(rewrite P;lia) St)as(Lu & Wu).
assert(RGu:rmd_globals u h x pad) by exact(keep3(discard "st_le64"[Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)];panLang.Shift ast.Lsl(loc "n")(Const(n2w 3))])
s u None h x pad C ltac:(vm_compute;reflexivity) St RG).
assert(Cu:code u=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ St);exact C).
destruct(returning_sequence(rmd_compress(rg "rmd_pad"))_ u t ret eq_refl R)as(v & First & More).
destruct(rmd_compress_call u v _ h x Cu(proj1 RGu)(proj1(proj2 RGu))First)as(Lv & Wv).
assert(RGv:rmd_globals v h x pad) by exact(keep3(rmd_compress(rg "rmd_pad"))u v None h x pad Cu ltac:(vm_compute;reflexivity) First RGu).
assert(Cv:code v=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
destruct(returning_sequence(If(Cmp asm.Equal(loc "total")(Const(n2w 128)))(rmd_compress(Op asm.Add[rg "rmd_pad";Const(n2w 64)]))panLang.Skip)_ v t ret eq_refl More)
as(z & Second & Tail).
assert(SF:locals z=locals v /\code z=guest_table /\memory z a=memory v a).
{ destruct(if_or_skip _ _ _ _ Second)as[(w & _ & _ & Call)| ->];[|split;[reflexivity|split;[exact Cv|reflexivity]]].
destruct(rmd_compress_call v z _ h x Cv(proj1 RGv)(proj1(proj2 RGv))Call)as(Lz & Wz).
split;[exact Lz|split;[rewrite(evaluate_code_invariant _ _ _ _ Call);exact Cv|exact(Wz a Ah Ax)]]. }
destruct SF as(Lz & Cz & Wz).
destruct(returning_sequence(Assign Local(strlit "i")(Const(n2w 0)))_ z t ret eq_refl Tail)as(y & As & Tail2).
destruct(assignment_state _ _ _ _ As)as(val & Ev & ->);cbn[eval]in Ev;injection Ev as <-.
destruct(Qau.seq_return_after rmd_out _ _ t ret(fun x0 y0 v0 X=>byte_flow_sound rmd_out eq_refl x0 y0 _ X)Tail2)as(w & Out & Ret).
assert(Oy:has_word(set_var(strlit "i")(ValWord(n2w 0))z)(strlit "out")o).
{ unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as[Q|_];[discriminate Q|].
rewrite Lz,Lv,Lu;exact O. }
pose proof(rmd_out_outside(set_var(strlit "i")(ValWord(n2w 0))z)w o 0 Cz Oy eq_refl ltac:(lia) OutFit Out a Ao)as Ww.
rewrite(return_zero_state _ _ _ Ret);change(memory w a=memory s a);rewrite Ww;change(memory z a=memory s a);rewrite Wz,(Wv a Ah Ax).
apply Wu;rewrite P;lia.
Qed.
Lemma rmd_tail_outside {F}(s t:state 64 F)h x pad o r ret:
code s=guest_table ->rmd_globals s h x pad ->has_word s(strlit "rem")(n2w r) ->r<64 ->has_word s(strlit "out")o ->
w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(rmd_tail,s)=(Some(panSem.Return ret),t) ->forall a,rmd_separate a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Rem Small O PadFit OutFit E a Ab.
pose proof RG as(Gh & Gx & Gp).
destruct(returning_sequence(discard "memzero" _)_ s t ret eq_refl E)as(u & Zero & R).
destruct(dynamic_clear_range s u(rg "rmd_pad")(Const(n2w 128))pad 128 C Gp eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Zero)as(Lu & Gu & Wu).
set(copy:=discard "memcpy"[rg "rmd_pad";Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(returning_sequence copy _ u t ret eq_refl R)as(v & Copy & R2).
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact C).
assert(RGu:rmd_globals u h x pad)by(unfold rmd_globals;rewrite Gu;exact RG).
assert(Pu:eval u(rg "rmd_pad")=Some(ValWord pad))by exact(proj2(proj2 RGu)).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w r)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w r)));rewrite Lu;exact Rem).
pose proof(QdG.copy_call_range u v(rg "rmd_pad")(Op asm.Add[loc "p";loc "i"])(loc "rem")pad r Cu Pu Ru ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy)as Wv.
assert(RGv:rmd_globals v h x pad) by exact(keep3 copy u v None h x pad Cu ltac:(vm_compute;reflexivity) Copy RGu).
pose proof(discard_call_locals _ _ _ _ Copy)as Lv.
assert(Cv:code v=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
destruct(after_byte_store _ _ _ _ _ _ R2)as(z & Tag & R3).
assert(TagAddr:eval v(Op asm.Add[rg "rmd_pad";loc "rem"])=Some(ValWord(pad+n2w r)%w)).
{ cbn[eval extra.OPT_MMAP rg loc];rewrite(proj2(proj2 RGv));change(FLOOKUP(locals v)(strlit "rem"))with(FLOOKUP(locals v)(strlit "rem"));rewrite Lv,Lu,Rem.
change(Some(ValWord(pad+(n2w r+n2w 0))%w)=Some(ValWord(pad+n2w r)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w r)%w=w2n pad+r)by(apply frame_slot_offset;lia).
destruct(byte_write_range _(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia) Tag)as(Lz & Gz & Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value & fin & [= <-] & R4 & ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(returning_sequence(If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))(Assign Local(strlit "total")(Const(n2w 128)))panLang.Skip)rmd_final head fin ret eq_refl R4)as(q & Test & End).
assert(Tested:exists total,(total=64 \/total=128) /\has_word q(strlit "total")(n2w total) /\globals q=globals z /\memory q=memory z /\has_word q(strlit "out")o).
{ destruct(if_or_skip _ _ _ _ Test)as[(w & _ & _ & A)| ->].
- destruct(assignment_state _ _ _ _ A)as(y & [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total & Sz & Tq & Gq & Mq & Oq).
assert(Cq:code q=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Tag);exact Cv).
assert(RGq:rmd_globals q h x pad)by(unfold rmd_globals;rewrite Gq,Gz;exact RGv).
pose proof(rmd_final_outside q fin h x pad o total ret Cq RGq Tq Oq Sz PadFit OutFit End a Ab)as Wf.
destruct Ab as(_ & _ & Ap & _).
change(memory fin a=memory s a);rewrite Wf,Mq.
rewrite Wz by lia;rewrite Wv by lia;apply Wu;lia.
Qed.
Theorem ripemd160_outside {F}(s t:state 64 F)h x pad o n ret:
code s=guest_table ->rmd_globals s h x pad ->has_word s(strlit "out")o ->has_word s(strlit "n")(n2w n) ->n<dimword 64 ->
w2n h+40<=dimword 64 ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(function_body guestFn_ripemd160,s)=(Some(panSem.Return ret),t) ->forall a,rmd_separate a h x pad o ->memory t a=memory s a.
Proof.
intros C RG O N Width HFit PadFit OutFit E a Ab.
pose proof RG as(Gh & Gx & Gp).
destruct rmd_shape as(c0 & c1 & c2 & c3 & c4 & Sh);rewrite Sh in E.
pose proof Ab as(Ah & _ & _ & _).
assert(Wk:forall k,k+8<=40 ->w2n(h+n2w k)%w=w2n h+k) by(intros k K;apply frame_slot_offset;lia).
destruct(init_store s _(rg "rmd_h")_ _ _ h(w2n h+40)C(Gh:eval s(rg "rmd_h")=Some(ValWord h))ltac:(lia) E)as(u1 & E1 & L1 & G1 & C1 & W1).
destruct(init_store u1 _ _ _ _ _ _(w2n h+40)C1(add_const_eval u1(rg "rmd_h")h(n2w 8)ltac:(change(FLOOKUP(globals u1)(strlit "rmd_h")=Some(ValWord h));rewrite G1;exact Gh))
ltac:(rewrite(Wk 8)by lia;lia) E1)as(u2 & E2 & L2 & G2 & C2 & W2).
destruct(init_store u2 _ _ _ _ _ _(w2n h+40)C2(add_const_eval u2(rg "rmd_h")h(n2w 16)ltac:(change(FLOOKUP(globals u2)(strlit "rmd_h")=Some(ValWord h));rewrite G2,G1;exact Gh))
ltac:(rewrite(Wk 16)by lia;lia) E2)as(u3 & E3 & L3 & G3 & C3 & W3).
destruct(init_store u3 _ _ _ _ _ _(w2n h+40)C3(add_const_eval u3(rg "rmd_h")h(n2w 24)ltac:(change(FLOOKUP(globals u3)(strlit "rmd_h")=Some(ValWord h));rewrite G3,G2,G1;exact Gh))
ltac:(rewrite(Wk 24)by lia;lia) E3)as(u4 & E4 & L4 & G4 & C4 & W4).
destruct(init_store u4 _ _ _ _ _ _(w2n h+40)C4(add_const_eval u4(rg "rmd_h")h(n2w 32)ltac:(change(FLOOKUP(globals u4)(strlit "rmd_h")=Some(ValWord h));rewrite G4,G3,G2,G1;exact Gh))
ltac:(rewrite(Wk 32)by lia;lia) E4)as(u5 & E5 & L5 & G5 & C5 & W5).
assert(RG5:rmd_globals u5 h x pad) by(unfold rmd_globals;rewrite G5,G4,G3,G2,G1;exact RG).
assert(Lk:forall k,FLOOKUP(locals u5)k=FLOOKUP(locals s)k) by(intro k;rewrite L5,L4,L3,L2,L1;reflexivity).
assert(M5:memory u5 a=memory s a) by(rewrite W5,W4,W3,W2,W1 by lia;reflexivity).
unfold rmd_main in E5.
destruct(returned_decl _ _ _ _ _ _ _ E5)as(v0 & fin & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qau.seq_return_after rmd_blocks _ head fin ret(fun x0 y v X=>byte_flow_sound rmd_blocks eq_refl x0 y _ X)Phase)as(z & Blocks & After).
assert(Nh:has_word head(strlit "n")(n2w n))by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as[Q|_];[discriminate Q|];rewrite Lk;exact N).
pose proof(returning_hash_blocks_length head z (strlit "n")(strlit "ripemd160_block")
[rg "rmd_h";Op asm.Add[loc "p";loc "i"]](n2w n)0 ltac:(discriminate) Nh eq_refl Blocks)as Small.
rewrite w2n_n2w,N.mod_small in Small by exact Width.
destruct(rmd_completed_blocks head z h x pad n 0 C5 RG5 Nh eq_refl ltac:(lia) Small Blocks)as(j & Iz & Le & R & RGz & Keys & Wz).
assert(Nz:has_word z(strlit "n")(n2w n))by(unfold has_word;rewrite Keys by discriminate;exact Nh).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value & last & V & Body & ->).
unfold has_word in Iz,Nz;cbn[eval extra.OPT_MMAP loc]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;
rewrite <-n2w_sub in V by lia;injection V as <-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Ob:has_word b(strlit "out")o).
{ unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as[Q|_];[discriminate Q|].
rewrite Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as[Q|_];[discriminate Q|];rewrite Lk;exact O. }
assert(Cz:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Blocks);exact C5).
pose proof(rmd_tail_outside b last h x pad o(n-j)ret Cz RGz eq_refl R Ob PadFit OutFit Body a Ab)as Wt.
destruct Ab as(_ & Ax & _ & _).
change(memory last a=memory s a);rewrite Wt;change(memory z a=memory s a);rewrite Wz by lia;exact M5.
Qed.
End Qdiu.

Module Qdiv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS Qrk QUJ QvK QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Import QuE Qxx LinRel QbzN QaA5 Qc8 Qdy Qgf Qa7 Qmv QaW QyG Qaaj QbeN QmX.

Open Scope N_scope.
 












Local Opaque guest_table guestAst evaluate dispatcher.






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
| Seq(panLang.Call _ f _)(Assign _ _ _)=>if bool_decide(f=strlit "st_le32") then 2 else 0
| panLang.Call _ f _=>if bool_decide(f=strlit "st_le32") then 2 else 0
| Assign _ _(Op asm.Add[_;panLang.Const k])=>if w2n k=?1 then 3 else 0
| panLang.Return _=>3 |_=>0 end.
Definition RI {F} nw(q:prog 64)(u:state 64 F):=RP nw u /\(rcls q=0%nat ->Pi nw u) /\
(rcls q=1%nat ->exists w,FLOOKUP(locals u)(strlit "i")=Some(ValWord w) /\w2n w<=5) /\
(rcls q=2%nat ->exists w,FLOOKUP(locals u)(strlit "i")=Some(ValWord w) /\w2n w<5) /\
(is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+64).


















































Lemma w2n_mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
Example r_decl:FLOOKUP guest_table(strlit "ripemd160")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_ripemd160,One)).
Proof. vm_compute;reflexivity. Qed.


 
End Qdiv.

Module Qdiw.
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
Import QT QN Qk3 Qbz Qlm Qay QG QJ QY Qaq.
Open Scope N_scope.
Import Qai QaK Qef Qc5 QyI QdR QbE.
Import Qac Qp6.
Import QpV Qaa Qag Qab QQ Qak Qa9F Qct QgM QaH Qqj.

Import Qbnz Q1l QaG Qjv Qlw QqN Qa4 Qan QiS QB1 QaP Qaf Qad Qc8.


Import Qbep Qb3d Qts QtH Qap QbeN Qaaj QeT QU Qae Qbo Qa7 Qzk Qhk QwO QkI Qya QZ Qaj.
Local Opaque evaluate guest_table.

Import QBR Qdiu Qdiv QalI.
Local Example quiet_rmd:evm_quiet_fn(strlit "ripemd160")=true.
Proof. vm_compute;reflexivity. Qed.


Theorem rmd_older_invocation {F}(s:state 64 F) src len dst body ls rt out a h x pad:
code s=guest_table ->rmd_globals s h x pad ->
QJ.entry_call s(strlit "ripemd160")[src;len;dst]body ls rt ->
eval s dst=Some(ValWord out) ->w2n out+20<=dimword 64 ->
w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=w2n out ->
invocation_cell_post a s body ls.
Proof.
intros M G Call D Fit H X P Below r t Run Flow.
pose proof(quiet_callee _ _ _ _ _ _ M Call quiet_rmd)as Free.
destruct r as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(evm_free_sound (body,set_locals ls(dec_clock s))M Free _ _ Run payload eq_refl). }
pose proof Call as(vs & Args & _).
destruct(Qaaj.entry3 s _ _ _ _ _ _ _ _ _ _ M r_decl Args Call)
as(p & n & o & -> & -> & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval s src)in Args;[|discriminate Args];destruct(eval s len)in Args;[|discriminate Args].
injection Args as _ _ Eq;subst o.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
assert(L:has_word en(strlit "n")n)by reflexivity.
assert(N:has_word en(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;exact L).
refine(ripemd160_outside en t h x pad out(w2n n)ret M G eq_refl N (w2n_lt n)
_ _ Fit Run a _);[lia|lia|].
unfold rmd_separate;auto.
Qed.

Lemma zero_digest_prefix {F}(s:state 64 F) body ls rt out a:
code s=guest_table ->has_word s(strlit "out")out ->
QJ.entry_call s(strlit "memzero")[Var Local(strlit "out");panLang.Const(n2w 12)]body ls rt ->
w2n out+32<=dimword 64 ->w2n a+8<=w2n out ->invocation_cell_post a s body ls.
Proof.
intros C O Entry Fit Before r t Run _.
pose proof(checked_callee _ _ _ _ _ _ C Entry)as Ch.
destruct Entry as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in O;rewrite O in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
exact(run_memory_cell _ en a C
(memzero_separate_range en out 12 a eq_refl eq_refl ltac:(vm_compute;reflexivity) ltac:(lia)(or_introl Before))
(_,en)(reached_root _ _) Ch r t Run).
Qed.
End Qdiw.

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
Import QT QN Qk3 Qbz Qlm Qay QG QJ QY Qaq.
Open Scope N_scope.
Import Qai QaK Qef Qc5 QyI QdR QbE.
Import Qac Qp6.
Import QpV Qaa Qag Qab QQ Qak Qa9F Qct QgM QaH Qqj.

Import Qbnz Q1l QaG Qjv Qlw QqN Qa4 Qan QiS QB1 QaP Qaf Qad Qc8.


Import Qbep Qb3d Qts QtH Qap QbeN Qaaj QeT QU Qae Qbo Qa7 Qzk Qhk QwO QkI Qya QZ Qaj.
Local Opaque evaluate guest_table.

Import QkA QlH Qdy Qmv Qbl Qbp1 QcQ0.
Import QBR Qdiw.
Local Definition pre_rmd:=function_body guestFn_pre_ripemd160.

Definition rmd_alloc_floor {F}(en:state 64 F) low:Prop:=
forall z y sh xs tail,
reached pre_rmd en (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp,heap_ptr_at z hp /\ low<=w2n hp<=scratchStart.

Theorem rmd_output_at {F}(en s:state 64 F) low site args name:
code en=guest_table ->rmd_alloc_floor en low ->lreach pre_rmd en site s ->
calls_here site name args ->(name=strlit "memzero" \/ name=strlit "ripemd160") ->
exists out,has_word s(strlit "out")out /\low<=w2n out /\w2n out+32<=dimword 64.
Proof.
intros C Floor R Here Kind.
destruct(lreach_dec_inv _ _ _ _ _ _ _ R)as[(-> & _)|(v & E & Sh & A)];[contradiction|].
destruct(lreach_dec_inv _ _ _ _ _ _ _ A)as[(-> & _)|(v1 & E1 & Sh1 & B)];[contradiction|].
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ B)as[(-> & _)|(bd & ls & rt & val & u & Enter & Run & Sv & Sr & SeqAt)];[destruct Here as[Bad _];destruct Kind;congruence|].
destruct(lreach_seq_inv _ _ _ _ _ SeqAt)as[(-> & _)|[Left|(m & Pay & Alloc)]];[contradiction| |].
{ pose proof(lreach_sub _ _ _ _ Left)as[<-|[]];destruct Here as[Bad _];destruct Kind;congruence. }
assert(Seen:reached pre_rmd en (DecCall(strlit "out")One(strlit "alloc")[panLang.Const(n2w 32)]
(match function_body guestFn_pre_ripemd160 with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ rest))))=>rest|_=>panLang.Skip end)) m).
{ apply lreach_reached;eapply lrs;[|apply l_seqr;exact Pay].
eapply lrs;[|eapply l_cont;[exact Enter|exact Run|exact Sv|exact Sr]].
eapply lrs;[|eapply l_dec;[exact E1|exact Sh1]].
eapply lrs;[apply lr0|eapply l_dec;[exact E|exact Sh]]. }
destruct(Floor _ _ _ _ _ Seen)as(hp & Ptr & Low & High).
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Alloc)as[(-> & _)|(ab & al & ar & ret & fin & Ent & Eval & _ & _ & Tail)].
{ destruct Here as[Bad _];destruct Kind;congruence. }
destruct(sha_alloc_result m fin ab al ar ret hp (path_code _ _ C _ _ Seen) Ptr High Ent Eval)as(-> & Fit).
exists hp;split;[|auto].
unfold has_word;lazymatch type of Tail with lreach ?root _ _ _=>rewrite(lreach_lkeep(strlit "out") root _ _ _ ltac:(vm_compute;reflexivity) Tail)end;reflexivity.
Qed.
Local Lemma direct {F} root (start:state 64 F) b en p s:
act (fun _=>true) root start b en p s ->lreach root start p s.
Proof. induction 1;[assumption|discriminate]. Qed.

Theorem pre_rmd_older {F}(caller:state 64 F) args ls rt ev a low h x pad:
code caller=guest_table ->rmd_globals caller h x pad ->
QJ.entry_call caller(strlit "pre_ripemd160")args pre_rmd ls rt ->
active_child caller ev ->frame_record ev ->w2n a<w2n ev ->
w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=low ->
rmd_alloc_floor (set_locals ls(dec_clock caller)) low ->
invocation_cell_post a caller pre_rmd ls.
Proof.
intros C G Enter Active Fr Below H X P Bound Floor r t Run Flow.

assert(Name:portable_precompile(strlit "pre_ripemd160")=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller))in *.
refine(activation_keeps_cell (fun _=>true) pre_rmd en a C
(checked_callee _ _ _ _ _ _ C Enter)
(portable_precompile_handlers _ _ _ _ _ _ C Name Enter) _ _ r t Run _).
- intros b be p s At.
pose proof(lreach_sub _ _ _ _(direct _ _ _ _ _ _ At))as I.
cbn[pre_rmd function_body guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[try exact Logic.I|]);[..|destruct I].
all:intros dst v Addr Value;refine(portable_precompile_ev_store caller s _ _ _ _ _ _ _ _ dst v ev a
C Name Enter Active (act_reached _ _ _ _ _ _ _ At) Fr (or_introl Below) _ Addr Value);reflexivity.
- intros b be p s f actual bd als art At Called _ Invoke.
pose proof(direct _ _ _ _ _ _ At)as R.
pose proof(lreach_code pre_rmd en _ _ C R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I.
cbn[pre_rmd function_body guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[cbn[calls_here]in Called;try contradiction|]);[..|destruct I].
all:pose proof Called as Site;destruct Called as[<- <-].
+ intros res last Eval _;destruct Invoke as(vs & _ & L & _);rewrite Cs in L.
exact(f_equal(fun x=>fst x a)(arithmetic_reader_sound 3 (strlit "words_of")
ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals als(dec_clock s)) last res Cs Eval)).
+ pose proof(portable_precompile_keeps_active _ _ _ _ _ _ ev C Name Enter Active _ _
(act_reached _ _ _ _ _ _ _ At))as Current.
intros res last Eval Kind.
refine(charge_gas_keeps_cell s last _ bd als art res ev Cs Current Invoke Eval Kind a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq
by(destruct Fr as(_ & Roof & _);unfold scratchEnd in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+ intros res last Eval _;exact(heap_helper_keeps_cell s last (strlit "alloc") _ _ _ _ _ Cs
ltac:(vm_compute;reflexivity) Invoke Eval a).
+ destruct(rmd_output_at en s low _ _ (strlit "memzero") C Floor R (conj eq_refl eq_refl)(or_introl eq_refl))as(out & L & Low & Fit).
exact(zero_digest_prefix s bd als art out a Cs L Invoke Fit ltac:(lia)).
+ destruct(rmd_output_at en s low _ _ (strlit "ripemd160") C Floor R (conj eq_refl eq_refl)(or_intror eq_refl))as(out & L & Low & Fit).
assert(Add:w2n(out+n2w 12)%w=w2n out+12)by(apply frame_slot_offset;lia).
refine(rmd_older_invocation s _ _ _ bd als art (out+n2w 12)%w a h x pad Cs _ Invoke _ ltac:(lia) H X P ltac:(lia)).
* destruct G as(Gh & Gx & Gp);split;[|split].
-- rewrite(lreach_gkeep(strlit "rmd_h")12 pre_rmd en _ _ C ltac:(vm_compute;reflexivity) R);exact Gh.
-- rewrite(lreach_gkeep(strlit "rmd_x")12 pre_rmd en _ _ C ltac:(vm_compute;reflexivity) R);exact Gx.
-- rewrite(lreach_gkeep(strlit "rmd_pad")12 pre_rmd en _ _ C ltac:(vm_compute;reflexivity) R);exact Gp.
* unfold has_word in L;cbn[eval extra.OPT_MMAP];rewrite L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End Qbwr.

Module QaL0.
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
Import QT QN Qk3 Qbz Qlm Qay QG QJ QY Qaq.
Open Scope N_scope.
Import Qai QaK Qef Qc5 QyI QdR QbE QZ.
Import Qac Qp6.
Import QpV Qaa Qag Qab QQ Qak Qa9F Qct QgM QaH Qqj.

Import Qbnz Q1l QaG Qjv Qlw QqN Qa4 Qan QiS QB1 QaP Qaf Qad Qc8.


Import Qa63 Qap Qhk QBR Qbwr QCM.
Local Opaque evaluate.
Import QmX Qah.

 
Definition late_rooms {F}(s:state 64 F)(limit:N):Prop:=
forall g c v,List.In (g,c)
[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->
FLOOKUP(globals s)g=Some(ValWord v) ->w2n v+c<=limit.

Local Lemma static_member g c:
List.In (g,c)[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->
List.In (g,c) statT.
Proof. unfold statT;cbn[List.In];tauto. Qed.

Theorem late_rooms_reached {F} root (start:state 64 F) p s lo hi:
code start=guest_table ->root_keeps root=true ->reached root start p s ->
late_rooms start lo ->lo<=hi ->late_rooms s hi.
Proof.
intros C Keeps R Buffers Le g c v I G.
pose proof(static_member g c I)as Member.
unfold root_keeps in Keeps;rewrite forallb_forall in Keeps.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g g c Member) _ _ _ _ C
(Keeps (g,c) Member) R))in G.
exact(N.le_trans _ _ _ (Buffers g c v I G) Le).
Qed.










Lemma late_rooms_rmd {F}(s:state 64 F) (a:word 64) h x pad:
late_rooms s (w2n a) ->rmd_globals s h x pad ->
w2n h+40<=w2n a /\ w2n x+128<=w2n a /\ w2n pad+128<=w2n a.
Proof.
intros Rooms (H & X & P);split;[|split].
- exact(Rooms _ 40 _ (or_intror(or_introl eq_refl)) H).
- exact(Rooms _ 128 _ (or_introl eq_refl) X).
- exact(Rooms _ 128 _ (or_intror(or_intror(or_introl eq_refl))) P).
Qed.
End QaL0.

Module Qdix.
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
Import QmX QvU Qhk Qah QeR Qbt Qag QbC Qan QJ Qaf QN QT QbT QaP Qae Qad QeT Qa4.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma allocated_statement_has_no_return {F}(s t:state 64 F) key span value:
evaluate(allocate_global_bytes key span,s)<>(Some(panSem.Return value),t).
Proof.
intro Run;unfold allocate_global_bytes in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[out|]z]in Run;[destruct out|];try discriminate Run.
destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);discriminate Run.
Qed.


 
Definition room_under_cursor {F}(s:state 64 F) key span floor:Prop:=
exists hp,heap_ptr_at s hp /\floor<=w2n hp<=w2n heap_limit /\
forall v,FLOOKUP(globals s)key=Some(ValWord v) ->w2n v+span<=w2n hp.

Local Definition no_calls (_:funname):=false.
Local Lemma no_calls_closed key:forallb(entry_ok key no_calls)(functions guestAst)=true.
Proof. apply forallb_forall;intros x _;reflexivity. Qed.

Definition cursor_leaf key span (q:prog 64):bool:=
(keeps_key key no_calls q && keeps_key(strlit "heap_ptr")no_calls q) ||
match gapat q with
|Some(g,Const n)=>bool_decide(g<>strlit "heap_ptr") &&
(bool_decide(g<>key) || (span<=?w2n n))
|_=>false end.

Theorem cursor_init_sound {F} p(s t:state 64 F) key span floor ret:
key<>strlit "heap_ptr" ->code s=guest_table ->
invariant_check(cursor_leaf key span)no_calls p=true ->
room_under_cursor s key span floor ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
room_under_cursor t key span floor.
Proof.
intros Diff C Check Init Run.
assert(Same:forall (x y:state 64 F),memory_globals y=memory_globals x ->
room_under_cursor x key span floor ->room_under_cursor y key span floor).
{ intros x y Eq;unfold room_under_cursor,heap_ptr_at;rewrite(f_equal snd Eq:globals y=globals x);auto. }
refine(invariant_check_sound p s (fun st=>room_under_cursor st key span floor) Same
(cursor_leaf key span)no_calls _ _ p Check s _ t (reached_root _ _) Init Run Logic.I).
2:{ intros q f args Bad;discriminate Bad. }
intros q Leaf x o y At (hp & Ptr & (Low & High) & Old) E Flow.
pose proof(path_code _ _ C _ _ At)as Cx.
unfold cursor_leaf in Leaf;apply orb_true_iff in Leaf as[Keep|Alloc].
- apply andb_true_iff in Keep as(K & H).
exists hp;unfold heap_ptr_at;rewrite(run_keeps_key _ _ (no_calls_closed _) (q,x) Cx H _ _ E),
(run_keeps_key _ _ (no_calls_closed _) (q,x) Cx K _ _ E);auto.
- destruct(gapat q)as[[g arg]|]eqn:A;[|discriminate Alloc].
destruct arg;try discriminate Alloc.
apply andb_true_iff in Alloc as(Fresh & Size);apply bool_decide_spec in Fresh.
pose proof(gapat_sound q g (Const w) A)as ->.
replace w with (n2w(w2n w):word 64)in E by apply n2w_w2n.
destruct o as[[| | | |value|tag exc|evt]|];cbn[launch_flow Qa4.finish_or_error]in Flow;try contradiction.
+ exact(False_rect _(allocated_statement_has_no_return x y g (w2n w) value E)).
+ subst tag;exfalso;exact(evm_free_sound (allocate_global_bytes g (w2n w),x) Cx
ltac:(vm_compute;reflexivity) _ _ E exc eq_refl).
+ destruct(allocate_global_layout x y g (w2n w) hp Cx Ptr High (w2n_lt w) E)
as(Grow & Max & _ & G).
exists (heap_next hp(n2w(w2n w)));split.
* unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
* split;[lia|];intros v Bind;rewrite G,!FLOOKUP_UPDATE in Bind.
destruct(decide(g=key))as[Eq|Ne].
-- injection Bind as <-;apply orb_true_iff in Size as[Bad|Fits].
++ apply bool_decide_spec in Bad;congruence.
++ apply N.leb_le in Fits;lia.
-- destruct(decide _);[congruence|];specialize(Old v Bind);lia.
Qed.
End Qdix.

Module QbzP.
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
Import QmX QvU Qhk Qah QeR Qbt Qag QbC Qan QJ Qaf QN QT QbT QaP Qae Qad QeT Qa4.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qdix QaL0 Qau.

Definition late_sizes:=
[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)].
Definition ripe_start:prog 64:=Call(Some(None,None))(strlit "ripemd160_init")[].
Definition blake_start:prog 64:=Call(Some(None,None))(strlit "blake2_init")[].

Local Definition checks p:=forallb(fun gc=>bool_decide(fst gc<>strlit "heap_ptr") &&
invariant_check(cursor_leaf(fst gc)(snd gc))(fun _=>false)p)late_sizes.

Local Example init_checks:
checks(function_body guestFn_ripemd160_init)=true /\
checks(function_body guestFn_blake2_init)=true /\
FLOOKUP guest_table(strlit "ripemd160_init")=Some([],(function_body guestFn_ripemd160_init,One)) /\
FLOOKUP guest_table(strlit "blake2_init")=Some([],(function_body guestFn_blake2_init,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition buffers_at_cursor {F}(s:state 64 F) floor:Prop:=
exists hp,heap_ptr_at s hp /\floor<=w2n hp<=w2n heap_limit /\late_rooms s (w2n hp).

Lemma cursor_for_all {F}(s:state 64 F) floor:
(forall key span,In(key,span)late_sizes ->room_under_cursor s key span floor) ->
buffers_at_cursor s floor.
Proof.
intros All.
destruct(All _ _ (or_introl eq_refl))as(hp & Ptr & Bound & _).
exists hp;split;[exact Ptr|split;[exact Bound|]].
intros key span v I G;destruct(All key span I)as(q & Hq & _ & Keep).
unfold heap_ptr_at in Ptr,Hq;rewrite Ptr in Hq;injection Hq as <-;exact(Keep v G).
Qed.

Local Lemma init_call {F}(s t:state 64 F) f p floor:
code s=guest_table ->checks p=true ->FLOOKUP guest_table f=Some([],(p,One)) ->
buffers_at_cursor s floor ->evaluate(Call(Some(None,None))f [],s)=(None,t) ->
buffers_at_cursor t floor.
Proof.
intros C Check D (hp & Ptr & Bound & Rooms) Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & ret & u & [= <-] & Look & Body & _ & ->).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
apply cursor_for_all;intros key span I.
pose proof(proj1(forallb_forall _ _) Check (key,span) I)as Checked.
cbn[fst snd]in Checked;apply andb_true_iff in Checked as(Diff & K);apply bool_decide_spec in Diff.
lazymatch type of Body with evaluate(_,?entry)=_=>refine(cursor_init_sound p entry u key span floor ret Diff C K _ Body)end.
exists hp;split;[exact Ptr|split;[exact Bound|intros v;exact(Rooms key span v I)]].
Qed.

Theorem late_init_install {F}(s u t:state 64 F) hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
late_rooms s (w2n hp) ->
evaluate(ripe_start,s)=(None,u) ->evaluate(blake_start,u)=(None,t) ->
buffers_at_cursor t (w2n hp).
Proof.
intros C Ptr High Old R B;destruct init_checks as(Cr & Cb & Dr & Db).
refine(init_call u t _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) C) Cb Db _ B).
refine(init_call s u _ _ _ C Cr Dr _ R).
exists hp;split;[exact Ptr|split;[split;[apply N.le_refl|exact High]|exact Old]].
Qed.
End QbzP.

Module QcQ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QaO QcC Qcv.
Import Qe6 QgY Qot Qbi.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa Qad Qae QrF QGH QhO Qf2 QuY Qn8.
Import alignment.
Import QmT Qap Qij QcG.
Import QAK Qao QaP QbT Qju Qck.
Import QgR QdH.

Import Qww QbzP QaL0 Qnl QmX Qmo QeA QhR Qlw.
Local Definition before_ripe:=fst(split_sequence 6 after_sponge_startup).
Local Definition from_ripe:=snd(split_sequence 6 after_sponge_startup).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=
match p with Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "ripemd160_init")|_=>false end.

Local Example late_checks:
forallb(excluded_entry block_allocation_mark fork_startup)(functions guestAst)=true /\
init_spine block_allocation_mark fork_startup 6 after_sponge_startup=true /\
init_spine block_allocation_mark fork_startup 2 from_ripe=true /\
forallb(excluded_entry ripe_mark writer_family)(functions guestAst)=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)late_sizes=true /\
excludes_site mem_init_mark after_memory_init after_blake=true /\
check_marks [] after_blake=true /\writes_other_heap after_blake=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 main_body)) &&
(snd gc<=?w2n sponge_frontier))late_sizes=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QaZ.
Local Opaque evaluate guest_table guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem late_at_block {F}(s u:state 64 F) p:
mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)late_sizes ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->
block_allocation_mark p=true ->reached main_body s p u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed & First & Next & Ripe & Keeps & NoInit & Marks & Pure & Old).
change(reached(function_body guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(before_block_record first_initializer _ s u p (proj1 M) eq_refl eq_refl Mark Path)as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(before_block_record sha_start _ a u p (proj1 Ma) eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(before_block_record sponge_start _ b u p (proj1 Mb) eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(post_sponge_cursor s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(mapped_preserved _ _ _ _ Sponge Mb))as Cc.
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d & Before & T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(split_sequence_tail 6 after_sponge_startup c d Before)as ToD.
pose proof(path_code _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem & Early & Mk & Wr).
assert(Heap:allocated_through(w2n sponge_frontier)(globals d)).
{ refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Heap as(hd & Ptr & Low & High).
assert(Members:forall key span,In(key,span)late_sizes ->In(key,span)statT).
{ unfold late_sizes,statT;cbn[In];tauto. }
assert(Initial:late_rooms d (w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K & Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 main_body),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem (join_none _ _ _ _ _ Sha (join_none _ _ _ _ _ Sponge Before))).
rewrite(run_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) (fst(split_sequence 9 main_body),s) (proj1 M) K _ _ Run)in G;cbn[snd]in G;rewrite (Zero _ _ I)in G.
injection G as <-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e & Both & Tail).
change(evaluate(Seq ripe_start(Seq blake_start panLang.Skip),d)=(None,e))in Both.
destruct(seq_done _ _ _ _ Both)as(mid & R & Rest).
destruct(seq_done _ _ _ _ Rest)as(last & B & Stop).
rewrite evaluate_eqn in Stop;injection Stop as <-.
destruct(late_init_install d mid last hd CodeD Ptr High Initial R B)as(he & Pe & (_ & Max) & Rooms).
pose proof(path_code from_ripe d CodeD _ _ (split_sequence_tail 2 from_ripe d last Both))as Ce.
assert(End:allocated_through(w2n he)(globals u)).
{ refine(runtime_heap_floor after_blake last (w2n he) Ce _ block_allocation_mark
(proj2 block_record_floor_checks) Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp & Q & Le & _);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) after_blake last p u Ce
(proj1(forallb_forall _ _)Keeps(key,span)I) Tail))in G.
exact(N.le_trans _ _ _ (Rooms key span v I G) Le).
Qed.
End QcQ1.

Module QcbJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.

Import QcQ1 QbzP QaL0 QmX Qlw QhR Qav Qmo Qww QbT Qap QkX QaA Qeo QiM Qb6 QGj QdC Qbu.
Local Opaque guestAst guest_table evaluate.
Theorem initialized_creation_late input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) block_creation u ->
exists hp,heap_ptr_at u hp /\w2n sponge_frontier<=w2n hp<=w2n heap_limit /\late_rooms u (w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in *.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(block_record_permanent_floor s u block_creation M Base eq_refl Path)as(hp & Ptr & Bound).
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)late_sizes ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold late_sizes in I;unfold statT;cbn[List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(declared_literal_sound key (n2w 0)guestAst _ _ false
(fun Bad=>False_rect _(Bool.diff_false_true Bad)) D (proj1(proj1(andb_true_iff _ _ )Check))). }
destruct(late_at_block entry u block_creation M Base Zero eq_refl Tail)as(q & Hq & Room).
unfold heap_ptr_at in Hq;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr.
rewrite Ptr in Hq;injection Hq as <-;exists hp;auto.
Qed.

Theorem initialized_tail_late input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) initialized_attempt_tail st ->
exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
w2n sponge_frontier<=w2n bs /\late_rooms st (w2n bs).
Proof.
intros D Site;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root _ _ last v (reached_root _ _) Run)
as(u & stop & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ E At)as Creation.
destruct(initialized_creation_late input ctxt s0 k u D Creation)as(bs & Ptr & (Low & High) & Rooms).
pose proof(path_code _ _ (proj1 M) _ _ Creation)as Cu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u stop v eq_refl Whole)
as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_ & _ & _ & Gl).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(run_keeps_key _ _ (proj1 QkX.block_pointer_after_init)
(block_state_fields,mid) Cm ltac:(vm_compute;reflexivity) _ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- split;[exact Low|].
intros key span ptr I K;change(FLOOKUP(globals last)key=Some(ValWord ptr))in K;rewrite G in K.
assert(Member:List.In(key,span)statT)by(unfold statT;cbn[List.In]in I|-*;tauto).
assert(Checked:root_keeps block_creation=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(run_keeps_key _ _ (stat_closed_g _ _ Member)(block_creation,u) Cu
(Checked(key,span)Member) _ _ Whole)in K.
exact(Rooms key span ptr I K).
Qed.
End QcbJ.

Module Qa0p.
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
Import QT QN Qk3 Qbz Qlm Qay QG QJ QY Qaq.
Open Scope N_scope.
Import Qai QaK Qef Qc5 QyI QdR QbE QZ.
Import Qac Qp6.
Import QpV Qaa Qag Qab QQ Qak Qa9F Qct QgM QaH Qqj.

Import Qbnz Q1l QaG Qjv Qlw QqN Qa4 Qan QiS QB1 QaP Qaf Qad Qc8.


Import Qa63 Qap Qhk QBR Qbwr QCM.
Local Opaque evaluate.
Import QmX Qah.
Import QaL0.

Import QcbJ Qbr Qbb QkX QaV.
Local Definition gas_pop (p:prog 64):bool:=
match p with DecCall k _ f _ _=>bool_decide(k=strlit "gasv" /\ f=strlit "stack_pop")|_=>false end.
Local Definition before_gas:=outside_names(List.map strlit
["execute_block";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";
"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Local Example quiet_after_init:
forallb(cut_entry tail_marker gas_pop before_gas)(functions guestAst)=true /\
before_cut tail_marker gas_pop before_gas QG.entry_call=true /\
before_cut tail_marker gas_pop before_gas (function_body guestFn_op_staticcall)=false /\
before_cut tail_marker gas_pop before_gas (function_body guestFn_op_delegatecall)=false /\
root_keeps initialized_attempt_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qa0p.

Module QaC6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qx4 Qhk Qmv Qah QvU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qhk Qo8.
Import QvK QbP Qat Qae.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Section Separated.
Variable cell:word 64.
Definition apart_span (H:N)(p:word 64)(n:N):Prop:=
w2n p+n<=H /\ (w2n p+n<=w2n cell \/ w2n cell+8<=w2n p).


Definition sepH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->apart_span H p c.
Definition sepG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->apart_span H p c.
Lemma sep_keep {F} H env pr(s u:state 64 F):sepH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma ptr_apart {F} H env(s:state 64 F) e n a:H<dimword 64 ->sepH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->apart_span H a n.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(pform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold apart_span in *;rewrite Wa by lia;lia.
Qed.
Lemma gptr_apart {F} H stat(s:state 64 F) e n a:H<dimword 64 ->sepG H stat s ->gptr_ok stat e n=true ->eval s e=Some(ValWord a) ->apart_span H a n.
Proof.
intros Hd O P E;unfold gptr_ok in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(gform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold apart_span in *;rewrite Wa by lia;lia.
Qed.
Theorem idx_apart {F}(s:state 64 F) x i(p iv k a:word 64) b n H:H<dimword 64 ->
FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->apart_span H p (b*w2n k) ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/
eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->apart_span H a n.
Proof.
intros Hd Lx Li Lt Ln Room E;unfold apart_span in *;destruct(mul_word_eval s i iv k Li)as(M1 & M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->;
cbn[eval]in A1;rewrite Lx in A1;injection A1 as <-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as <-.
- rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
Qed.
Lemma idx_room_apart {F}(s:state 64 F) H b E k ie val lo hi r pb:H<dimword 64 ->iok ie s ->aev ie [] E=Some(lo,hi) ->hi*w2n k<=r ->
eval s b=Some(ValWord pb) ->apart_span H pb r ->eval s(Op asm.Add[b;Panop Mul[E;Const k]])=Some val ->
exists w,val=ValWord w /\apart_span H w (r-hi*w2n k).
Proof.
intros Hd Ii Ae Le Eb Rb Ev;unfold apart_span in *.
destruct(add_inputs _ _ _ _ Ev)as(pa & mb & Ea & Mb & ->);rewrite Eb in Ea;injection Ea as <-.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(aev_sound ie [] s Ii(rok_nil s)E lo hi ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
exists(pb+xe*k)%w;split;[reflexivity|].
assert(Mk:w2n xe*w2n k<=hi*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite wmul_small by exact Mk';lia);rewrite wmul_small by exact Mk';lia.
Qed.
Theorem alloc_apart {F}(x z:state 64 F) args b ls rt(nv:word 64) v:code x=guest_table ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\apart_span scratchStart p (w2n nv).
Proof.
intros C(vs & A' & L & _)A(hp & Hp & Low & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
destruct(heap_alloc_return(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|].
unfold apart_span;change(w2n heap_limit)with 2952790016 in *;change scratchStart with 2952790016 in *;specialize(Room Hle);lia.
Qed.
End Separated.
End QaC6.

Module Qa9G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qx4 Qhk Qmv Qah QvU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qhk Qo8.
Import QvK QbP Qat Qae.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QaC6.

 
Section SepI.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
 
Variable ispec:funname->list(nat*(N*N)).
Lemma sep_ptr2_sound {F} H env ix(s:state 64 F) e n a:H<dimword 64 ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->ptr_ok2 stat env ix e n=true ->
eval s e=Some(ValWord a) ->apart_span cell H a n.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(gptr_apart cell H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(ptr_apart cell H env s e n a Hd O P E)|].
unfold iptr_ok in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln & Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] & Ib & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(cmem_in _ _ _ Q2)as(r & Ir & Le).
pose proof(ipat_sound e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & _);cbn[eval]in A1;
cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p & iv & Lx & Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(idx_apart cell s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(unfold apart_span in *;nia)_).
destruct o;[left|right];exact E.
Qed.
Lemma sep_decenv_ok {F} H env(s:state 64 F) x e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->eval s e0=Some val ->sepH cell H(decenv stat x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:sepH cell H(ck(neqv x)env)(set_var x val s))by(apply(sep_keep cell H env _ s _ O);intros k K;apply set_var_key;exact(neqv_true x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(pform_sound s e0 y c p0 Pf Ev)as(p & Lp & Wa);pose proof(O _ _ _(aget_in _ _ _ Ag)Lp)as Bd.
unfold apart_span in *;rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(gform_sound s e0 g c p0 Gf Ev)as(p & Lp & Wa);pose proof(Og _ _ _(aget_in _ _ _ Ag)Lp)as Bd.
unfold apart_span in *;rewrite Wa by lia;lia.
Qed.
Lemma sep_decI_ok {F} H env ie(s:state 64 F) y e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->eval s e0=Some val ->sepH cell H(decI stat y e0 env ie)(set_var y val s).
Proof.
intros Hd O Og Ii Ev.
assert(Kp:sepH cell H(ck(neqv y)env)(set_var y val s))by(apply(sep_keep cell H env _ s _ O);intros k K;apply set_var_key;exact(neqv_true y k K)).
pose proof(sep_decenv_ok H env s y e0 val Hd O Og Ev)as Df.
unfold decI;destruct(dpat e0)as[[[[gl x]E]k]|]eqn:Dp;[|exact Df].
pose proof(dpat_sound e0 gl x E k Dp)as Sh.
destruct(if gl then aget stat x else aget env x)as[r|]eqn:Ag;[|exact Df];destruct(aev ie [] E)as[[lo hi]|]eqn:Ae;[|exact Df].
destruct(hi*w2n k<=?r)eqn:Le;[|exact Df];apply N.leb_le in Le.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
rewrite Sh in Ev;destruct(add_inputs _ _ _ _ Ev)as(pa & mb & Ea & _ & _).
assert(Rb:apart_span cell H pa r).
{ destruct gl;cbn[eval]in Ea;[exact(Og _ _ _(aget_in _ _ _ Ag)Ea)|exact(O _ _ _(aget_in _ _ _ Ag)Ea)]. }
destruct(idx_room_apart cell s H _ E k ie(ValWord p0)lo hi r pa Hd Ii Ae Le Ea Rb Ev)as(w & Q & B);injection Q as ->;exact B.
Qed.
Lemma sep_wcall_site {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span cell H a n.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(sep_ptr2_sound H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma sep_scall_site {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=false ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->
inS f=true /\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si & A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(sep_ptr2_sound H env ix s x r a Hd O Oi Og P E).
Qed.
Section ActI.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkI_step se env ix ie p(s:state 64 F) q u:lreach b e p s ->chkI isW wreq spec inS stat ispec se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkI]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassign ie [] x e0);split;[exact A|split;[|split;[|split]]].
+ exact(sep_decI_ok H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassign_ok [] s x e0 val ie Ii(rok_nil s)H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post [] p ie);split;[tauto|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(post_sound [](p,s)ie None u eq_refl Ii(rok_nil s)H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ exists se,env,ix,(refT [] g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+ exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;reflexivity.
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkI];rewrite(ifix_closed _ 7 J Cl),!ck_idem;exact A|split;[|split;[|split]]];
[apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end. }
3:{ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(cval_sound s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;unfold apart_span in *;lia.
Qed.
Theorem sep_chkI_sound se env ix ie q(u:state 64 F):chkI isW wreq spec inS stat ispec se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' & env' & ix' & ie' & A' & O' & Oi' & Ii' & S');exact(sep_chkI_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActI.
Lemma sep_storeI_site {F} H se env ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkI]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);exact(sep_ptr2_sound H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D).
Qed.
Lemma sep_byteI_site {F} H se env ix ie de dv(s:state 64 F) dst:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(StoreByte de dv)=true ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof. intros Hd A O Oi Ii Og D;cbn[chkI]in A;exact(sep_ptr2_sound H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D). Qed.
Lemma sep_entry_okI {F} H(s:state 64 F) f args bd ls rt:H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
fcheckI isW wreq spec inS stat ispec f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
chkI isW wreq spec inS stat ispec (params f)(env0 spec f)[] (ie0 ispec f)bd=true /\sepH cell H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0 ispec f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs & Av & L & _)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckI,ie0,env0,pname,params in *;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(rel_len _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(mmap_nth_rev _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalI.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkI isW wreq spec inS stat ispec se0 en0 [] [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckI isW wreq spec inS stat ispec f=true.
Lemma sep_iok_nil {G}(x:state 64 G):iok [] x.
Proof. intros y lo hi[]. Qed.
Theorem sep_actI_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkI isW wreq spec inS stat ispec se env ix ie q=true /\sepH cell H env u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkI_sound H rb start C Hd HS _ _ se0 en0 [] [] q u Root Ro(okIx_nil _)(sep_iok_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
pose proof(cokI_of isW wreq spec inS stat ispec se env ix ie p f args Ap Here)as Cok;unfold cokI in Cok;apply andb_true_iff in Cok as(Cok & Ci);rewrite Wf in Ci;cbn[orb]in Ci.
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iarg_ok in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie [] x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(aev_sound ie [] s Iip(rok_nil s)x l h v Ae Ev)as(w & -> & Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs & Av & _);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
assert(Oix:okIx(ixi ie++ix)s) by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
destruct(sep_scall_site H env _ f args s Hd Cok Wf Op Oix(HGall p s(act_reached isW rb start _ _ _ _ A)))as(Si & Bds).
pose proof(path_code _ _ C _ _(act_reached isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okI H s f args bd ls rt Hd Cs En(Fall f Si)Bds Iarg)as(Ab & Ob & Sb & Ib).
refine(sep_chkI_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ _ _ [] _ q u Ab Ob(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actI_store b0 e0 de dv(s:state 64 F) dst v:act isW rb start b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_storeI_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actI_byte b0 e0 de dv(s:state 64 F) dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof.
intros A D;destruct(sep_actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_byteI_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))D).
Qed.
Theorem sep_actI_wcall b0 e0 q(s:state 64 F) f args:act isW rb start b0 e0 q s ->calls_here q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span cell H a n.
Proof.
intros A Here Wf;destruct(sep_actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_wcall_site H env _ f args s Hd(proj1(proj1(andb_true_iff _ _)(cokI_of isW wreq spec inS stat ispec se env ix ie q f args Ap Here)))Wf Op(okIx_app _ _ s(okIx_ixi ie s Iip)Oip)(HGall _ _(act_reached isW rb start _ _ _ _ A))).
Qed.
End GlobalI.
End SepI.
End Qa9G.

Module Qbbn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
 
Definition hard4_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f && negb(mid_helper f) |_=>false end.
Definition hc_table4:=filter(fun it=>negb(mid_helper(fst it)))hc_table.
Fixpoint hc_grow4(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow4 n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_table4)) end.
Definition hard4_reachers:=Eval vm_compute in hc_grow4 40(filter(fun f=>isW3 f && negb(mid_helper f))(map fst(functions guestAst))).
Definition hard4_allowed f:=negb(hc_memb f hard4_reachers).
Local Example b4_marked_ok:forallb(excluded_entry hard4_call hard4_allowed)(functions guestAst)=true /\
excludes_site hard4_call hard4_allowed(bodyof b2R)=true /\portable_precompile b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wreq3_memcpy args:wreq3(strlit "memcpy")args=wreq1(strlit "memcpy")args.
Proof.
assert(B1:bool_decide(strlit "memcpy"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memcpy"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma wreq3_memzero args:wreq3(strlit "memzero")args=wreq1(strlit "memzero")args.
Proof.
assert(B1:bool_decide(strlit "memzero"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memzero"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma wreq3_other f args:bool_decide(f=strlit "sha256")=false ->bool_decide(f=strlit "ripemd160")=false ->wreq3 f args=wreq1 f args.
Proof. intros B1 B2;unfold wreq3;rewrite B1,B2;reflexivity. Qed.
Local Opaque guest_table guestAst evaluate dispatcher.
End Qbbn.

Module Qa0q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Definition blake_static:renv:=[(strlit "b2_v",128)].
Import QXP Qbbn.
Lemma copy_separated {F}(s:state 64 F) args bd ls rt rs c:code s=guest_table ->QJ.entry_call s(strlit "memcpy")args bd ls rt ->
wreq1(strlit "memcpy")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n) ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(wreq_memcpy args rs W)as(d & sr & n & w & -> & Cv & ->);destruct ProofBatch0084.QaqS.helper_decls as(_ & _ & Dc).
destruct(checked_scalar_call_argument s _ [d;sr;n] bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
destruct(checked_scalar_call_argument s _ [d;sr;n] _ ls rt _ _ _ 2%nat(strlit "n")n C En Dc eq_refl eq_refl)as(len & _ & El & Hl).
rewrite(cval_sound s n w Cv)in El;injection El as <-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit & Gap);pose proof ProofBatch0084.QaqS.scratch_room2.
refine(memcpy_separate_range _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.

Definition blake_helper f:=easy_helper f ||bool_decide(f=strlit "memcpy").
Definition hard4_allowed f:=existsb(fun k=>bool_decide(f=strlit k)) ["pre_blake2f";"blake2b_f";"blake2_g";"alloc";"heap_mark";"heap_release";"trap_with";"charge_gas";"memcpy";"st_le64";"st_le32"].
Definition hard4_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f && negb(blake_helper f) |_=>false end.
Local Example separated_blake_checks:
chkI isW3 wreq3 b2sp inB blake_static b2isp [] [] [] [] (bodyof b2R)=true /\
forallb(fcheckI isW3 wreq3 b2sp inB blake_static b2isp)b2S=true /\
root_keeps(bodyof b2R)=true /\portable_precompile b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example b4_marked_ok:forallb(excluded_entry hard4_call hard4_allowed)(functions guestAst)=true /\
excludes_site hard4_call hard4_allowed(bodyof b2R)=true /\portable_precompile b2R=true.

Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma b2HG {F}(en:state 64 F) cell: code en=guest_table ->late_rooms en(w2n cell) ->w2n cell<=scratchStart ->forall q s,reached(bodyof b2R)en q s ->sepG cell scratchStart blake_static s.
Proof.
intros C Rooms Low q s At g c v [Eq|[]] G;injection Eq as <- <-.
assert(Member:List.In(strlit "b2_v",128)statT)by(unfold statT;cbn[List.In];tauto).
pose proof(proj2(proj2 b2_ok))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ Member) _ _ _ _ C (K _ Member) At))in G.
pose proof(Rooms (strlit "b2_v") 128 v (or_intror(or_intror(or_intror(or_introl eq_refl))))G)as Bound;unfold apart_span;lia.
Qed.
Local Lemma b2fall f:inB f=true ->fcheckI isW3 wreq3 b2sp inB blake_static b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 separated_blake_checks))as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.

Theorem blake_separated {F}(caller:state 64 F) args ls rt ev c:
code caller=guest_table ->
QJ.entry_call caller b2R args (bodyof b2R) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->w2n c<=scratchStart ->
let en:=set_locals ls(dec_clock caller)in late_rooms en (w2n c) ->
(forall y sh args' tl(s:state 64 F),reached(bodyof b2R)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
table_writes_separate(bodyof b2R)en c.
Proof.
intros C Entry Ev Fr Below Low en Rooms HAall;destruct b4_marked_ok as(Cl & X & Port).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Empty:sepH c scratchStart [] en)by(intros x k p I;destruct I).
pose proof(proj1 separated_blake_checks)as Root.
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(act_writes_separate isW3(bodyof b2R)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exact(portable_precompile_ev_store caller s b2R args(bodyof b2R)ls rt de dv k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
+ pose proof(sep_actI_store c isW3 wreq3 b2sp inB blake_static b2isp scratchStart(bodyof b2R)en [] [] Ce Hd(N.le_refl _)HAall Root
(b2HG en c Ce Rooms Low) Empty (sok4 en)b2fall b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actI_byte c isW3 wreq3 b2sp inB blake_static b2isp scratchStart(bodyof b2R)en [] [] Ce Hd(N.le_refl _)HAall Root
(b2HG en c Ce Rooms Low) Empty (sok4 en)b2fall b0 e0 de dv s dst A D)as Le.
destruct Le as(_ & [Under|Over]);[subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
destruct(easy_helper f)eqn:Ez.
+ apply orb_true_iff in Ez as[Cg|Hh].
* apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller b2R args(bodyof b2R)ls rt ev C Port Entry Ev _ _(act_reached _ _ _ _ _ _ _ A))as Evs.
exact(charge_gas_writes s args' bd ls' rt' ev c Cs Evs En Fr Out).
* exact(heap_helper_stores s f args' bd ls' rt' Cs Hh En c).
+ destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
* apply bool_decide_spec in Copy;subst f.
destruct(sep_actI_wcall c isW3 wreq3 b2sp inB blake_static b2isp scratchStart(bodyof b2R)en [] [] Ce Hd(N.le_refl _)HAall Root
(b2HG en c Ce Rooms Low) Empty (sok4 en)b2fall b0 e0 p s _ args' A Here Wf)as(rs & Wq & Rg).
rewrite wreq3_memcpy in Wq;exact(copy_separated s args' bd ls' rt' rs c Cs En Wq Rg).
* exfalso;pose proof(excluded_reach hard4_call hard4_allowed Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[hard4_call]in M;unfold blake_helper in M;rewrite Wf,Ez,Copy in M;discriminate M.
Qed.
End Qa0q.

Module QbsP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Lemma zero_separated {F}(s:state 64 F) args bd ls rt rs c:code s=guest_table ->QJ.entry_call s(strlit "memzero")args bd ls rt ->
wreq1(strlit "memzero")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n) ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(wreq_memzero args rs W)as(d & n & w & -> & Cv & ->);destruct ProofBatch0084.QaqS.helper_decls as(_ & Dz & _).
destruct(checked_scalar_call_argument s _ [d;n] bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
destruct(checked_scalar_call_argument s _ [d;n] _ ls rt _ _ _ 1%nat(strlit "n")n C En Dz eq_refl eq_refl)as(len & _ & El & Hl).
rewrite(cval_sound s n w Cv)in El;injection El as <-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit & Gap);pose proof ProofBatch0084.QaqS.scratch_room2.
refine(memzero_separate_range _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.
Theorem st_be64_above {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->QJ.entry_call s(strlit "st_be64")args bd ls rt ->
forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+8<=scratchStart ->w2n c+8<=w2n e0 ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QaqS.sb_ok as(Root & Fl & Cl & X);destruct ProofBatch0084.QaqS.helper_decls as(Ds & _).
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ce:code en=guest_table)by exact C.
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be64"))en(DecCall y sh(strlit "alloc")args' tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp /\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(excluded_reach sb_mark sbS Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okG scratchStart [] u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart [(strlit "p",8)] en).
{ intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okGLo (w2n c+8) [] u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo (w2n c+8) [(strlit "p",8)] en).
{ intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Hc. }
assert(Rs:sok [] en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS f=true ->fcheck sbW sbreq sbspec sbS [] f=true).
{ intros f M;apply existsb_exists in M as(g & I & E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(act_writes_separate sbW(bodyof(strlit "st_be64"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exfalso;pose proof(excluded_reach sb_mark sbS Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+ exact(act_store_misses_low sbW sbreq sbspec sbS [] scratchStart (w2n c+8) _ en [] [(strlit "p",8)] Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c (N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(act_byte_misses_low sbW sbreq sbspec sbS [] scratchStart (w2n c+8) _ en [] [(strlit "p",8)] Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c (N.le_refl _) E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
Theorem st_be32_above {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->QJ.entry_call s(strlit "st_be32")args bd ls rt ->
forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+4<=scratchStart ->w2n c+8<=w2n e0 ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QaqS.sb32_ok as(Root & Fl & Cl & X);pose proof ProofBatch0084.QaqS.sb32_decl as Ds.
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ce:code en=guest_table)by exact C.
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be32"))en(DecCall y sh(strlit "alloc")args' tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp /\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(excluded_reach sb_mark sbS32 Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okG scratchStart [] u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart [(strlit "p",4)] en).
{ intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okGLo (w2n c+8) [] u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo (w2n c+8) [(strlit "p",4)] en).
{ intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Hc. }
assert(Rs:sok [] en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS32 f=true ->fcheck sbW sbreq sbspec sbS32 [] f=true).
{ intros f M;apply existsb_exists in M as(g & I & E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(act_writes_separate sbW(bodyof(strlit "st_be32"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exfalso;pose proof(excluded_reach sb_mark sbS32 Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+ exact(act_store_misses_low sbW sbreq sbspec sbS32 [] scratchStart (w2n c+8) _ en [] [(strlit "p",4)] Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c (N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(act_byte_misses_low sbW sbreq sbspec sbS32 [] scratchStart (w2n c+8) _ en [] [(strlit "p",4)] Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c (N.le_refl _) E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
End QbsP.

Module QbsQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Section BGlobal.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0 [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
Theorem band_writer_arguments b0 e0 q(s:state 64 F) f args:
act isW rb start b0 e0 q s ->calls_here q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->L<=w2n a /\w2n a+n<=H.
Proof.
intros A Here Wf.
destruct(act_sound_band isW wreq spec inS stat H L rb start se0 en0 C Hd HS HAall Root HGall HGlall Ro Rl Rs Fall _ _ _ _ A)
as(se & env & ix & Ap & Op & Olp & Oip & Sp).
pose proof(callok_of isW wreq spec inS stat se env ix q f args Ap Here)as Check.
unfold callok in Check;rewrite Wf in Check;destruct(wreq f args)as[rs|];[|discriminate Check].
exists rs;split;[reflexivity|];intros x n a Member E;rewrite forallb_forall in Check.
pose proof(act_reached isW rb start _ _ _ _ A)as R.
split.
- exact(ptr2_low stat H L env ix s x n a Hd Op Olp Oip(HGall _ _ R)(HGlall _ _ R)(Check(x,n)Member)E).
- exact(ptr2_sound isW wreq spec inS stat H env ix s x n a Hd Op Oip(HGall _ _ R)(Check(x,n)Member)E).
Qed.
End BGlobal.
End QbsQ.

Module QbDC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsP QbsQ.

 
Theorem closed_above {F}(caller:state 64 F) r args ls rt ev c:
In r closed ->portable_precompile r=true ->code caller=guest_table ->
QJ.entry_call caller r args (bodyof r) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
table_writes_separate(bodyof r)en c.
Proof.
intros Ir Port C Entry Ev Fr Below en HAall.
destruct ProofBatch0084.QaqS.hard2_closed as(Hc2 & Xs).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof r)en q u ->okGLo (w2n c+8) [] u)by(intros q u _ g k p[]).
assert(Rl:okLo (w2n c+8) [] en)by(intros g k p[]).
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(act_writes_separate isW1(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exact(portable_precompile_ev_store caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
+ exact(act_store_misses_low isW1 wreq1 spT (fun g=>memb g(rootS r)) [] scratchStart (w2n c+8) (bodyof r) en [] [] Ce Hd (N.le_refl _) HAall (closed_chk r Ir)
(okG0 r scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) (closed_fall r Ir) b0 e0 de dv s dst v A K D V c (N.le_refl _)).
- intros b0 e0 de dv s dst A D E.
exact(act_byte_misses_low isW1 wreq1 spT (fun g=>memb g(rootS r)) [] scratchStart (w2n c+8) (bodyof r) en [] [] Ce Hd (N.le_refl _) HAall (closed_chk r Ir)
(okG0 r scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) (closed_fall r Ir) b0 e0 de dv s dst A D c (N.le_refl _) E).
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
destruct(easy_helper f)eqn:Ez.
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(act_reached _ _ _ _ _ _ _ A))as Evs.
exact(charge_gas_writes s args' bd ls' rt' ev c Cs Evs En Fr Out).
- exact(heap_helper_stores s f args' bd ls' rt' Cs Hh En c). }
destruct(band_writer_arguments isW1 wreq1 spT (fun g=>memb g(rootS r)) [] scratchStart (w2n c+8) (bodyof r) en [] [] Ce Hd (N.le_refl _) HAall (closed_chk r Ir)
(okG0 r scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) (closed_fall r Ir) b0 e0 p s f args' A Here Wf)as(rs & Wq & Rg).
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold apart_span;auto. }
destruct(bool_decide(f=strlit "memzero"))eqn:Bz;[apply bool_decide_spec in Bz;subst f;exact(zero_separated s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "memcpy"))eqn:Bc;[apply bool_decide_spec in Bc;subst f;exact(copy_separated s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "st_be32"))eqn:B4.
{ apply bool_decide_spec in B4;subst f.
destruct(wreq_st_be32 args' rs Wq)as(d & v & -> & ->);pose proof ProofBatch0084.QaqS.sb32_decl as Ds.
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w & _ & Ew & _).
exact(st_be32_above s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))). }
destruct(bool_decide(f=strlit "st_be64"))eqn:Bs.
+ apply bool_decide_spec in Bs;subst f.
destruct(wreq_st_be64 args' rs Wq)as(d & v & -> & ->);destruct ProofBatch0084.QaqS.helper_decls as(Ds & _).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w & _ & Ew & _).
exact(st_be64_above s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
+ exfalso.
pose proof(proj1(forallb_forall _ _)Xs r Ir)as X.
pose proof(excluded_reach hard2_call hard2_allowed Hc2 _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[hard2_call]in M;
unfold mid_helper in M;rewrite Wf,Ez,Bz,Bc,Bs,B4 in M;discriminate M.
Qed.
End QbDC.

Module QbHQ.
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
Import QT QN Qk3 Qbz Qlm Qay QG QJ QY Qaq.
Open Scope N_scope.
Import Qai QaK Qef Qc5 QyI QdR QbE QZ.
Import Qac Qp6.
Import QpV Qaa Qag Qab QQ Qak Qa9F Qct QgM QaH Qqj.

Import Qbnz Q1l QaG Qjv Qlw QqN Qa4 Qan QiS QB1 QaP Qaf Qad Qc8.


Import Qa63 Qap Qhk QBR Qbwr QCM.
Local Opaque evaluate.
Import QmX Qah.
Import QaL0.

Import QcbJ Qbr Qbb QkX QaV.
Import Qa0p Qa0q QUJ QbK.
Import QbDC.
Definition after_bls:=List.map strlit
["pre_ecrecover";"pre_modexp";"pre_alt_bn128_add";"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";"pre_kzg_point_evaluation";"pre_p256verify"].
Local Example classify_handlers:forallb
(fun f=>existsb(fun k=>bool_decide(f=k))
(QiS.closed ++ after_bls ++ List.map strlit ["pre_blake2f";"pre_ripemd160";"pre_sha256"]))
portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.

Lemma after_hash_cases f:portable_precompile f=true ->
f<>strlit "pre_blake2f" ->f<>strlit "pre_ripemd160" ->f<>strlit "pre_sha256" ->
List.In f QiS.closed \/ List.In f after_bls.
Proof.
intros P B R S;apply existsb_exists in P as(k & I & E);apply bool_decide_spec in E;subst k.
pose proof(proj1(forallb_forall _ _)classify_handlers f I)as H.
apply existsb_exists in H as(k & J & E);apply bool_decide_spec in E;subst k.
rewrite !in_app_iff in J;cbn[List.map List.In]in J;destruct J as[J|[J|J]];[now left|now right|];destruct J as[J|[J|[J|[]]]];congruence.
Qed.
End QbHQ.

Module QbeO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qud QqF QCn Qc8 QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
 






Definition mid2(f:funname):bool:=mid_helper f ||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "u256_to_be32").


Definition hc_table3:=filter(fun it=>negb(mid2(fst it)))hc_table.
Fixpoint hc_grow3(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow3 n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_table3)) end.








Local Example u256_decl:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(bodyof(strlit "u256_to_be32"),One)).
Proof. vm_compute;reflexivity. Qed.
Lemma wreq_u256 args rs:wreq1(strlit "u256_to_be32")args=Some rs ->exists a d,args=[a;d] /\rs=[(d,32)].
Proof.
assert(B1:bool_decide(strlit "u256_to_be32"=strlit "memzero")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "u256_to_be32"=strlit "memcpy")=false)by(vm_compute;reflexivity).
assert(B3:bool_decide(strlit "u256_to_be32"=strlit "st_be64")=false)by(vm_compute;reflexivity).
assert(B4:bool_decide(strlit "u256_to_be32"=strlit "st_be32")=false)by(vm_compute;reflexivity).
unfold wreq1;rewrite B1,B2,B3,B4,(proj2(bool_decide_spec _)eq_refl);destruct args as[|a[|d[|x l]]];try discriminate.
intros[= <-];exists a,d;auto.
Qed.
Local Opaque guest_table guestAst evaluate dispatcher.

Section B2.
Context {F:Type}(caller:state 64 F)(r:funname)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis Ir:In r closed2.
Hypothesis C:code caller=guest_table.
Hypothesis Entry:QJ.entry_call caller r args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:frame_record ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:marked_cells rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis Mst:mapped(set_locals ls(dec_clock caller)).



End B2.

 
End QbeO.

Module QbsR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Import Qrk Qbbn QbeO QbeN Qaaj Qdy.
Open Scope N_scope.
 
Definition handled3(f:funname):bool:=mid_helper f ||bool_decide(f=strlit "sha256") ||bool_decide(f=strlit "u256_to_be32").
Definition hard3b_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f && negb(handled3 f) |_=>false end.
Definition hc_table3b:=filter(fun it=>negb(handled3(fst it)))hc_table.
Fixpoint hc_grow3b(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow3b n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_table3b)) end.
Definition hard3b_reachers:=Eval vm_compute in hc_grow3b 40(filter(fun f=>isW3 f && negb(handled3 f))(map fst(functions guestAst))).
Definition hard3b_allowed f:=negb(hc_memb f hard3b_reachers).
Definition sha_kzg:=map strlit["pre_sha256";"pre_kzg_point_evaluation"].
Local Example b3m_ok:forallb portable_precompile closed3=true /\forallb(excluded_entry hard3b_call hard3b_allowed)(functions guestAst)=true /\
forallb(fun r=>excludes_site hard3b_call hard3b_allowed(bodyof r))sha_kzg=true /\(forall r,In r sha_kzg ->In r closed3).
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|intros r I;vm_compute in I|-*;tauto]]]. Qed.
Lemma wreq3_sha args rs:wreq3(strlit "sha256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq3;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Lemma u256_wreq3 args:wreq3(strlit "u256_to_be32")args=wreq1(strlit "u256_to_be32")args.
Proof. exact(wreq3_other(strlit "u256_to_be32")args ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)). Qed.
Local Opaque guest_table guestAst evaluate dispatcher.

Section B3.
Context {F:Type}(caller:state 64 F)(r:funname)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis Ir:In r closed3.
Hypothesis C:code caller=guest_table.
Hypothesis Entry:QJ.entry_call caller r args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:frame_record ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:marked_cells rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis ShaSt:forall q(u:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))q u ->
exists st pad,FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad) /\
w2n st+64<=scratchStart /\w2n pad+128<=scratchStart.



End B3.

 
End QbsR.

Module QaUJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsP QbsQ.
Theorem checked_helper_above {F} isW wreq spec inS(rb:prog 64)(en:state 64 F) en0 c:
code en=guest_table ->chk isW wreq spec inS [] [] en0 [] rb=true ->(forall f,inS f=true ->fcheck isW wreq spec inS [] f=true) ->
okH scratchStart en0 en ->okLo (w2n c+8) en0 en ->
(forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
(forall de dv(u:state 64 F),reached rb en(panLang.Store de dv)u ->ev_offset de=None) ->
(forall b0 e0 p s f args bd ls rt,act isW rb en b0 e0 p s ->calls_here p f args ->isW f=true ->QJ.entry_call s f args bd ls rt ->
(exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a /\w2n a+n<=scratchStart) ->
table_writes_separate bd(set_locals ls(dec_clock s))c) ->
table_writes_separate rb en c.
Proof.
intros Ce Root Fall Ro Rl HAall NoEv Calls.
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached rb en q u ->okG scratchStart [] u)by(intros q u _ g c0 p0[]).
assert(GL:forall q(u:state 64 F),reached rb en q u ->okGLo (w2n c+8) [] u)by(intros q u _ g k p[]).
assert(Rs:sok [] en)by(intros x sh G;discriminate G).
apply(act_writes_separate isW rb en c).
- intros b0 e1 de dv u dst v A D V.
pose proof(NoEv de dv u(act_reached _ _ _ _ _ _ _ A))as K.
exact(act_store_misses_low isW wreq spec inS [] scratchStart (w2n c+8) rb en [] en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c (N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(act_byte_misses_low isW wreq spec inS [] scratchStart (w2n c+8) rb en [] en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c (N.le_refl _) E).
- intros b0 e1 p s f args bd ls rt A Here Wf En.
exact(Calls b0 e1 p s f args bd ls rt A Here Wf En
(band_writer_arguments isW wreq spec inS [] scratchStart (w2n c+8) rb en [] en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 p s f args A Here Wf)).
Qed.

Theorem u256_to_be32_above {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->QJ.entry_call s(strlit "u256_to_be32")args bd ls rt ->
forall d e0,nth_error args 1=Some d ->eval s d=Some(ValWord e0) ->w2n e0+32<=scratchStart ->w2n c+8<=w2n e0 ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QaA5.u_ok as(Root & Fl & Cl & X & Du).
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 1%nat(strlit "out")d C En Du eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ce:code en=guest_table)by exact C.
apply(checked_helper_above isWu wreq1(fun _=>[])inSu _ en [(strlit "out",32)] c Ce Root).
- intros f M;apply existsb_exists in M as(g & I & E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I).
- intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Room.
- intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Hc.
- intros y sh args' tl u R;exfalso;pose proof(excluded_reach sb_mark u_allowed Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M.
- intros de dv u R;pose proof(excluded_reach sb_mark u_allowed Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;
destruct(ev_offset de);[discriminate M|reflexivity].
- intros b0 e1 p0 s0 f args' bd' ls' rt' A Here Wf En'(rs & Wq & Rg).
unfold isWu in Wf;apply bool_decide_spec in Wf;subst f.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
destruct(wreq_st_be64 args' rs Wq)as(d' & v & -> & ->).
destruct(checked_scalar_call_argument s0 _ [d';v] bd' ls' rt' _ _ _ 0%nat(strlit "p")d' Cs En'(proj1 ProofBatch0084.QaqS.helper_decls)eq_refl eq_refl)as(w & _ & Ew & _).
exact(st_be64_above s0 _ bd' ls' rt' c Cs En' d' w eq_refl Ew(proj2(Rg d' 8 w(or_introl eq_refl)Ew))(proj1(Rg d' 8 w(or_introl eq_refl)Ew))).
Qed.
End QaUJ.

Module Qdiy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.

Theorem kzg_helper_frame {F}(s:state 64 F) f args' bd ls' rt' c:
mapped s ->sha_globals s sha_state_address sha_pad_address ->w2n sponge_frontier<=w2n c ->
QJ.entry_call s f args' bd ls' rt' ->handled3 f=true ->easy_helper f=false ->
forall rs,wreq3 f args'=Some rs ->
(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a /\w2n a+n<=scratchStart) ->
invocation_cell_post c s bd ls'.
Proof.
intros M G Front En H3 Ez rs Wq Rg.
pose proof(proj1 M)as Cs.
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd.
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold apart_span;auto. }
assert(Whole:table_writes_separate bd(set_locals ls'(dec_clock s))c ->invocation_cell_post c s bd ls').
{ intros Writes r t Run _;exact(run_memory_cell bd (set_locals ls'(dec_clock s)) c Cs Writes (bd,set_locals ls'(dec_clock s)) (reached_root _ _)
(checked_callee _ _ _ _ _ _ Cs En) r t Run). }
pose proof H3 as Hf';unfold handled3,mid_helper in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bh]|Bu].
* apply bool_decide_spec in Bz;subst f;rewrite wreq3_memzero in Wq;apply Whole;exact(zero_separated s args' bd ls' rt' rs c Cs En Wq Sep).
* apply bool_decide_spec in Bc;subst f;rewrite wreq3_memcpy in Wq;apply Whole;exact(copy_separated s args' bd ls' rt' rs c Cs En Wq Sep).
* apply bool_decide_spec in Bs;subst f.
rewrite(wreq3_other(strlit "st_be64")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(wreq_st_be64 args' rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En(proj1 ProofBatch0084.QaqS.helper_decls)eq_refl eq_refl)as(w & _ & Ew & _).
apply Whole;exact(st_be64_above s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
* apply bool_decide_spec in Bs;subst f.
rewrite(wreq3_other(strlit "st_be32")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(wreq_st_be32 args' rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En ProofBatch0084.QaqS.sb32_decl eq_refl eq_refl)as(w & _ & Ew & _).
apply Whole;exact(st_be32_above s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))).
* apply bool_decide_spec in Bh;subst f.
destruct(wreq3_sha args' rs Wq)as(a & b & d & -> & ->).
destruct(checked_scalar_call_argument s _ _ bd ls' rt' _ _ _ 2%nat(strlit "out")d Cs En s_decl eq_refl eq_refl)as(o & _ & Eo & _).
destruct(Rg d 32 o(or_introl eq_refl)Eo)as(Lo & Hi).
exact(sha_older_invocation s a b d bd ls' rt' o c M G En Eo ltac:(lia) Front Lo).
* apply bool_decide_spec in Bu;subst f;rewrite u256_wreq3 in Wq.
destruct(wreq_u256 args' rs Wq)as(a0 & d & -> & ->).
destruct(checked_scalar_call_argument s _ [a0;d] bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En QbeO.u256_decl eq_refl eq_refl)as(w & _ & Ew & _).
apply Whole;exact(u256_to_be32_above s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 32 w(or_introl eq_refl)Ew))(proj1(Rg d 32 w(or_introl eq_refl)Ew))).
Qed.
End Qdiy.

Module QbHR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.
Import Qdiy.
Local Definition kr:=strlit "pre_kzg_point_evaluation".
Local Example sha_kept:
keeps_key(strlit "sha_st")after_sha_init(bodyof kr)=true /\
keeps_key(strlit "sha_pad")after_sha_init(bodyof kr)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem kzg_older_checked {F} (contracts:funname->list(nat*N)) (inside:funname->bool)(caller:state 64 F) args ls rt ev c:
chk isW3 wreq3 contracts inside [] [] [] [] (bodyof kr)=true ->
(forall f,inside f=true ->fcheck isW3 wreq3 contracts inside [] f=true) ->
mapped caller ->sha_globals caller sha_state_address sha_pad_address ->
w2n sponge_frontier<=w2n c ->
QJ.entry_call caller kr args (bodyof kr) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof kr)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
invocation_cell_post c caller (bodyof kr) ls.
Proof.
intros Root Fall M G Front Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:portable_precompile kr=true)by(vm_compute;reflexivity).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof kr)en q u ->okGLo (w2n c+8) [] u)by(intros q u _ g k p[]).
assert(Rl:okLo (w2n c+8) [] en)by(intros g k p[]).
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(activation_keeps_cell isW3 (bodyof kr) en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(portable_precompile_handlers _ _ _ _ _ _ C Port Entry) _ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(ev_offset de)as[k|]eqn:K end.
* exact(portable_precompile_ev_store caller s kr args(bodyof kr)ls rt _ _ k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
* exact(act_store_misses_low isW3 wreq3 contracts inside [] scratchStart (w2n c+8) (bodyof kr) en [] [] Ce Hd (N.le_refl _) HAall Root
(okG0 kr scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) Fall b0 e0 _ _ s dst v A K D V c (N.le_refl _)).
+ intros dst D;exact(act_byte_misses_low isW3 wreq3 contracts inside [] scratchStart (w2n c+8) (bodyof kr) en [] [] Ce Hd (N.le_refl _) HAall Root
(okG0 kr scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) Fall b0 e0 _ _ s dst A D c (N.le_refl _)).
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(act_reached _ _ _ _ _ _ _ A)as R.
pose proof(path_code _ _ Ce _ _ R)as Cs.
destruct(easy_helper f)eqn:Ez.
{ assert(Writes:table_writes_separate bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller kr args(bodyof kr)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(charge_gas_writes s actual bd als art ev c Cs Evs En Fr Out).
- exact(heap_helper_stores s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(run_memory_cell bd (set_locals als(dec_clock s)) c Cs Writes (bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) r t Eval). }
assert(H3:handled3 f=true).
{ destruct(handled3 f)eqn:H3;[reflexivity|].
destruct QbsR.b3m_ok as(_ & Cl & Xs & _).
pose proof(proj1(forallb_forall _ _)Xs kr (or_intror(or_introl eq_refl)))as X.
pose proof(excluded_reach hard3b_call hard3b_allowed Cl _ _ _ _ Ce X R)as Bad.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[hard3b_call]in Bad;rewrite Wf,H3 in Bad;discriminate Bad. }
destruct(band_writer_arguments isW3 wreq3 contracts inside [] scratchStart (w2n c+8) (bodyof kr) en [] [] Ce Hd (N.le_refl _) HAall Root
(okG0 kr scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) Fall b0 e0 p s f actual A Here Wf)as(rs & Wq & Rg).
refine(kzg_helper_frame s f actual bd als art c (path_mapped _ en _ _ M R) _ Front En H3 Ez rs Wq Rg).
destruct sha_runtime_checks as(S & P & _).
unfold sha_globals;rewrite(proj2(reached_keeps_key _ _ S _ _ _ _ Ce (proj1 sha_kept) R)),
(proj2(reached_keeps_key _ _ P _ _ _ _ Ce (proj2 sha_kept) R));exact G.
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbHR.

Module QbHS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR.
Definition kzg_root:=strlit "pre_kzg_point_evaluation".
Definition kzg_functions:=Eval vm_compute in rootS3 kzg_root.
Definition kzg_specs:=Eval vm_compute in iter3 16 kzg_functions [].
Definition kzg_contract:=tlook kzg_specs.
Definition kzg_in f:=memb f(kzg_functions).
Example kzg_check:chk isW3 wreq3 kzg_contract kzg_in [] [] [] [] (bodyof kzg_root)=true /\
forallb(fcheck isW3 wreq3 kzg_contract kzg_in [])(kzg_functions)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma kzg_fall f:kzg_in f=true ->fcheck isW3 wreq3 kzg_contract kzg_in [] f=true.
Proof. intro M;pose proof(proj2 kzg_check)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
End QbHS.

Module QbRs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import Qw6 Q1c.
Definition bn_roots:=List.map strlit ["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Definition bn_functions:=Eval vm_compute in flat_map rootS3 bn_roots.
Definition bn_specs:=Eval vm_compute in iter3 16 bn_functions [].
Definition bn_req(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce") then[(0%nat,544)] else
if bool_decide(f=strlit "fq12_frob") then[(0%nat,384)] else tlook bn_specs f.
Definition bn_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12] else [(bn_req f,[])].

Definition bn_in f:=memb f bn_functions.
Example bn_check:forallb(fun r=>chkA isW3 wreq3 bn_contract bn_in [] [] [] [] [] (bodyof r))bn_roots=true /\
forallb(fcheckA isW3 wreq3 bn_contract bn_in [])bn_functions=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma bn_fall f:bn_in f=true ->fcheckA isW3 wreq3 bn_contract bn_in [] f=true.
Proof. intro M;pose proof(proj2 bn_check)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
End QbRs.

Module QcbK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qx4 Qhk Qmv Qah QvU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qhk Qo8 QvK Qab QaB QyE QaZ.
Local Opaque guest_table guestAst evaluate.
 
Import Qw6 Qa9G QaC6.
Section SepA.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Lemma sep_iptr_sound rl {F} H env ie(s:state 64 F) e n a:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->rok rl s ->iptr rl stat env ie e n=true ->eval s e=Some(ValWord a) ->apart_span cell H a n.
Proof.
intros Hd O G Oi R P E;unfold iptr in P.
destruct(ipat2 e)as[[[b E0]k]|]eqn:Ip.
2:{ destruct(gpat2 e)as[[[g E0]k]|]eqn:Gp;[|exact(ptr_apart cell H env s _ n a Hd O P E)].
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(ptr_apart cell H env s _ n a Hd O P E)].
destruct(aget stat g)as[r|]eqn:Ag;[|exact(ptr_apart cell H env s _ n a Hd O P E)].
apply N.leb_le in P;pose proof(gpat2_sound e g E0 k Gp)as ->.
destruct(add_inputs _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(G _ _ _(aget_in _ _ _ Ag)Ea)as Rm;unfold apart_span in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(aev_sound ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite wmul_small by exact Mk';lia);rewrite wmul_small by exact Mk';lia. }
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(ptr_apart cell H env s _ n a Hd O P E)].
pose proof(ipat2_sound e b E0 k Ip)as ->.
destruct(cmem_in _ _ _ P)as(r & Ir & Le).
destruct(add_inputs _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(O _ _ _ Ir Ea)as Rm;unfold apart_span in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(aev_sound ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite wmul_small by exact Mk';lia);rewrite wmul_small by exact Mk';lia.
Qed.
Section ActA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkA_step se env ix ie p(s:state 64 F) q u:lreach b e p s ->chkA isW wreq alts inS stat se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkA]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassignA ie x e0);split;[exact A|split;[|split;[|split]]].
+ exact(sep_decI_ok cell isW wreq (fun _=>[]) inS stat (fun _=>[]) H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassignA_ok isW wreq alts inS s x e0 val ie Ii H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exits_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post [] p ie);split;[exact A|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(post_sound [](p,s)ie None u eq_refl Ii(rok_nil s)H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(gdec_sound ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,ix,(refT [] g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
exact(refT_ok [] g ie s w Ii(rok_nil s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(gdec_sound ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,ix,(refF g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
subst w;exact(refF_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,ix,(refT [] g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;reflexivity.
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkA];rewrite(ifix_closed _ 7 J Cl),!ck_idem;exact A|split;[|split;[|split]]];
[apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end. }
3:{ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _) end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(aconst_eval ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;unfold apart_span in *;lia.
Qed.
Theorem sep_chkA_sound se env ix ie q(u:state 64 F):chkA isW wreq alts inS stat se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' & env' & ix' & ie' & A' & O' & Oi' & Ii' & S');exact(sep_chkA_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActA.
Lemma sep_storeA_site {F} H se env ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkA]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(sep_ptr2_sound cell isW wreq (fun _=>[]) inS stat (fun _=>[]) H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(sep_iptr_sound [] H env ie s de(8*n)dst Hd O Og Ii(rok_nil s)A D)].
Qed.
Lemma sep_byteA_site {F} H se env ix ie de dv(s:state 64 F) dst:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(StoreByte de dv)=true ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof.
intros Hd A O Oi Ii Og D;cbn[chkA]in A;unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(sep_ptr2_sound cell isW wreq (fun _=>[]) inS stat (fun _=>[]) H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(sep_iptr_sound [] H env ie s de 1 dst Hd O Og Ii(rok_nil s)A D)].
Qed.
Lemma sep_wcallA_site {F} H env ix ie f args(s:state 64 F):H<dimword 64 ->cokA isW wreq alts inS stat env ix ie f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->
exists rs,wreq f(map(csub ie)args)=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span cell H a n.
Proof.
intros Hd A Wf O Oi Ii Og;unfold cokA in A;rewrite Wf in A;destruct(wreq f(map(csub ie)args))as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A.
exact(sep_ptr2_sound cell isW wreq (fun _=>[]) inS stat (fun _=>[]) H env _ s x n a Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og(A(x,n)I)E).
Qed.
Lemma sep_entry_okA {F} H(s:state 64 F) f args bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
fcheckA isW wreq alts inS stat f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
chkA isW wreq alts inS stat(params f)(env0(fun _=>fst al)f)[] (ie0A al f)bd=true /\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0A al f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C(vs & Av & L & _)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckA,ie0A,env0,pname,params in *;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
rewrite forallb_forall in Fc;specialize(Fc al Ial).
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(rel_len _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(mmap_nth_rev _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalA.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkA isW wreq alts inS stat se0 en0 [] [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckA isW wreq alts inS stat f=true.
Theorem sep_actA_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkA isW wreq alts inS stat se env ix ie q=true /\sepH cell H env u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkA_sound H rb start C Hd HS _ _ se0 en0 [] [] q u Root Ro(okIx_nil _)(iok_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
pose proof(cokA_of isW wreq alts inS stat se env ix ie p f args Ap Here)as Cok;unfold cokA in Cok;rewrite Wf in Cok.
apply andb_true_iff in Cok as(Si & Ex);apply existsb_exists in Ex as(al & Ial & Alok);unfold altok in Alok;apply andb_true_iff in Alok as(Rooms & Ci).
assert(Oix:okIx(ixi ie++ix)s) by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
pose proof(HGall p s(act_reached isW rb start _ _ _ _ A))as Og.
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(sep_ptr2_sound cell isW wreq (fun _=>[]) inS stat (fun _=>[]) H env _ s _ r a Hd Op Oix Og P(csub_eval ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iarg_ok in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie [] x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(aev_sound ie [] s Iip(rok_nil s)x l h v Ae Ev)as(w & -> & Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs & Av & _);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
pose proof(path_code _ _ C _ _(act_reached isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okA H s f args bd ls rt al Ial Hd Cs En(Fall f Si)Bds Iarg)as(Ab & Ob & Sb & Ib).
refine(sep_chkA_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ _ _ [] _ q u Ab Ob(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actA_store b0 e0 de dv(s:state 64 F) dst v:act isW rb start b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_storeA_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actA_byte b0 e0 de dv(s:state 64 F) dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof.
intros A D;destruct(sep_actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_byteA_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))D).
Qed.
 
Theorem sep_actA_wcall b0 e0 q(s:state 64 F) f args:act isW rb start b0 e0 q s ->calls_here q f args ->isW f=true ->
exists ie rs,iok ie s /\wreq f(map(csub ie)args)=Some rs /\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span cell H a n) /\
forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros A Here Wf;destruct(sep_actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
destruct(sep_wcallA_site H env ix ie f args s Hd(cokA_of isW wreq alts inS stat se env ix ie q f args Ap Here)Wf Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A)))as(rs & Rq & Bd).
exists ie,rs;split;[exact Iip|split;[exact Rq|split;[exact Bd|]]].
intros e v E;exact(csub_eval ie s e v Iip E).
Qed.
End GlobalA.
End SepA.
End QcbK.

Module QcbL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Import Q1c Qw6 QbzN Qbbn QbeO.
Open Scope N_scope.
 
Definition handled5(f:funname):bool:=mid_helper f ||bool_decide(f=strlit "buffer_read") ||bool_decide(f=strlit "u256_to_be32").
Definition hard5_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isWB f && negb(handled5 f) |_=>false end.
Definition hc_table5:=filter(fun it=>negb(handled5(fst it)))hc_table.
Fixpoint hc_grow5(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow5 n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_table5)) end.
Definition hard5_reachers:=Eval vm_compute in hc_grow5 40(filter(fun f=>isWB f && negb(handled5 f))(map fst(functions guestAst))).
Definition hard5_allowed f:=negb(hc_memb f hard5_reachers).
Definition closed5m:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Local Example b5m_ok:forallb(fun r=>chkA isWB wreqB nalts(fun g=>memb g nSB)statT [] [] [] [] (bodyof r))closed5m=true /\
forallb(fcheckA isWB wreqB nalts(fun g=>memb g nSB)statT)nSB=true /\
forallb(fun r=>root_keeps(bodyof r) && portable_precompile r && excludes_site hard5_call hard5_allowed(bodyof r))closed5m=true /\
forallb(excluded_entry hard5_call hard5_allowed)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wreqB_handled f a:handled5 f=true ->easy_helper f=false ->wreqB f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,mid_helper in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Lemma mmap_same {F}(s:state 64 F) g args vs:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->
extra.OPT_MMAP(eval s)args=Some vs ->extra.OPT_MMAP(eval s)(map g args)=Some vs.
Proof.
intros Same;revert vs;induction args as[|a r IH];intros vs E;[exact E|].
cbn[map extra.OPT_MMAP]in E|-*.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[vr|]eqn:Er;[|discriminate E].
rewrite(Same a va Ea),(IH vr eq_refl);exact E.
Qed.
Lemma entry_same {F}(s:state 64 F) g f args bd ls rt:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->
QJ.entry_call s f args bd ls rt ->QJ.entry_call s f(map g args)bd ls rt.
Proof. intros Same(vs & Av & L & Ck);exists vs;split;[exact(mmap_same s g args vs Same Av)|split;[exact L|exact Ck]]. Qed.
Local Opaque guest_table guestAst evaluate dispatcher.
End QcbL.

Module QcbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.
Import Qc8 QbzN.
Import asm.
Theorem buffer_read_body_apart {F}(en:state 64 F)(o sz c:word 64):code en=guest_table ->
FLOOKUP(locals en)(strlit "out")=Some(ValWord o) ->FLOOKUP(locals en)(strlit "size")=Some(ValWord sz) ->
w2n sz+32<dimword 64 ->apart_span c scratchStart o (w2n sz) ->table_writes_separate(function_body guestFn_buffer_read)en c.
Proof.
intros Ce Lo Ls Fit (Room & Gap);rewrite brB_eq.
pose proof ProofBatch0084.QaqS.scratch_room2 as Cl.
apply(act_writes_separate brW brB en c).
- intros b0 e0 de dv s dst v A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;
cbv[brB brI1 brI2 brA1 brMc brMz Qc8.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 de dv s dst A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;
cbv[brB brI1 brI2 brA1 brMc brMz Qc8.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(br_act en _ _ _ _ A)as R.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
pose proof(br_keep(strlit "out")en p s ltac:(vm_compute;reflexivity)R)as Los;rewrite Lo in Los.
pose proof(br_keep(strlit "size")en p s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I.
assert(Nd:br_needs p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;reflexivity).
destruct(br_inv en sz p s Ls R Nd)as(av & La & Lav).
cbv[brB brI1 brI2 brA1 brMc brMz Qc8.subs app]in I.
repeat(destruct I as[<-|I];[cbn[calls_here]in Here;try contradiction|]);[| |destruct I];destruct Here as[<- <-].
+ destruct(ProofBatch0084.QaqS.helper_decls)as(_ & _ & Dc).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "out"))Cs En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Los in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 2%nat(strlit "n")(Var Local(strlit "avail"))Cs En Dc eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;rewrite La in El;injection El as <-.
refine(memcpy_separate_range _ o(w2n av)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
+ destruct(ProofBatch0084.QaqS.helper_decls)as(_ & Dz & _).
assert(Ea:eval s(Op asm.Add[Var Local(strlit "out");Var Local(strlit "avail")])=Some(ValWord(o+av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Los,La;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
assert(Es:eval s(Op asm.Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Lss,La;cbn;reflexivity. }
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
rewrite Ea in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ Cs En Dz eq_refl eq_refl)as(len & _ & El & Hl).
rewrite Es in El;injection El as <-.
assert(Sub:w2n(sz-av)%w=w2n sz-w2n av)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Lav]).
assert(Add:w2n(o+av)%w=w2n o+w2n av)by(apply wadd;lia).
refine(memzero_separate_range _(o+av)%w(w2n(sz-av)%w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|rewrite Sub;lia|rewrite Sub,Add;lia|rewrite Sub,Add;lia].
Qed.
 
Theorem buffer_read_apart {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->QJ.entry_call s(strlit "buffer_read")args bd ls rt ->
forall n d o sz,nth_error args 3=Some n ->nth_error args 4=Some d ->eval s n=Some(ValWord sz) ->eval s d=Some(ValWord o) ->
apart_span c scratchStart o (w2n sz) ->table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En n d o sz Nn Nd En' Ed Room.
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 3%nat(strlit "size")n C En br_decl eq_refl Nn)as(q & _ & Eq & Hq).
rewrite En' in Eq;injection Eq as <-.
pose proof ProofBatch0084.QaqS.scratch_room2 as R2.
exact(buffer_read_body_apart(set_locals ls(dec_clock s))o sz c(C:code(set_locals ls(dec_clock s))=guest_table)Hp Hq ltac:(destruct Room;lia) Room).
Qed.
Lemma buffer_read_wcall_apart {F}(s:state 64 F) args bd ls rt rs c:code s=guest_table ->QJ.entry_call s(strlit "buffer_read")args bd ls rt ->
wreq1(strlit "buffer_read")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n) ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(wreq_buffer_read args rs W)as(b & l & st & n & d & w & -> & Cv & ->).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl eq_refl)as(o & _ & Eo & _).
exact(buffer_read_apart s _ bd ls rt c C En n d o w eq_refl eq_refl(cval_sound s n w Cv)Eo(Rg d(w2n w)o(or_introl eq_refl)Eo)).
Qed.
End QcbM.

Module Qb3H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.
Import Qw6 QcbK QcbL QcbM.
Definition serial_names:=List.map strlit ["st_be64";"st_be32";"bswap64"].
Definition serial_in f:=memb f serial_names.
Definition serial_alts f:=[(sbspec f,[]:list(nat*(N*N)))].
Definition serial_check f x n:=chkA sbW sbreq serial_alts serial_in [] [] [(strlit x,n)] [] [] (bodyof(strlit f)) &&
excludes_site sb_mark serial_in (bodyof(strlit f)).
Example serial_ok:
forallb(fcheckA sbW sbreq serial_alts serial_in [])serial_names=true /\
forallb(excluded_entry sb_mark serial_in)(functions guestAst)=true /\
serial_check "st_be64" "p" 8=true /\serial_check "st_be32" "p" 4=true /\
serial_check "u256_to_be32" "out" 32=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma serial_body {F}(en:state 64 F) (rb:prog 64) x n p c:code en=guest_table ->
chkA sbW sbreq serial_alts serial_in [] [] [(strlit x,n)] [] [] rb=true ->
excludes_site sb_mark serial_in rb=true ->has_word en(strlit x)p ->apart_span c scratchStart p n ->
table_writes_separate rb en c.
Proof.
intros Ce Root X Hp Room.
pose proof(proj1 serial_ok)as Fl;pose proof(proj1(proj2 serial_ok))as Cl.
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HA:forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart).
{ intros y sh args tl u R;exfalso;pose proof(excluded_reach sb_mark serial_in Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached rb en q u ->sepG c scratchStart [] u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart [(strlit x,n)] en).
{ intros y k v[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Room. }
assert(Fall:forall g,serial_in g=true ->fcheckA sbW sbreq serial_alts serial_in [] g=true).
{ intros g I;rewrite forallb_forall in Fl;exact(Fl g(memb_in _ _ I)). }
apply(act_writes_separate sbW rb en c).
- intros b e de dv s dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exfalso;pose proof(excluded_reach sb_mark serial_in Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+ destruct(sep_actA_store c sbW sbreq serial_alts serial_in [] scratchStart _ en [] [(strlit x,n)] Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst v A K D V)as(Fit & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
- intros b e de dv s dst A D E.
destruct(sep_actA_byte c sbW sbreq serial_alts serial_in [] scratchStart _ en [] [(strlit x,n)] Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst A D)as(_ & [Under|Over]);[subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over E)].
- intros b e q s g args bd ls rt _ _ W;discriminate W.
Qed.
End Qb3H.

Module QbHT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.
Import Qw6 QcbK QcbL QcbM Qb3H QbRs Q1c.
Lemma bn_req_handled f a:handled5 f=true ->easy_helper f=false ->wreq3 f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,mid_helper in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Theorem bn_addmul_apart {F}(caller:state 64 F) r args ls rt ev c:
In r bn_roots ->code caller=guest_table ->
QJ.entry_call caller r args (bodyof r) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
table_writes_separate(bodyof r)en c.
Proof.
intros Ir C Entry Ev Fr Below en HAall.
destruct QcbL.b5m_ok as(_ & _ & Rk & Cl).
pose proof(proj1(forallb_forall _ _)(proj1 bn_check) r Ir)as Root;cbv beta in Root.
pose proof(proj1(forallb_forall _ _)Rk r Ir)as Kp;cbv beta in Kp.
apply andb_true_iff in Kp as(Kp & X);apply andb_true_iff in Kp as(Keep & Port).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof r)en q u ->sepG c scratchStart [] u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart [] en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok [] en)by(intros x sh G;discriminate G).
destruct Qb3H.serial_ok as(_ & _ & S64 & S32 & U256).
apply(act_writes_separate isW3(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exact(portable_precompile_ev_store caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
+ pose proof(sep_actA_store c isW3 wreq3 bn_contract bn_in [] scratchStart(bodyof r)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs bn_fall b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actA_byte c isW3 wreq3 bn_contract bn_in [] scratchStart(bodyof r)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs bn_fall b0 e0 de dv s dst A D)as Le.
destruct Le as(_ & [Under|Over]);[subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isW3 wreq3 bn_contract bn_in [] scratchStart(bodyof r)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs bn_fall b0 e0 p s f args' A Here Wf)as(ie & rs & Ii & Wq & Rg & Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(easy_helper f)eqn:Ez.
+ apply orb_true_iff in Ez as[Cg|Hh].
* apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(act_reached _ _ _ _ _ _ _ A))as Evs.
exact(charge_gas_writes s args' bd ls' rt' ev c Cs Evs En Fr Out).
* exact(heap_helper_stores s f args' bd ls' rt' Cs Hh En c).
+ destruct(handled5 f)eqn:Hf.
2:{ exfalso;pose proof(excluded_reach hard5_call hard5_allowed Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[hard5_call]in M;unfold isWB in M;rewrite Wf,Hf in M;discriminate M. }
rewrite(bn_req_handled f _ Hf Ez)in Wq.
set(a2:=map(csub ie)args')in *;clearbody a2.
pose proof Hf as Hf';unfold handled5,mid_helper in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(zero_separated s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(copy_separated s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(wreq_st_be64 a2 rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0084.QaqS.helper_decls)eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in S64;apply andb_true_iff in S64 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw (Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(wreq_st_be32 a2 rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0084.QaqS.sb32_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in S32;apply andb_true_iff in S32 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw (Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(buffer_read_wcall_apart s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(wreq_u256 a2 rs Wq)as(a0 & d & -> & ->).
destruct(checked_scalar_call_argument s _ [a0;d] bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 QbeO.u256_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in U256;apply andb_true_iff in U256 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw (Rg d 32 w(or_introl eq_refl)Ew)).
Qed.
End QbHT.

Module QbW9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.
Import Qud Qc8.
Definition p256_root:=strlit "pre_p256verify".
Definition p256_summary f:=isW1 f ||bool_decide(f=strlit "digits_divmod").
Definition p256_req (f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "digits_divmod") ||easy_helper f then Some []
else if bool_decide(f=strlit "memzero") then wreq1 f args else None.
Definition p256_static:renv:=[(strlit "u256_ws",640)].
Definition p256_names:=Eval vm_compute in filter(fun f=>negb(p256_summary f))(rootS p256_root).
Definition p256_specs:=Eval vm_compute in iter 16 (rootS p256_root) [].
Definition p256_spec:=tlook p256_specs.
Definition p256_in f:=memb f p256_names.
Definition no_limits (_:funname):list(nat*(N*N)):=[].
Example p256_checks:
chkI p256_summary p256_req p256_spec p256_in p256_static no_limits [] [] [] [] (QiS.bodyof p256_root)=true /\
forallb(fcheckI p256_summary p256_req p256_spec p256_in p256_static no_limits)p256_names=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma p256_fall f:p256_in f=true ->fcheckI p256_summary p256_req p256_spec p256_in p256_static no_limits f=true.
Proof. intro M;pose proof(proj2 p256_checks)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
End QbW9.

Module QcQ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.
Import Qbp Qud QD0 QqF Qvy QDS QkO.
Local Opaque guest_table guestAst evaluate.
Local Example digit_facts:
sget (Qhk.params(strlit "digits_divmod")) (strlit "u")=Some One /\
evm_quiet_fn(strlit "digits_divmod")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem sig_digits_frame {F} root (start s:state 64 F) args bd ls rt ws c:
In root closed2 ->mapped s ->
QJ.entry_call s(strlit "digits_divmod")args bd ls rt ->
reached (QiS.bodyof root) start bd (set_locals ls(dec_clock s)) ->
code start=guest_table ->
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->
invocation_cell_post c s bd ls.
Proof.
intros Ir M En At C Ws Fit res last Run Kind.
pose proof(proj1 M)as Cs.
destruct res as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Kind;try contradiction.
2:{ subst tag;exfalso;exact(evm_free_sound (bd,set_locals ls(dec_clock s)) Cs
(quiet_callee _ _ _ _ _ _ Cs En (proj2 digit_facts)) _ _ Run payload eq_refl). }
destruct QDS.dd_lookup as(ps & Lk).
pose proof(QkO.lookup_body s _ _ _ _ _ _ _ _ Cs En Lk)as Body;rewrite Body in At,Run.
destruct(QqF.dd_entry root start _ Ir C At)as(k & Ks & Hm & Nz).
assert(K16:w2n k<=16)by(destruct Ks as[->|[->|[->| ->]]];vm_compute;discriminate).
destruct(QqF.entry_sok _ _ _ _ _ _ Cs En _ _ (proj1 digit_facts))as(vu & U & Sh);destruct(shaped_one vu Sh)as(up & ->).
exact(digits_divmod_frame (set_locals ls(dec_clock s)) last ws k up c ret M U Ws Hm K16 Nz
ltac:(pose proof(w2n_lt c);lia) ltac:(lia) Run).
Qed.
End QcQ2.

Module QbHU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.
Import QbW9 QcQ2 Qud.
Local Opaque guest_table guestAst evaluate.
Local Lemma p256_member:In p256_root closed2.
Proof. right;left;reflexivity. Qed.

Theorem p256_older {F}(caller:state 64 F) args ls rt ev c ws:
mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->
w2n ws+640<=w2n c ->w2n c<=scratchStart ->
QJ.entry_call caller p256_root args (bodyof p256_root) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof p256_root)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
invocation_cell_post c caller (bodyof p256_root) ls.
Proof.
intros M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:portable_precompile p256_root=true)by(vm_compute;reflexivity).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof p256_root)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(c2_keeps p256_root p256_member)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ I) _ _ _ _ Ce (K _ I) R));exact Ws. }
assert(HG:forall p s,reached(bodyof p256_root)en p s ->sepG c scratchStart p256_static s).
{ intros p s R g k v [E|[]] V;injection E as <- <-;rewrite(Keep _ _ R)in V;injection V as <-;unfold apart_span;lia. }
assert(Ro:sepH c scratchStart [] en)by(intros g k p[]).
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(activation_keeps_cell p256_summary (bodyof p256_root) en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(portable_precompile_handlers _ _ _ _ _ _ C Port Entry) _ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(ev_offset de)as[k|]eqn:K end.
* exact(portable_precompile_ev_store caller s p256_root args(bodyof p256_root)ls rt _ _ k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
* destruct(sep_actI_store c p256_summary p256_req p256_spec p256_in p256_static no_limits scratchStart (bodyof p256_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 p256_checks) HG Ro (sok0 en) p256_fall b0 e0 _ _ s dst v A K D V)as(FitD & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
+ intros dst D;destruct(sep_actI_byte c p256_summary p256_req p256_spec p256_in p256_static no_limits scratchStart (bodyof p256_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 p256_checks) HG Ro (sok0 en) p256_fall b0 e0 _ _ s dst A D)as(_ & [Under|Over]);[intro E;subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(act_reached _ _ _ _ _ _ _ A)as R.
pose proof(path_code _ _ Ce _ _ R)as Cs.
destruct(easy_helper f)eqn:Ez.
{ assert(Writes:table_writes_separate bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller p256_root args(bodyof p256_root)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(charge_gas_writes s actual bd als art ev c Cs Evs En Fr Out).
- exact(heap_helper_stores s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(run_memory_cell bd (set_locals als(dec_clock s)) c Cs Writes (bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(sig_digits_frame p256_root en s actual bd als art ws c p256_member
(path_mapped _ en _ _ M R) En _ Ce (Keep _ _ R) Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c p256_summary p256_req p256_spec p256_in p256_static no_limits scratchStart (bodyof p256_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 p256_checks) HG Ro (sok0 en) p256_fall b0 e0 p s f actual A Here Wf)as(rs & Req & Range).
unfold p256_req in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(bool_decide(f=strlit "memzero"))eqn:Zero;[|discriminate Req].
apply bool_decide_spec in Zero;subst f.
pose proof(zero_separated s actual bd als art rs c Cs En Req Range)as Writes.
intros r t Eval _;exact(run_memory_cell bd (set_locals als(dec_clock s)) c Cs Writes (bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbHU.

Module QbXa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.
Import Qud Qc8.
Definition recovery_root:=strlit "pre_ecrecover".
Definition recovery_summary f:=isW1 f ||bool_decide(f=strlit "digits_divmod").
Definition recovery_req (f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "digits_divmod") ||easy_helper f then Some []
else if bool_decide(f=strlit "memzero") || bool_decide(f=strlit "memcpy") ||
bool_decide(f=strlit "buffer_read") || bool_decide(f=strlit "u256_to_be32") ||
bool_decide(f=strlit "keccak256") then wreq1 f args else None.
Definition recovery_static:renv:=[(strlit "u256_ws",640)].
Definition recovery_names:=Eval vm_compute in filter(fun f=>negb(recovery_summary f))(rootS recovery_root).
Definition recovery_specs:=Eval vm_compute in iter 16 (rootS recovery_root) [].
Definition recovery_spec:=tlook recovery_specs.
Definition recovery_in f:=memb f recovery_names.
Definition recovery_limits (_:funname):list(nat*(N*N)):=[].
Example recovery_checks:
chkI recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits [] [] [] [] (QiS.bodyof recovery_root)=true /\
forallb(fcheckI recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits)recovery_names=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma recovery_fall f:recovery_in f=true ->fcheckI recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits f=true.
Proof. intro M;pose proof(proj2 recovery_checks)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
End QbXa.

Module Qdiz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Import Qud QbeO Qaaj QbzN Qc8 Qdy.
Open Scope N_scope.
 




Fixpoint hc_growE(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_growE n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_table)) end.






Lemma wreq_keccak args rs:wreq1(strlit "keccak256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq1;rewrite !(proj2(bool_decide_spec _)eq_refl).
assert(B:forall g,In g[strlit "memzero";strlit "memcpy";strlit "st_be64";strlit "st_be32";strlit "u256_to_be32";strlit "buffer_read"] ->
bool_decide(strlit "keccak256"=g)=false)by(intros g I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I).
rewrite !B by(cbn;tauto).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Local Opaque guest_table guestAst evaluate dispatcher.
End Qdiz.

Module QdiA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.
Import QbT QbDy QsU QoO QeJ QdG Qa1 Qdiz.
Local Opaque evaluate guest_table guestAst.

Theorem recovery_hash_frame {F}(s:state 64 F) args bd ls rt c rs:
code s=guest_table ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
w2n sponge_frontier<=w2n c ->
QJ.entry_call s(strlit "keccak256")args bd ls rt ->
wreq1(strlit "keccak256")args=Some rs ->
(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n) ->
invocation_cell_post c s bd ls.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Front Enter Req Range r t Run Flow.
destruct r as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(evm_free_sound (bd,set_locals ls(dec_clock s)) C
(quiet_callee _ _ _ _ _ _ C Enter ltac:(vm_compute;reflexivity)) _ _ Run payload eq_refl). }
destruct(wreq_keccak args rs Req)as(src & len & dst & -> & ->).
destruct(checked_scalar_call_argument s _ [src;len;dst] bd ls rt _ _ _ 2%nat(strlit "out")dst C Enter
ProofBatch0082.QbDy.observed_keccak_decl eq_refl eq_refl)as(out & -> & Eout & Out).
destruct(checked_scalar_call_argument s _ [src;len;dst] _ ls rt _ _ _ 1%nat(strlit "n")len C Enter
ProofBatch0082.QbDy.observed_keccak_decl eq_refl eq_refl)as(n & _ & _ & Len).
destruct(Range dst 32 out(or_introl eq_refl)Eout)as(Fit & Gap).
pose proof(w2n_lt c)as Limit;pose proof ProofBatch0084.QaqS.scratch_room2 as Hd.
refine(word_keccak256_preserves_frame (set_locals ls(dec_clock s)) t sponge_state_address sponge_pad_address
out (w2n n) ret C St Pad Out _ (w2n_lt n) As Ap ltac:(lia) ltac:(lia) ltac:(lia) Run
(word_points_to c(memory s c)) _ _).
- rewrite n2w_w2n;exact Len.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];destruct Gap;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QdiA.

Module QbHV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.
Import QbXa QdiA QbT Qij QbDy Qb3H QcbM QcQ2 Qud.
Local Opaque guest_table guestAst evaluate.
Local Lemma recovery_member:In recovery_root closed2.
Proof. left;reflexivity. Qed.

Theorem recovery_older {F}(caller:state 64 F) args ls rt ev c ws:
keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier ->
w2n sponge_frontier<=w2n c ->
mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->
w2n ws+640<=w2n c ->w2n c<=scratchStart ->
QJ.entry_call caller recovery_root args (bodyof recovery_root) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof recovery_root)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
invocation_cell_post c caller (bodyof recovery_root) ls.
Proof.
intros Layout Front M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:portable_precompile recovery_root=true)by(vm_compute;reflexivity).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof recovery_root)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(c2_keeps recovery_root recovery_member)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ I) _ _ _ _ Ce (K _ I) R));exact Ws. }
assert(HG:forall p s,reached(bodyof recovery_root)en p s ->sepG c scratchStart recovery_static s).
{ intros p s R g k v [E|[]] V;injection E as <- <-;rewrite(Keep _ _ R)in V;injection V as <-;unfold apart_span;lia. }
assert(Ro:sepH c scratchStart [] en)by(intros g k p[]).
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(activation_keeps_cell recovery_summary (bodyof recovery_root) en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(portable_precompile_handlers _ _ _ _ _ _ C Port Entry) _ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(ev_offset de)as[k|]eqn:K end.
* exact(portable_precompile_ev_store caller s recovery_root args(bodyof recovery_root)ls rt _ _ k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
* destruct(sep_actI_store c recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits scratchStart (bodyof recovery_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 recovery_checks) HG Ro (sok0 en) recovery_fall b0 e0 _ _ s dst v A K D V)as(FitD & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
+ intros dst D;destruct(sep_actI_byte c recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits scratchStart (bodyof recovery_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 recovery_checks) HG Ro (sok0 en) recovery_fall b0 e0 _ _ s dst A D)as(_ & [Under|Over]);[intro E;subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(act_reached _ _ _ _ _ _ _ A)as R.
pose proof(path_code _ _ Ce _ _ R)as Cs.
destruct(easy_helper f)eqn:Ez.
{ assert(Writes:table_writes_separate bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller recovery_root args(bodyof recovery_root)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(charge_gas_writes s actual bd als art ev c Cs Evs En Fr Out).
- exact(heap_helper_stores s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(run_memory_cell bd (set_locals als(dec_clock s)) c Cs Writes (bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(sig_digits_frame recovery_root en s actual bd als art ws c recovery_member
(path_mapped _ en _ _ M R) En _ Ce (Keep _ _ R) Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits scratchStart (bodyof recovery_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 recovery_checks) HG Ro (sok0 en) recovery_fall b0 e0 p s f actual A Here Wf)as(rs & Req & Range).
unfold recovery_req in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(_ || _)%bool eqn:Cases in Req;[|discriminate Req].
repeat rewrite orb_true_iff in Cases.
destruct Cases as[NonHash|Hash].
2:{ apply bool_decide_spec in Hash;subst f.
refine(recovery_hash_frame s actual bd als art c rs Cs _ Front En Req Range).
pose proof(proj1(forallb_forall _ _)ProofBatch0082.QbDy.signature_keccak_keys recovery_root recovery_member)as Keeps.
apply andb_true_iff in Keeps as(Ks & Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Sc & Pc).
unfold keccak_scratch_layout;rewrite(proj2(reached_keeps_key _ _ Sc _ en _ _ Ce Ks R)),
(proj2(reached_keeps_key _ _ Pc _ en _ _ Ce Kp R));exact Layout. }
assert(Writes:table_writes_separate bd(set_locals als(dec_clock s))c).
{ destruct NonHash as[[[Zero|Copy]|Read]|Serial].
- apply bool_decide_spec in Zero;subst f;exact(zero_separated s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Copy;subst f;exact(copy_separated s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Read;subst f;exact(buffer_read_wcall_apart s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Serial;subst f.
destruct(wreq_u256 actual rs Req)as(a0 & d & -> & ->).
destruct(checked_scalar_call_argument s _ [a0;d] bd als art _ _ _ 1%nat(strlit "out")d Cs En QbeO.u256_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
destruct Qb3H.serial_ok as(_ & _ & _ & _ & U256).
unfold serial_check in U256;apply andb_true_iff in U256 as(Rt & Xs).
exact(serial_body (set_locals als(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw (Range d 32 w(or_introl eq_refl)Ew)). }
intros r t Eval _;exact(run_memory_cell bd (set_locals als(dec_clock s)) c Cs Writes (bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbHV.

Module QdiB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import Qw6 Q1c.
Definition pair_roots:=List.map strlit ["pre_alt_bn128_pairing_check"].
Definition pair_functions:=Eval vm_compute in flat_map rootSB pair_roots.
Definition pair_specs:=Eval vm_compute in iter3 16 pair_functions [].
Definition pair_req(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce") then[(0%nat,544)] else
if bool_decide(f=strlit "fq12_frob") then[(0%nat,384)] else tlook pair_specs f.
Definition pair_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12] else [(pair_req f,[])].

Definition pair_in f:=memb f pair_functions.
Example pair_check:forallb(fun r=>chkA isWB wreqB pair_contract pair_in [] [] [] [] [] (bodyof r))pair_roots=true /\
forallb(fcheckA isWB wreqB pair_contract pair_in [])pair_functions=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma pair_fall f:pair_in f=true ->fcheckA isWB wreqB pair_contract pair_in [] f=true.
Proof. intro M;pose proof(proj2 pair_check)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
End QdiB.

Module Qcl2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Import Q1c QuE Qw6 Qxx LinRel Qc8 Qdy Qgf Qa7 Qmv QaW QyG Qaaj QbeN QmX QbzN QaU Qcj Qes QkS.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
 
Lemma deccall_inv {F} k sh f args q(s t:state 64 F) r:evaluate(DecCall k sh f args q,s)=(r,t) ->
(r=None \/r=Some Continue \/exists v,r=Some(Return v)) ->
exists val u last,evaluate(q,set_var k val(set_locals(locals s)u))=(r,last) /\t=set_locals(res_var(locals last)(k,FLOOKUP(locals s)k))last.
Proof.
intros E Nr;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D].
destruct(clock s=?0) eqn:C;[injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r0|] z] eqn:Run;[destruct r0|];
try solve[injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- _;destruct Nr as[D|[D|(v' & D)]];discriminate D].
destruct(evaluate(q,_)) as[r' last] eqn:Body;injection E as <- <-.
exists v,z,last;split;[exact Body|reflexivity].
Qed.
Definition pdB:prog 64:=Seq(Assign Local(strlit "i")(Op asm.Sub[kv "i";panLang.Const(n2w 1)]))
(DecCall(strlit "z")One(strlit "is_zero_bytes")[Op asm.Add[kv "a";Panop Mul[kv "i";panLang.Const(n2w 32)]];panLang.Const(n2w 32)]
(If(Cmp asm.Equal(kv "z")(panLang.Const(n2w 0)))(panLang.Return(kv "i"))panLang.Skip)).
Definition pdW:prog 64:=While(Cmp asm.Lower(panLang.Const(n2w 0))(kv "i"))pdB.
Definition pdBody:prog 64:=Dec(strlit "i")One(kv "n")(Seq pdW(panLang.Return(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)]))).
Lemma pd_eq:function_body guestFn_fq_poly_deg=pdBody.
Proof. reflexivity. Qed.
Lemma pdB_run {F}(s u:state 64 F) r iw:evaluate(pdB,s)=(r,u) ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->
(r=None /\FLOOKUP(locals u)(strlit "i")=Some(ValWord(iw-n2w 1)%w)) \/r=Some(Return(ValWord(iw-n2w 1)%w)) \/
(r<>None /\r<>Some Continue /\forall v,r<>Some(Return v)).
Proof.
intros E Li;unfold pdB in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(Assign _ _ _,s))as[[r1|]m]eqn:Ea.
- injection E as <- <-;right;right.
rewrite evaluate_eqn in Ea;cbn[evaluate_body]in Ea.
destruct(eval s _);[destruct(is_valid_value _ _ _ _);[discriminate Ea|]|];injection Ea as <- _;
(split;[discriminate|split;[discriminate|intros v9 D;discriminate D]]).
- destruct(assign_none _ _ _ _ Ea)as(v1 & Ev1 & ->).
unfold kv in Ev1;cbn[eval extra.OPT_MMAP]in Ev1;rewrite Li in Ev1;cbn in Ev1;injection Ev1 as <-.
set(m:=set_var(strlit "i")(ValWord(iw-n2w 1)%w)s)in E.
assert(Lm:FLOOKUP(locals m)(strlit "i")=Some(ValWord(iw-n2w 1)%w))by exact(setv_here _ _ _).
destruct r as[[| | | |v|tag exn|ev']|];
try(right;right;split;[discriminate|split;[discriminate|intros v' D;discriminate D]];fail).
+ exfalso;destruct(deccall_inv _ _ _ _ _ _ _ _ E(or_intror(or_introl eq_refl)))as(val & u0 & last & Eq & _).
destruct(if_cases _ _ _ _ _ _ Eq)as[(w & _ & Eb)|(Q & _)];[|discriminate Q].
destruct(negb _);rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;[destruct(eval _ _);[destruct(_<=?_)|]|];discriminate Eb.
+ right;left;destruct(deccall_inv _ _ _ _ _ _ _ _ E(or_intror(or_intror(ex_intro _ v eq_refl))))as(val & u0 & last & Eq & _).
destruct(if_cases _ _ _ _ _ _ Eq)as[(w & _ & Eb)|(Q & _)];[|discriminate Q].
destruct(negb _).
* assert(Ei:eval(set_var(strlit "z")val(set_locals(locals m)u0))(kv "i")=Some(ValWord(iw-n2w 1)%w)).
{ unfold kv;cbn[eval];rewrite setv_other by discriminate;exact Lm. }
destruct(encoding_return _ _ _ _ _ Ei Eb)as(-> & _);reflexivity.
* rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;discriminate Eb.
+ left;destruct(deccall_inv _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val & u0 & last & Eq & ->).
destruct(if_cases _ _ _ _ _ _ Eq)as[(w & _ & Eb)|(Q & _)];[|discriminate Q].
destruct(negb _).
* exfalso;rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;destruct(eval _ _);[destruct(_<=?_)|];discriminate Eb.
* rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;injection Eb as <-.
split;[reflexivity|cbn[set_locals locals];rewrite res_var_lookup;destruct(decide _)as[Q|_];[discriminate Q|]].
rewrite setv_other by discriminate;exact Lm.
Qed.
Lemma pdW_ret {F}(nw:word 64):forall(s t:state 64 F) iw r,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->
r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None /\forall v,r<>Some(Return v)).
Proof.
assert(G:forall k(s t:state 64 F) iw r,clock s=k ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->
r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None /\forall v,r<>Some(Return v))).
{ intro k;induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s t iw r Ck Li Bi E.
destruct(while_step _ _ _ _ _ E)as[(w & Gv & W0 & -> & _)|[(w & Gv & Nz & Cl & r1 & u1 & B & Rest)|(Nn & Nr)]];[left;reflexivity| |right;right;exact(conj Nn Nr)].
unfold kv in Gv;cbn[eval]in Gv;rewrite Li in Gv;cbn in Gv;injection Gv as Gv.
pose proof(cmp_true asm.Lower(n2w 0)iw w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;change(w2n(n2w 0:word 64))with 0 in Tr.
assert(Sub:w2n(iw-n2w 1)%w=w2n iw-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia]).
destruct(pdB_run(dec_clock s)u1 r1 iw B Li)as[(-> & Lu)|[->|(N1 & N2 & N3)]].
- destruct Rest as[(_ & E1)|[(Rb & _)|(N1 & _)]];[|discriminate Rb|exfalso;exact(N1 eq_refl)].
assert(Lt:clock u1<k).
{ pose proof(panSem.evaluate_clock _ _ _ _ B)as Cb;change(clock(dec_clock s))with(clock s-1)in Cb;lia. }
exact(IH(clock u1)Lt u1 t _ r eq_refl Lu ltac:(lia) E1).
- destruct Rest as[([Q|Q] & _)|[(Rb & _)|(_ & _ & _ & Rr & _)]];try discriminate Q;[discriminate Rb|].
right;left;exists(iw-n2w 1)%w;split;[exact Rr|lia].
- destruct Rest as[([Q|Q] & _)|[(_ & -> & _)|(_ & _ & _ & Rr & _)]].
+ exfalso;exact(N1 Q).
+ exfalso;exact(N2 Q).
+ left;reflexivity.
+ right;right;subst r;split;[exact N1|exact N3]. }
intros s t iw r;exact(G(clock s)s t iw r eq_refl).
Qed.
 
Theorem fq_poly_deg_ret {F}(en t:state 64 F) nw v:FLOOKUP(locals en)(strlit "n")=Some(ValWord nw) ->
evaluate(function_body guestFn_fq_poly_deg,en)=(Some(Return v),t) ->exists w,v=ValWord w /\(w2n w<w2n nw \/w=(n2w 0-n2w 1)%w).
Proof.
intros Ln E;rewrite pd_eq in E;unfold pdBody in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0 & u1 & V0 & E1 & _);unfold kv in V0;cbn[eval]in V0;rewrite Ln in V0;injection V0 as <-.
destruct(seq_some _ _ _ _ _ E1)as[El|(m & El & Er)].
- destruct(pdW_ret nw _ _ nw _(setv_here _ _ _)(N.le_refl _)El)as[Q|[(w & Q & Bw)|(_ & N)]];[discriminate Q| |exfalso;exact(N v eq_refl)].
injection Q as ->;exists w;split;[reflexivity|left;exact Bw].
- assert(Ev:eval m(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)])=Some(ValWord(n2w 0-n2w 1)%w))by reflexivity.
destruct(encoding_return _ _ _ _ _ Ev Er)as(-> & _);exists(n2w 0-n2w 1)%w;split;[reflexivity|right;reflexivity].
Qed.
 
Definition nost(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>false |_=>true end.
Definition SF:=map strlit["fq_sub";"fq_mul";"u256_add";"mod_sub";"u256_sub";"u256_lt";"u256_add_carry";"mod_half";"u256_is_zero";"modinv_bin";
"fq_inv";"is_zero_bytes";"fq_poly_deg"].
Local Example SF_ok:forallb(fun h=>forallb(fun f=>memb f SF)(callees(bodyof h)))SF=true /\forallb(fun h=>forallb nost(subs(bodyof h)))SF=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma storefree_writes {F} g(en:state 64 F) c:code en=guest_table ->memb g SF=true ->table_writes_separate(bodyof g)en c.
Proof.
intros Code Ig;destruct SF_ok as(Cl & Ns).
assert(Ns':forall h p,In h SF ->In p(subs(bodyof h)) ->nost p=true)
by(intros h p Ih Ip;exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Ns h Ih)p Ip)).
assert(Cl':forall h f,In h SF ->In f(callees(bodyof h)) ->In f SF)
by(intros h f Ih If;exact(memb_in f SF(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Cl h Ih)f If))).
pose proof(memb_in g SF Ig)as Ig'.
assert(Scope:forall p(s:state 64 F),reached(bodyof g)en p s ->exists h,In h SF /\In p(subs(bodyof h))).
{ intros p s R;destruct(reached_closure(bodyof g)en SF Code(fun f I=>Cl' g f Ig' I)Cl' p s R)as[L|X];[exists g;split;[exact Ig'|exact(lreach_sub _ _ _ _ L)]|exact X]. }
split.
- intros de dv s dst v R;destruct(Scope _ _ R)as(h & Ih & Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
- intros de dv s dst R;destruct(Scope _ _ R)as(h & Ih & Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
Qed.
Lemma storefree_call {F}(s:state 64 F) f args bd ls rt c:code s=guest_table ->QJ.entry_call s f args bd ls rt ->memb f SF=true ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof. intros C En M;rewrite(entry_body s f args bd ls rt C En);exact(storefree_writes f(set_locals ls(dec_clock s))c C M). Qed.
Lemma call_ret_none {F} k f args(s u:state 64 F):evaluate(panLang.Call(Some(Some(Local,k),None))f args,s)=(None,u) ->
exists v z,is_valid_value s Local k v=true /\u=set_var k v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z].
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _)eqn:Vv;[injection E as <-;exists v,z;split;[exact Vv|reflexivity]|discriminate E].
Qed.
Lemma comb4_len(v:panSem.v 64):shape_of v=Comb[One;One;One;One] ->length(flatten v)=4%nat.
Proof.
destruct v as[wl|vs|nm vs];cbn;try discriminate;intro Q;injection Q as Q.
destruct vs as[|a[|b[|c[|d[|e r]]]]];cbn in Q;try discriminate Q;injection Q as Qa Qb Qc Qd.
cbn;rewrite !length_app,(one_flatten a Qa),(one_flatten b Qb),(one_flatten c Qc),(one_flatten d Qd);reflexivity.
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
Lemma sm_eq:function_body guestFn_fq_poly_submul=smB.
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
Lemma SMI_wbody {F} dbw q(s:state 64 F) w:eval s(Cmp asm.NotLower(kv "db")(kv "i"))=Some(ValWord w) ->w<>n2w 0 ->
FLOOKUP(locals s)(strlit "db")=Some(ValWord dbw) ->inai q=false ->SMI dbw q(dec_clock s).
Proof.
intros Gv Nz Ld Ai;split;[|intro Q;congruence];intros _.
destruct(cmp_words _ _ _ _ _ Gv)as(a & b & La & Lb);rewrite Ld in La;injection La as <-.
rewrite(cmp_eval _ _ _ _ dbw b Ld Lb)in Gv;injection Gv as Gv.
pose proof(cmp_true asm.NotLower dbw b w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
exists b;split;[exact Lb|].
destruct(N.le_gt_cases(w2n b)(w2n dbw))as[L|L];[exact L|apply(proj2(WORD_LO dbw b))in L;rewrite L in Tr;discriminate Tr].
Qed.
Lemma SMI_decai {F} dbw p q(s:state 64 F) val:c4=shape_of val ->implb(inbody q)(inbody p)=true ->SMI dbw p s ->SMI dbw q(set_var(strlit "ai")val s).
Proof.
intros Sh B1(H1 & _);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite setv_other by discriminate;exact(H1 B1).
- intros _;rewrite setv_here;intros v E;injection E as <-;symmetry;exact Sh.
Qed.
Lemma SMI_subret {F} dbw p q(s u:state 64 F) f args:evaluate(panLang.Call(Some(Some(Local,strlit "ai"),None))f args,s)=(None,u) ->
implb(inbody q)(inbody p)=true ->implb(inai q)(inai p)=true ->SMI dbw p s ->SMI dbw q u.
Proof.
intros E B1 B2(H1 & H2);destruct(call_ret_none _ _ _ _ _ E)as(v & z & Vv & ->);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite setv_other by discriminate;exact(H1 B1).
- intro Q;rewrite Q in B2;cbn in B2;rewrite setv_here;intros v' E';injection E' as <-.
unfold is_valid_value,lookup_kvar in Vv;destruct(FLOOKUP(locals s)(strlit "ai"))as[w|]eqn:La;[|discriminate Vv].
apply bool_decide_spec in Vv;rewrite Vv;exact(H2 B2 w eq_refl).
Qed.
Lemma sm_inv {F}(en:state 64 F) dbw q u:FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->lreach smB en q u ->SMI dbw q u.
Proof.
intros Ld R;induction R as[|p s q u R IH L];[exact(SMI_vac dbw smB en ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))|].
pose proof(lreach_lkeep(strlit "db")smB en p s ltac:(vm_compute;reflexivity)R)as Lds;rewrite Ld in Lds.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qc8.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[
refine(SMI_vac dbw _ _ _ _);vm_compute;reflexivity
|match goal with Hx:evaluate(panLang.Call(Some(Some _,None))_ _,_)=(None,_) |- _=>refine(SMI_subret dbw _ _ _ _ _ _ Hx _ _ IH);vm_compute;reflexivity end
|match goal with Gx:eval _(Cmp asm.NotLower _ _)=Some(ValWord _),Nx:_<>n2w 0 |- _=>refine(SMI_wbody dbw _ _ _ Gx Nx Lds _);vm_compute;reflexivity end
|match goal with Sx:Comb _=shape_of _ |- SMI _ _(set_var(strlit "ai")_ _)=>refine(SMI_decai dbw _ _ _ _ Sx _ IH);vm_compute;reflexivity end
|match goal with Hx:evaluate(?pp,_)=(None,_) |- _=>
pose proof(keeps_local_sound(strlit "i")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K1;
pose proof(keeps_local_sound(strlit "ai")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K2;
refine(SMI_tr dbw _ _ _ _ _ _ K1 K2 IH);vm_compute;reflexivity end
|refine(SMI_tr dbw _ _ _ _ _ _ _ _ IH);[vm_compute;reflexivity|vm_compute;reflexivity|
first[reflexivity|rewrite setv_other by discriminate;reflexivity]|first[reflexivity|rewrite setv_other by discriminate;reflexivity]]].
Qed.
Definition isWsm(f:funname):bool:=bool_decide(f=strlit "fq_mul") ||bool_decide(f=strlit "fq_sub").
Lemma sm_act {F}(en:state 64 F) b0 e0 q u:act isWsm smB en b0 e0 q u ->lreach smB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(calls_callees _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWsm(Qc8.callees smB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Theorem submul_body_writes {F}(en:state 64 F)(aw sw dbw c:word 64):code en=guest_table ->
FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->table_writes_separate(function_body guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12 Ra Hc;rewrite sm_eq.
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0.
apply(act_writes_separate isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1 & H2).
pose proof(lreach_lkeep(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(lreach_lkeep(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qc8.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as <- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw & Li & Bi).
cbn[eval]in V;pose proof(comb4_len v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32;
[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply outside_misses;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]);
[unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia|right;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;
cbv[smB smW smWB smAddr c4 kv Qc8.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
refine(storefree_call s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP guest_table(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)],
(function_body guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem submul_writes {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->QJ.entry_call s(strlit "fq_poly_submul")args bd ls rt ->
forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->
eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra Hc.
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p & -> & Ep & Hp).
rewrite Ea in Ep;injection Ep as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3 & _ & Ep3 & Hp3).
rewrite Es in Ep3;injection Ep3 as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4 & _ & Ep4 & Hp4).
rewrite Ed in Ep4;injection Ep4 as <-.
exact(submul_body_writes(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=guest_table)Hp Hp3 Hp4 B12 Ra Hc).
Qed.
End Qcl2.

Module QdiC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Import Q1c QuE Qw6 Qc8 Qdy Qgf Qa7 Qmv QaW QyG Qaaj QmX QaU Qcj Qes QkS QaM Qcl2 QbzN QoQ.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QaC6.
Theorem submul_body_apart {F}(en:state 64 F)(aw sw dbw c:word 64):code en=guest_table ->
FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->apart_span c scratchStart aw 416 ->table_writes_separate(function_body guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12 (Ra & Gap);rewrite sm_eq.
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0.
apply(act_writes_separate isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1 & H2).
pose proof(lreach_lkeep(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(lreach_lkeep(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qc8.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as <- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw & Li & Bi).
cbn[eval]in V;pose proof(comb4_len v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32;
[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply outside_misses;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]);
[unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;
cbv[smB smW smWB smAddr c4 kv Qc8.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
refine(storefree_call s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP guest_table(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)],
(function_body guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem submul_apart {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->QJ.entry_call s(strlit "fq_poly_submul")args bd ls rt ->
forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->
eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->apart_span c scratchStart aw 416 ->table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra.
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p & -> & Ep & Hp).
rewrite Ea in Ep;injection Ep as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3 & _ & Ep3 & Hp3).
rewrite Es in Ep3;injection Ep3 as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4 & _ & Ep4 & Hp4).
rewrite Ed in Ep4;injection Ep4 as <-.
exact(submul_body_apart(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=guest_table)Hp Hp3 Hp4 B12 Ra).
Qed.
End QdiC.

Module QdiD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Import Q1c QuE Qw6 Qc8 Qdy Qgf Qa7 Qmv QaW QyG Qaaj QmX QaU Qcj Qes QkS QaM Qcl2 QbzN QoQ.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QaC6 QdiC QXP QalI.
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
Definition roomv(v:panSem.v 64):=exists p,v=ValWord p /\apart_span c scratchStart p 416.
Definition good(x:varname)(v:panSem.v 64):=(inG x=true ->roomv v) /\(inD x=true ->degv v) /\(inC x=true ->shape_of v=Comb[One;One;One;One]).
Definition VInv {F}(s:state 64 F):=forall x v,FLOOKUP(locals s)x=Some v ->good x v.
Definition vcons(x:varname):bool:=inG x||inD x||inC x.
Definition degcall(f:funname)(args:list(exp 64)):bool:=bool_decide(f=strlit "fq_poly_deg") &&
match args with [_;panLang.Const k]=>w2n k=?13 |_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x && inG y |_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with
| Assign Local x e=>if vcons x then copyok x e else true
| Dec x _ e b=>(if vcons x then copyok x e else true) && vframed b
| DecCall x sh f args b=>(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 sh) else true) && vframed b
| While _ b=>vframed b
| Seq a b|If _ a b=>vframed a && vframed b
| panLang.Call(Some(None,None))_ _=>true
| panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x && degcall f args else true
| panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true
| _=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N & N3);apply orb_false_iff in N as(N1 & N2);split;[|split];intro Q;congruence. Qed.
Lemma VInv_set {F}(s:state 64 F) x v:VInv s ->good x v ->VInv(set_var x v s).
Proof.
intros I G y w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[<-|N];[intros[= <-];exact G|exact(I y w)].
Qed.
Lemma VInv_restore {F}(s u:state 64 F) x:VInv s ->VInv u ->VInv(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros Is Iu y w;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Ex|N];[subst;exact(Is _ w)|exact(Iu y w)].
Qed.
Example pd_decl:FLOOKUP guest_table(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma degcall_ret {F}(s:state 64 F) f args vs b ls sh v z:code s=guest_table ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df & Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:QJ.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa & wb & -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _ <-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY |++ list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))
by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(fq_poly_deg_ret _ _ w v Ln E)as(w' & -> & B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F) r,code s=guest_table ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;exact I0].
destruct(negb _);[|injection E as <- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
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
Lemma copy_good {F}(st:state 64 F) x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx & Gy).
cbn[eval]in E;destruct(I _ _ E)as(R & _);destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F) x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F) x f args vs b ls sh v z:code st=guest_table ->(if vcons x then inD x && degcall f args else true)=true ->
extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->
evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx & Dc);destruct(D_disj _ Dx)as(Gx & Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F) x shd f args vs b ls sh v z:code st=guest_table ->
(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 shd) else true)=true ->shape_of v=shd ->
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
+ assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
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
assert(Cz:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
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
intros(w' & Q & [B|M]) L;injection Q as <-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia) B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
 
Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' & Q & [B|M]) B1 L;injection Q as <-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
 
Definition fqB:prog 64:=Eval cbv[function_body guestFn_fq12_inv] in function_body guestFn_fq12_inv.
Lemma fqB_eq:function_body guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x |_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x |[]=>false end.
Definition fcls(q:prog 64):nat:=match q with
| DecCall x _ _ _ _=>if bool_decide(x=strlit "d0") then 1 else if bool_decide(x=strlit "linv") then 1 else
if bool_decide(x=strlit "cf") then 2 else if bool_decide(x=strlit "qz") then 3 else if bool_decide(x=strlit "ri") then 4 else 0
| Dec x _ _ _=>if bool_decide(x=strlit "lead") then 1 else if bool_decide(x=strlit "top") then 2 else
if bool_decide(x=strlit "qj") then 3 else if bool_decide(x=strlit "si") then 4 else 0
| Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0
| panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else
if callhead f args "fq_poly_submul" "tmp" then 3 else 0
| Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1
| Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0
| Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz") then 3 else 0
| _=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\
1<=w2n w1 /\w2n w1<=w2n w0 /\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u /\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[] end.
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
Lemma keys_kept_r {F} a(s u:state 64 F) r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->
forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(keeps_local_sound k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=guest_table ->evaluate(a,s)=(None,u) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F) r:vframed b=true ->code s=guest_table ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F) x v:good x v ->((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->
NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite setv_other by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F) x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->
NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as <-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(cmp_false asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F) w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->
NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I & HA & _).
destruct(HA Cp)as(w1 & L1 & B1).
destruct(cmp_words _ _ _ _ _ G)as(w0 & w1' & L0 & L1');rewrite L1 in L1';injection L1' as <-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(cmp_true asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F) x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->
exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(cmp_true asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F) w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F) w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F) x sh f args q body ls rt val u0:code s=guest_table ->vframed(DecCall x sh f args q)=true ->
QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs & Av & L & Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V & _).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F) x k body ls rt val u0:inG x=true ->code s=guest_table ->
QJ.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k ->
(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(alloc_apart c s u0 _ body ls rt k val C En eq_refl HA E)as(p & -> & B);unfold apart_span in B.
destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exists p;split;[reflexivity|unfold apart_span;lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F) q u:code en=guest_table ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(lreach_code _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qc8.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[
match goal with Hx:eval _ ?e=Some ?v |- NI _(set_var ?x ?v _)=>
refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end
|match goal with En:QJ.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val = ?sh
|- NI ?qq(set_var ?x ?val(set_locals _ _))=>
first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]] end
|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>
first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity] end
|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue |- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end
|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0 |- NI _(dec_clock _)=>
first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity
|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity] end
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity
|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||
bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F) b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(calls_callees _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qc8.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F) x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p /\apart_span c scratchStart p 416.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
 
Lemma mem_call {F}(s:state 64 F) f args bd ls rt x p k:code s=guest_table ->QJ.entry_call s f args bd ls rt ->
(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
FLOOKUP(locals s)x=Some(ValWord p) ->apart_span c scratchStart p (w2n k) ->table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room;unfold apart_span in Room;pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0.
destruct(ProofBatch0084.QaqS.helper_decls)as(_ & Dz & Dc).
destruct Cs as[(-> & ->)|(sr & -> & ->)].
- destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(memzero_separate_range _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
- destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(memcpy_separate_range _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x && (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with
| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") && roomok x k
| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") && roomok x k
| _=>false end.
Lemma mem_site {F}(s:state 64 F) f args bd ls rt dw:code s=guest_table ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->
apart_span c scratchStart dw 384 ->QJ.entry_call s f args bd ls rt ->memok f args=true ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M;destruct(ProofBatch0084.QaqS.helper_decls)as(_ & Dz & Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
table_writes_separate bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr & -> & ->)];
[destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & _ & Eb & _)
|destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & _ & Eb & _)];
cbn[eval]in Eb;exists base;exact Eb. }
destruct Ex as(p & Lx).
unfold roomok in Rk;apply orb_true_iff in Rk as[Rk|Rk];apply andb_true_iff in Rk as(Rx & Kk);apply N.leb_le in Kk.
- destruct(group_room s x _ I Rx Lx)as(p' & Q & Rp);injection Q as <-.
exact(mem_call s f args bd ls rt x p k C En Cs Lx ltac:(unfold apart_span in *;lia)).
- apply bool_decide_spec in Rx;subst x;rewrite Ld in Lx;injection Lx as <-.
exact(mem_call s f args bd ls rt _ dw k C En Cs Ld ltac:(unfold apart_span in *;lia)). }
unfold memok in M;
repeat match type of M with context[match ?y with _=>_ end]=>destruct y end;try discriminate M;
apply andb_true_iff in M as(Fz & Rk);apply bool_decide_spec in Fz;
first[exact(Gen _ _ Rk(or_introl(conj Fz eq_refl)))|exact(Gen _ _ Rk(or_intror(ex_intro _ _(conj Fz eq_refl))))].
Qed.
Lemma sub_B {F}(s:state 64 F) bd ls rt p:code s=guest_table ->NI p s ->fcls p=2%nat ->
QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");
Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & HB & _) Cp En;destruct(HB Cp)as(w0 & w1 & L0 & L1 & B1 & B01 & B0).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(submul_apart s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp).
Qed.
Lemma sub_C {F}(s:state 64 F) bd ls rt p:code s=guest_table ->NI p s ->fcls p=3%nat ->
QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");
Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & _ & HC & _) Cp En;destruct(HC Cp)as(j & Lj & Bj).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(submul_apart s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp).
Qed.
Theorem fq12_body_apart {F}(en:state 64 F)(dw:word 64):code en=guest_table ->
FLOOKUP(locals en)(strlit "d")=Some(ValWord dw) ->apart_span c scratchStart dw 384 ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
table_writes_separate(function_body guestFn_fq12_inv)en c.
Proof.
intros Ce Ld Rd I0 HA;rewrite fqB_eq.
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0.
assert(Site:forall p(s:state 64 F),lreach fqB en p s ->code s=guest_table /\FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) /\NI p s).
{ intros p s R;split;[exact(lreach_code _ _ _ _ Ce R)|split;[rewrite(lreach_lkeep(strlit "d")fqB en p s ltac:(vm_compute;reflexivity)R);exact Ld|exact(f_inv en p s Ce I0 HA R)]]. }
assert(W:forall dst v,apart_span c scratchStart dst (8*N.of_nat(length(flatten v))) ->misses_words c dst(flatten v)).
{ intros dst v B;unfold apart_span in B;apply outside_misses;lia. }
apply(act_writes_separate isWF fqB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs & Lds & H);pose proof H as(I & _ & HB & _ & HD).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qc8.subs app]in I1.
apply W;unfold apart_span in Rd|-*.
repeat(destruct I1 as[E|I1];[first[discriminate E|injection E as <- <-]|]);[..|destruct I1].
+ cbn[eval]in D;destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)D)as(p & Q & Rp);unfold apart_span in Rp;injection Q as <-.
cbn in V;injection V as <-;cbn;lia.
+ cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p & -> & Rp);unfold apart_span in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-;cbn in V;injection V as <-;cbn.
rewrite N.mod_small;unfold scratchStart in *;lia.
+ cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p & -> & Rp);unfold apart_span in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-;cbn in V;injection V as <-;cbn.
rewrite N.mod_small;unfold scratchStart in *;lia.
+ cbn[eval]in D;destruct(group_room s(strlit "s1")_ I ltac:(vm_compute;reflexivity)D)as(p & Q & Rp);unfold apart_span in Rp;injection Q as <-.
cbn in V;injection V as <-;cbn;lia.
+ destruct(HB eq_refl)as(w0 & w1 & L0 & L1 & B1 & B01 & B0).
cbn[eval]in V;pose proof(comb4_len v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Lq;[|discriminate D].
destruct(group_room s(strlit "q")_ I ltac:(vm_compute;reflexivity)Lq)as(p & -> & Rp);unfold apart_span in Rp.
rewrite L0,L1 in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
assert(Mu:w2n((w0-w1)*n2w 32)%w=(w2n w0-w2n w1)*32)
by(rewrite w2n_mul_small;rewrite Sub;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia].
+ destruct(HD eq_refl)as(iw & Li & Bi).
cbn[eval]in V;pose proof(comb4_len v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Lds,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(Mu:w2n(iw*n2w 32)%w=w2n iw*32)
by(rewrite w2n_mul_small;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(f_act en _ _ _ _ A))as I1;
cbv[fqB Qc8.subs app]in I1;repeat(destruct I1 as[I1|I1];[discriminate I1|]);destruct I1.
- intros b0 e0 p s f args bd ls rt A Here Wf En;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs & Lds & H);pose proof H as(I & _).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qc8.subs app]in I1.
repeat(destruct I1 as[<-|I1];[cbn[calls_here]in Here;try contradiction|]);[..|destruct I1];destruct Here as[<- <-].
all:first[
exact(storefree_call s _ _ bd ls rt c Cs En ltac:(vm_compute;reflexivity))
|match goal with En:QJ.entry_call _ ?f _ _ _ _ |- _=>exact(heap_helper_stores s f _ bd ls rt Cs ltac:(vm_compute;reflexivity)En c) end
|exact(mem_site s _ _ bd ls rt dw Cs I Lds Rd En ltac:(vm_compute;reflexivity))
|exact(sub_B s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En)
|exact(sub_C s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En)].
Qed.
Example fq_decl:FLOOKUP guest_table(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem fq12_apart {F}(s:state 64 F) args bd ls rt d dw:code s=guest_table ->QJ.entry_call s(strlit "fq12_inv")args bd ls rt ->
nth_error args 0=Some d ->eval s d=Some(ValWord dw) ->apart_span c scratchStart dw 384 ->
(forall y sh a tl(u:state 64 F),reached bd(set_locals ls(dec_clock s))(DecCall y sh(strlit "alloc")a tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Nd Ed Rd HA;pose proof En as(vs & Av & _).
destruct(entry2 s _ _ _ _ args vs bd ls rt C fq_decl Av En)as(wd & wa & -> & -> & ->).
destruct(mmap_nth _ _ _ 0 _ Av Nd)as(y & Ny & Ey);rewrite Ed in Ey;injection Ey as <-;cbn in Ny;injection Ny as <-.
match goal with |- table_writes_separate _ ?en c=>refine(fq12_body_apart en _ C _ Rd _ _) end;
[cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity| |intros y sh a tl u R;exact(HA y sh a tl u(lreach_reached _ _ _ _ R))].
intros x v L;destruct(vcons x)eqn:V;[exfalso|exact(good_free x v V)].
cbn[set_locals locals]in L;rewrite FLOOKUP_FUPDATE_LIST in L.
unfold vcons,inG,inD,inC in V;repeat rewrite orb_true_iff in V;destruct V as[[V|V]|V];apply existsb_exists in V as(g & Ig & Eg);apply bool_decide_spec in Eg;subst g;
repeat(destruct Ig as[<-|Ig];[vm_compute in L;discriminate L|]);destruct Ig.
Qed.

End Protected.
End QdiD.

Module QdiE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Import Q1c QuE Qw6 Qc8 Qdy Qgf Qa7 Qmv QaW QyG Qaaj QmX QaU Qcj Qes QkS QaM Qcl2 QbzN QoQ.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
 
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
match args with [_;panLang.Const k]=>w2n k=?13 |_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x && inG y |_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with
| Assign Local x e=>if vcons x then copyok x e else true
| Dec x _ e b=>(if vcons x then copyok x e else true) && vframed b
| DecCall x sh f args b=>(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 sh) else true) && vframed b
| While _ b=>vframed b
| Seq a b|If _ a b=>vframed a && vframed b
| panLang.Call(Some(None,None))_ _=>true
| panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x && degcall f args else true
| panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true
| _=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N & N3);apply orb_false_iff in N as(N1 & N2);split;[|split];intro Q;congruence. Qed.
Lemma VInv_set {F}(s:state 64 F) x v:VInv s ->good x v ->VInv(set_var x v s).
Proof.
intros I G y w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[<-|N];[intros[= <-];exact G|exact(I y w)].
Qed.
Lemma VInv_restore {F}(s u:state 64 F) x:VInv s ->VInv u ->VInv(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros Is Iu y w;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Ex|N];[subst;exact(Is _ w)|exact(Iu y w)].
Qed.
Example pd_decl:FLOOKUP guest_table(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma degcall_ret {F}(s:state 64 F) f args vs b ls sh v z:code s=guest_table ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df & Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:QJ.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa & wb & -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _ <-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY |++ list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))
by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(fq_poly_deg_ret _ _ w v Ln E)as(w' & -> & B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F) r,code s=guest_table ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;exact I0].
destruct(negb _);[|injection E as <- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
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
Lemma copy_good {F}(st:state 64 F) x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx & Gy).
cbn[eval]in E;destruct(I _ _ E)as(R & _);destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F) x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F) x f args vs b ls sh v z:code st=guest_table ->(if vcons x then inD x && degcall f args else true)=true ->
extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->
evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx & Dc);destruct(D_disj _ Dx)as(Gx & Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F) x shd f args vs b ls sh v z:code st=guest_table ->
(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 shd) else true)=true ->shape_of v=shd ->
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
+ assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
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
assert(Cz:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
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
intros(w' & Q & [B|M]) L;injection Q as <-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia) B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
 
Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' & Q & [B|M]) B1 L;injection Q as <-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
 
Definition fqB:prog 64:=Eval cbv[function_body guestFn_fq12_inv] in function_body guestFn_fq12_inv.
Lemma fqB_eq:function_body guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x |_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x |[]=>false end.
Definition fcls(q:prog 64):nat:=match q with
| DecCall x _ _ _ _=>if bool_decide(x=strlit "d0") then 1 else if bool_decide(x=strlit "linv") then 1 else
if bool_decide(x=strlit "cf") then 2 else if bool_decide(x=strlit "qz") then 3 else if bool_decide(x=strlit "ri") then 4 else 0
| Dec x _ _ _=>if bool_decide(x=strlit "lead") then 1 else if bool_decide(x=strlit "top") then 2 else
if bool_decide(x=strlit "qj") then 3 else if bool_decide(x=strlit "si") then 4 else 0
| Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0
| panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else
if callhead f args "fq_poly_submul" "tmp" then 3 else 0
| Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1
| Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0
| Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz") then 3 else 0
| _=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\
1<=w2n w1 /\w2n w1<=w2n w0 /\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u /\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[] end.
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
Lemma keys_kept_r {F} a(s u:state 64 F) r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->
forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(keeps_local_sound k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=guest_table ->evaluate(a,s)=(None,u) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F) r:vframed b=true ->code s=guest_table ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F) x v:good x v ->((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->
NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite setv_other by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F) x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->
NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as <-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(cmp_false asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F) w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->
NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I & HA & _).
destruct(HA Cp)as(w1 & L1 & B1).
destruct(cmp_words _ _ _ _ _ G)as(w0 & w1' & L0 & L1');rewrite L1 in L1';injection L1' as <-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(cmp_true asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F) x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->
exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(cmp_true asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F) w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F) w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F) x sh f args q body ls rt val u0:code s=guest_table ->vframed(DecCall x sh f args q)=true ->
QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs & Av & L & Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V & _).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F) x k body ls rt val u0:inG x=true ->code s=guest_table ->
QJ.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k ->
(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(alloc_dest s u0 _ body ls rt k val C En eq_refl HA E)as(p & -> & B).
destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exists p;split;[reflexivity|lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F) q u:code en=guest_table ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(lreach_code _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qc8.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[
match goal with Hx:eval _ ?e=Some ?v |- NI _(set_var ?x ?v _)=>
refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end
|match goal with En:QJ.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val = ?sh
|- NI ?qq(set_var ?x ?val(set_locals _ _))=>
first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]] end
|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>
first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity] end
|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue |- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end
|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0 |- NI _(dec_clock _)=>
first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity
|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity] end
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity
|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||
bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F) b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(calls_callees _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qc8.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F) x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p /\w2n p+416<=scratchStart.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
 
Lemma mem_call {F}(s:state 64 F) f args bd ls rt c x p k:code s=guest_table ->QJ.entry_call s f args bd ls rt ->
(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+w2n k<=scratchStart ->scratchStart<=w2n c ->table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room Hc;pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0.
destruct(ProofBatch0084.QaqS.helper_decls)as(_ & Dz & Dc).
destruct Cs as[(-> & ->)|(sr & -> & ->)].
- destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(memzero_reached_writes _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
- destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(memcpy_reached_writes _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x && (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with
| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") && roomok x k
| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") && roomok x k
| _=>false end.
Lemma mem_site {F}(s:state 64 F) f args bd ls rt c dw:code s=guest_table ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->
w2n dw+384<=scratchStart ->QJ.entry_call s f args bd ls rt ->memok f args=true ->scratchStart<=w2n c ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M Hc;destruct(ProofBatch0084.QaqS.helper_decls)as(_ & Dz & Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
table_writes_separate bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr & -> & ->)];
[destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & _ & Eb & _)
|destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & _ & Eb & _)];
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
Lemma sub_B {F}(s:state 64 F) bd ls rt c p:code s=guest_table ->NI p s ->fcls p=2%nat ->
QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");
Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->scratchStart<=w2n c ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & HB & _) Cp En Hc;destruct(HB Cp)as(w0 & w1 & L0 & L1 & B1 & B01 & B0).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(submul_writes s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp Hc).
Qed.
Lemma sub_C {F}(s:state 64 F) bd ls rt c p:code s=guest_table ->NI p s ->fcls p=3%nat ->
QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");
Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->scratchStart<=w2n c ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & _ & HC & _) Cp En Hc;destruct(HC Cp)as(j & Lj & Bj).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(submul_writes s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp Hc).
Qed.


Example fq_decl:FLOOKUP guest_table(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
 
End QdiE.

Module QbRt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Import Q1c Qw6 QcbL QdM Qaa QbzN QbeO.

Open Scope N_scope.
 
Definition pR:=strlit "pre_alt_bn128_pairing_check".
Definition handledP(f:funname):bool:=handled5 f ||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Definition hardP_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isWB f && negb(handledP f) |_=>false end.
Definition hc_tableP:=filter(fun it=>negb(handledP(fst it)))hc_table.
Fixpoint hc_growP(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_growP n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_tableP)) end.
Definition hardP_reachers:=Eval vm_compute in hc_growP 40(filter(fun f=>isWB f && negb(handledP f))(map fst(functions guestAst))).
Definition hardP_allowed f:=negb(hc_memb f hardP_reachers).
Definition bnI:=strlit "bn254_init".
Local Example pm_ok:forallb(excluded_entry hardP_call hardP_allowed)(functions guestAst)=true /\excludes_site hardP_call hardP_allowed(bodyof pR)=true /\
In pR closed5 /\portable_precompile pR=true /\
chkA isW1 wreq1 nalts(fun g=>memb g [])statB [] [] [] [] (bodyof bnI)=true /\
forallb(fun f=>isW1 f)(Qc8.callees(bodyof bnI))=true /\
forallb(fun p=>match p with panLang.Store de _=>match ev_offset de with Some _=>false |None=>true end |_=>true end)(Qc8.subs(bodyof bnI))=true /\
wreqB(strlit "fq12_inv")=fun args=>match args with [d;_]=>Some[(d,384)] |_=>None end.
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;auto 10|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|reflexivity]]]]]]]. Qed.
Import QdiE.
Local Opaque guest_table guestAst evaluate dispatcher.

Section Pairing.
Context {F:Type}(caller:state 64 F)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis C:code caller=guest_table.
Hypothesis Entry:QJ.entry_call caller pR args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:frame_record ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:marked_cells rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
 
Hypothesis HGB:forall q(u:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))q u ->okG scratchStart statB u.




End Pairing.
End QbRt.

Module QbHW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlQ Qu9.
Import QkI QaNp QjZ Qvj QrX.
Import QaqS QaA5 Qrk QUJ QvK QmX QQ Qlw QwO Qya Qhk Q1E Qafw Q20 Qax QsJ QiS.
Open Scope N_scope.
Import QaC6 Qa9G Qyp QaL0.
Import QXP Qbbn.
Import Qa0q QalI.
Import QbsR QbeO QbeN Qaaj Qdy QaUJ QbsP QbsQ QqN Qzk Qbp1 Qts Qbep QtH Qap Qa63.
Import Qw6 QcbK QcbL QcbM Qb3H QbRs Q1c.
Import QdiB QdiD QbRt Qcyz QbzM Qc8.
Local Opaque guest_table guestAst evaluate dispatcher.
Theorem pairing_older {F}(caller:state 64 F) args ls rt ev c:
code caller=guest_table ->
QJ.entry_call caller pR args (bodyof pR) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof pR)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
(forall q u,reached(bodyof pR)en q u ->bn_workspace_rooms u) ->
invocation_cell_post c caller (bodyof pR) ls.
Proof.
intros C Entry Ev Fr Below en HAall Warm res last Run Flow.
destruct QbRt.pm_ok as(Cl & X & _ & Port & _ & _ & _ & Wfq).
pose proof(proj1(forallb_forall _ _)(proj1 pair_check) pR (or_introl eq_refl))as Root;cbv beta in Root.
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0084.QaqS.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof pR)en q u ->sepG c scratchStart [] u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart [] en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok [] en)by(intros x sh G;discriminate G).
destruct Qb3H.serial_ok as(_ & _ & S64 & S32 & U256).
refine(activation_keeps_cell isWB (bodyof pR) en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(portable_precompile_handlers _ _ _ _ _ _ C Port Entry) _ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(ev_offset de)as[k|]eqn:K end.
* exact(portable_precompile_ev_store caller s pR args(bodyof pR)ls rt _ _ k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
* pose proof(sep_actA_store c isWB wreqB pair_contract pair_in [] scratchStart(bodyof pR)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs pair_fall b0 e0 _ _ s dst v A K D V)as Le.
destruct Le as(Fit & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
+ intros dst D E.
pose proof(sep_actA_byte c isWB wreqB pair_contract pair_in [] scratchStart(bodyof pR)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs pair_fall b0 e0 _ _ s dst A D)as Le.
destruct Le as(_ & [Under|Over]);[subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isWB wreqB pair_contract pair_in [] scratchStart(bodyof pR)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs pair_fall b0 e0 p s f args' A Here Wf)as(ie & rs & Ii & Wq & Rg & Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(handledP f)eqn:Hp.
2:{ exfalso;pose proof(excluded_reach hardP_call hardP_allowed Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[hardP_call]in M;rewrite Wf,Hp in M;discriminate M. }
unfold handledP in Hp;apply orb_true_iff in Hp as[Hp|Bf];[apply orb_true_iff in Hp as[H5|Bb]|].
2:{ apply bool_decide_spec in Bb;subst f.
pose proof(Qc8.entry_body s _ args' bd ls' rt' Cs En)as Eb.
assert(Eb':bd=bodyof bnI)by(rewrite Eb;reflexivity);clear Eb;subst bd.
intros rr t Eval _.
pose proof(bn_warm_return (set_locals ls'(dec_clock s)) (Warm _ _ (act_reached _ _ _ _ _ _ _ A)))as G.
change(evaluate(bodyof bnI,set_locals ls'(dec_clock s))=(Some(panSem.Return(ValWord(n2w 0))), empty_locals(set_locals ls'(dec_clock s))))in G.
rewrite G in Eval;injection Eval as <- <-;reflexivity. }
all: assert(Whole:table_writes_separate bd(set_locals ls'(dec_clock s))c ->invocation_cell_post c s bd ls')
by(intros Writes rr t Eval _;exact(run_memory_cell bd (set_locals ls'(dec_clock s)) c Cs Writes (bd,set_locals ls'(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) rr t Eval)).
all: apply Whole.
2:{ apply bool_decide_spec in Bf;subst f;rewrite Wfq in Wq.
destruct args' as[|d[|a[|x r]]];cbn in Wq;try discriminate Wq;injection Wq as <-.
destruct(checked_scalar_call_argument s _ _ bd ls' rt' _ _ _ 0%nat(strlit "d")d Cs En ltac:(vm_compute;reflexivity) eq_refl eq_refl)as(dw & _ & Ed & _).
refine(fq12_apart c s _ bd ls' rt' d dw Cs En eq_refl Ed
(Rg _ 384 dw(or_introl eq_refl)(Same _ _ Ed))_).
intros y sh a2 tl u R1;apply HAall with(y:=y)(sh:=sh)(args':=a2)(tl:=tl).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ (act_reached _ _ _ _ _ _ _ A)(call_child p s _ _ _ _ _ Here En))R1).
}
destruct(easy_helper f)eqn:Ez.
+ apply orb_true_iff in Ez as[Cg|Hh].
* apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller pR args(bodyof pR)ls rt ev C Port Entry Ev _ _(act_reached _ _ _ _ _ _ _ A))as Evs.
exact(charge_gas_writes s args' bd ls' rt' ev c Cs Evs En Fr Out).
* exact(heap_helper_stores s f args' bd ls' rt' Cs Hh En c).
+ rewrite(wreqB_handled f _ H5 Ez)in Wq.
set(a2:=map(csub ie)args')in *;clearbody a2.
pose proof H5 as Hf';unfold handled5,mid_helper in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(zero_separated s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(copy_separated s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(wreq_st_be64 a2 rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0084.QaqS.helper_decls)eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in S64;apply andb_true_iff in S64 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw (Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(wreq_st_be32 a2 rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0084.QaqS.sb32_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in S32;apply andb_true_iff in S32 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw (Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(buffer_read_wcall_apart s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(wreq_u256 a2 rs Wq)as(a0 & d & -> & ->).
destruct(checked_scalar_call_argument s _ [a0;d] bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 QbeO.u256_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in U256;apply andb_true_iff in U256 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw (Rg d 32 w(or_introl eq_refl)Ew)).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbHW.

Module QcbN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qx4 Qhk Qmv Qah QvU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qhk Qo8 QvK Qw6 Qyd LinDom Qgf Qx4 Qdy.
Local Opaque guest_table guestAst evaluate.
Import LinRel QaC6.
Section SeparatedLinearRooms.
Variable cell:word 64.
 
Definition signed_span (H:N)(p:word 64)(n:Z):Prop:=
(Z.of_N(w2n p)+n<=Z.of_N H /\
(Z.of_N(w2n p)+n<=Z.of_N(w2n cell) \/ Z.of_N(w2n cell)+8<=Z.of_N(w2n p)))%Z.
Lemma signed_span_nat H p n:signed_span H p (Z.of_N n) <->apart_span cell H p n.
Proof. unfold signed_span,apart_span;lia. Qed.
Definition sepRm {F} H(rm:rmE)(s:state 64 F):=forall x L px,In(x,L)rm ->FLOOKUP(locals s)x=Some(ValWord px) ->
exists v,leval s L=Some v /\signed_span H px v.
Lemma rooms_of_apart {F} H env rm(s:state 64 F) x L px:sepH cell H env s ->sepRm H rm s ->In L(rooms_of env rm x) ->FLOOKUP(locals s)x=Some(ValWord px) ->
exists v,leval s L=Some v /\signed_span H px v.
Proof.
intros O Om I Lx;unfold rooms_of in I;apply in_app_or in I as[I|I];apply in_map_iff in I as([x' c] & <- & I);apply filter_In in I as(I & B);
apply bool_decide_spec in B;cbn in B;subst x'.
- exists(Z.of_N c);rewrite leval_const;split;[reflexivity|];apply signed_span_nat;exact(O x c px I Lx).
- exact(Om x c px I Lx).
Qed.
Section Rooms.
Variable env:renv.
Variable rm:rmE.
Variable ie:ienv.
Variable R:list lin.
Lemma pokR_apart {F} H(s:state 64 F) de n d:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->rok_lin R s ->pokR env rm ie R de n=true ->(0<=n)%Z ->
eval s de=Some(ValWord d) ->signed_span H d n.
Proof.
intros Hd O Om Ii Rk P Np E;unfold pokR in P;destruct(pdec de)as[[x o]|]eqn:Pd;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx & I & En).
destruct(pdec_eval s de x o d Pd E)as(px & ov & Lx' & Eo & ->).
destruct(rooms_of_apart H env rm s x Lx px O Om I Lx')as(vx & Ex & Bx).
destruct(lb_sound ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
pose proof(ent_sound ie R s _ _ Ii Rk En(leval_add s _ _ _ _(leval_sub s _ _ _ _ Ub Ex)(leval_const s n)))as W.
destruct(fit_add px ov H vx b n Hd (proj1 Bx)(proj2 Bo)ltac:(lia)Np)as(Ad & _);unfold signed_span in *;rewrite Ad;lia.
Qed.
Lemma drm_apart {F} H(s:state 64 F) y e val:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->rok_lin R s ->eval s e=Some val ->
sepRm H(drm env rm ie R y e)(set_var y val s).
Proof.
intros Hd O Om Ii Rk E x L px I Lx;unfold drm in I;destruct(pdec e)as[[x0 o]|]eqn:Pd;[|destruct I].
destruct(bool_decide(x0=y))eqn:Xy;[destruct I|];assert(Nxy:x0<>y) by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xy;discriminate Xy).
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|destruct I];destruct(memv y Uo)eqn:My;[destruct I|].
apply in_flat_map in I as(L0 & I0 & I);destruct(negb(memv y L0) && ent ie R(lsub Uo L0))eqn:C;[|destruct I].
destruct I as[Eq|[]];injection Eq as <- <-;apply andb_true_iff in C as(M0 & En);apply negb_true_iff in M0.
rewrite setv_here in Lx;injection Lx as ->.
destruct(pdec_eval s e x0 o px Pd E)as(p0 & ov & Lx0 & Eo & Qd).
destruct(rooms_of_apart H env rm s x0 L0 p0 O Om I0 Lx0)as(vx & Ex & Bx).
destruct(lb_sound ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
pose proof(ent_sound ie R s _ _ Ii Rk En(leval_sub s _ _ _ _ Ub Ex))as W.
destruct(fit_add p0 ov H vx b 0 Hd (proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad & _).
exists(vx-b)%Z;split;[|unfold signed_span in *;rewrite Qd,Ad;lia].
assert(Ml:memv y(lsub L0 Uo)=false) by exact(memv_sub y L0 Uo M0 My).
rewrite(leval_set s y _ _ Ml);exact(leval_sub s _ _ _ _ Ex Ub).
Qed.
End Rooms.
Definition sep_prel(H:N)(jp:nat*plin)(vs:list(panSem.v 64)):=forall p,nth_error vs(fst jp)=Some(ValWord p) ->
exists pv,pval(snd jp)vs=Some pv /\signed_span H p pv.
Lemma prelok_apart {F} H env rm ie R(s:state 64 F) args vs jp:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->rok_lin R s ->
extra.OPT_MMAP(eval s)args=Some vs ->prelok env rm ie R args jp=true ->sep_prel H jp vs.
Proof.
intros Hd O Om Ii Rk Av P p Np;unfold prelok in P;destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P].
destruct(pdec e)as[[x o]|]eqn:Pd;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx & I & C);apply andb_true_iff in C as(E1 & E2).
destruct(mmap_nth _ _ _ _ e Av Ne)as(v & Nv & Ev);rewrite Np in Nv;injection Nv as <-.
destruct(pdec_eval s e x o p Pd Ev)as(px & ov & Lx' & Eo & ->).
destruct(rooms_of_apart H env rm s x Lx px O Om I Lx')as(vx & Ex & Bx).
destruct(lb_sound ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
destruct(psub_sound ie R args s vs true _ U Ii Rk Av Ps)as(pv & u & Pv & Eu & Bu).
pose proof(ent_sound ie R s _ _ Ii Rk E1(leval_sub s _ _ _ _ Ub Ex))as W1.
pose proof(ent_sound ie R s _ _ Ii Rk E2(leval_sub s _ _ _ _(leval_add s _ _ _ _ Ub Eu)Ex))as W2.
destruct(fit_add px ov H vx b 0 Hd (proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad & _).
exists pv;split;[exact Pv|unfold signed_span in *;rewrite Ad;lia].
Qed.
End SeparatedLinearRooms.
End QcbN.

Module Qcl3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qx4 Qhk Qmv Qah QvU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qhk Qo8 QvK Qw6 Qyd LinDom LinRel Qab QaB QyE QaZ QoQ Qdy.
Local Opaque guest_table guestAst evaluate.
Import Qxx QaC6 Qa9G QcbK QcbN.
Section SeparatedR.
Variable cell:word 64.
Definition sepR {F} H(lr:lrE)(s:state 64 F):=sepRm cell H(fst lr)s /\rok_lin(snd lr)s.
Lemma sepR_keep {F} H lr pr(s u:state 64 F):sepR H lr s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepR H(ckR pr lr)u.
Proof.
intros(Om & Rk)K;split.
- intros x L px I Lx;cbn[fst ckR]in I;apply filter_In in I as(I & P);apply andb_true_iff in P as(Px & PL).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v & Ev & B);exists v;split;[rewrite(leval_keep s u pr L PL K);exact Ev|exact B].
- intros L I;cbn[snd ckR]in I;apply filter_In in I as(I & P);destruct(Rk L I)as(v & Ev & B);exists v;split;[rewrite(leval_keep s u pr L P K);exact Ev|exact B].
Qed.
Lemma sepR_same {F} H lr(s u:state 64 F):locals u=locals s ->sepR H lr s ->sepR H lr u.
Proof.
intros Q(Om & Rk);split.
- intros x L px I Lx;rewrite Q in Lx;destruct(Om x L px I Lx)as(v & Ev & B);exists v;split;[rewrite(leval_agree s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
- intros L I;destruct(Rk L I)as(v & Ev & B);exists v;split;[rewrite(leval_agree s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
Qed.
Lemma sepR_nil {F} H(s:state 64 F):sepR H([],[])s.
Proof. split;[intros x L px[]|intros L[]]. Qed.
Lemma sep_gaddR_ok {F} H ie lr(s:state 64 F) pos g w:iok ie s ->sepR H lr s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->sepR H(gaddR pos ie g lr)s.
Proof. intros Ii(Om & Rk)G P;split;[exact Om|exact(rok_app _ _ s(grel_sound ie(snd lr)s pos g w Ii Rk G P)Rk)]. Qed.
Lemma sepRm_app {F} H A B(s:state 64 F):sepRm cell H A s ->sepRm cell H B s ->sepRm cell H(A++B)s.
Proof. intros RA RB x L px I;apply in_app_or in I as[I|I];[exact(RA x L px I)|exact(RB x L px I)]. Qed.
Lemma sep_decR_ok {F} H env ie lr(s:state 64 F) y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR H lr s ->eval s e=Some val ->
sepR H(decR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii(Om & Rk)E;pose proof(sepR_keep H lr(neqv y)s(set_var y val s)(conj Om Rk)(fun k K=>set_var_key s y val k(neqv_true y k K)))as(Om' & Rk').
split;[exact(sepRm_app H _ _ _(drm_apart cell env(fst lr)ie(snd lr)H s y e val Hd O Om Ii Rk E)Om')|exact(rok_app _ _ _(drel_sound ie(snd lr)s y e val Ii Rk E)Rk')].
Qed.
Lemma sep_postR_ok {F} H ie lr p(s t:state 64 F):iok ie s ->sepR H lr s ->evaluate(p,s)=(None,t) ->sepR H(postR ie p lr)t.
Proof.
intros Ii OR E;assert(Kp:forall k,keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) by(intros k K;exact(keeps_local_sound k(p,s)K None t E(or_introl eq_refl))).
pose proof(sepR_keep H lr _ s t OR Kp)as Df.
destruct p;try exact Df;cbn[postR].
destruct(exitsS(refT [] e ie)p1)eqn:X;[|exact Df].
assert(G0:eval s e=Some(ValWord(n2w 0))).
{ pose proof E as E';rewrite evaluate_eqn in E';cbn[evaluate_body]in E';rewrite ?fix_clock_evaluate in E'.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E'.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok [] e ie s w Ii(rok_nil s)G Nz)E').
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;reflexivity. }
destruct OR as(Om & Rk);destruct Df as(Om' & Rk');split;[exact Om'|].
apply rok_app;[|exact Rk'].
pose proof(grel_sound ie(snd lr)s false e(n2w 0)Ii Rk G0 ltac:(rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity))as Gr.
intros L I;apply filter_In in I as(I & Pk);destruct(Gr L I)as(v & Ev & B);exists v;split;[rewrite(leval_keep s t _ L Pk Kp);exact Ev|exact B].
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
Lemma sep_prelokS_sound {F} H env ix ie R(s:state 64 F) args vs jp:H<dimword 64 ->sepH cell H env s ->okIx ix s ->iok ie s ->rok_lin R s ->sepG cell H stat s ->
extra.OPT_MMAP(eval s)args=Some vs ->prelokS stat env ix ie R args jp=true ->sep_prel cell H jp vs.
Proof.
intros Hd O Oi Ii Rk Og Av P p Np;unfold prelokS in P.
destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lmax ie U)as[c|]eqn:Mx;[|discriminate P].
destruct(mmap_nth _ _ _ _ e Av Ne)as(v & Nv & Ev);rewrite Np in Nv;injection Nv as <-.
pose proof(sep_ptr2_sound cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env(ixi ie++ix)s(csub ie e)(Z.to_N c)p Hd O
(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og P(csub_eval ie s e _ Ii Ev))as B.
destruct(psub_sound ie R args s vs true _ U Ii Rk Av Ps)as(pv & t & Pv & Et & Bt).
destruct(lmax_sound ie s U c Ii Mx)as(t' & Et' & Bc);rewrite Et in Et';injection Et' as <-.
exists pv;split;[exact Pv|unfold signed_span,apart_span in *;lia].
Qed.
Lemma sep_cokR_req {F} H env lr ix ie(s:state 64 F) f args vs:H<dimword 64 ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->
cokR isW alts inS stat prel prr env lr ix ie f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->sep_prel cell H jp vs) /\(forall P,In P(prr f) ->prr_holds P vs).
Proof.
intros Hd O(Om & Rk)Oi Ii Og C Av;unfold cokR in C;apply andb_true_iff in C as(C & Cr);apply andb_true_iff in C as(_ & Cp).
rewrite forallb_forall in Cp,Cr;split.
- intros jp I;pose proof(Cp jp I)as P0;apply orb_true_iff in P0 as[P|P].
+ exact(prelok_apart cell H env(fst lr)ie(snd lr)s args vs jp Hd O Om Ii Rk Av P).
+ exact(sep_prelokS_sound H env ix ie(snd lr)s args vs jp Hd O Oi Ii Rk Og Av P).
- intros P I;exact(prrok_sound ie(snd lr)s args vs P Ii Rk Av(Cr P I)).
Qed.
Section ActR.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F) f args vs body ls rt val u,code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkR_step se env lr ix ie p(s:state 64 F) q u:lreach b e p s ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->
sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkR]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+ exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ exact(sep_decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postR ie p lr),(ck(fun k=>keeps_local k p)ix),(postS ie p);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sep_postR_ok H ie lr p s u Ii OR H0).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postS_sound ie p s u Ii H0).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(gdec_sound ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok [] g ie s w Ii(rok_nil s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(gdec_sound ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0))) by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(ckR(fun k=>keeps_local k p)lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;reflexivity.
+ exact(sepR_same H _ s(dec_clock s)eq_refl(sep_gaddR_ok H J _ s true g w(Mono s Ii)(sepR_keep H lr _ s s OR(fun k _=>eq_refl))H0 Pw)).
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ckR(fun k=>keeps_local k p)lr),(ck(fun k=>keeps_local k p)ix),J;
split;[cbn[chkR];rewrite(ifix_closed _ 7 J Cl),!ck_idem,ckR_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(sepR_keep H lr _ s u OR);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(sepR_keep H lr _ s _ OR);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd |None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+ assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _) end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(aconst_eval ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;unfold apart_span in *;lia.
+ assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)
by(intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>neqv_true key k K(eq_sym Q))))as(Om' & Rk').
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
destruct(lb_sound ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv & -> & l0 & h0 & El & _ & Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x L px[Eq|[]];injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-.
exists l0;split;[rewrite(leval_agree s _ La(fun k I=>Kk k(fun Q=>memv_false key La k M I(eq_sym Q))));exact El|unfold signed_span,apart_span in *;lia].
* apply rok_app;[|exact Rk'].
refine(rrel_sound ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w & pv & -> & Pv & B);exists w,pv;split;[apply setv_here|split;assumption].
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
* lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w & -> & Bw) end.
assert(Ii':iok ie(set_locals(locals s)u)) by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(iok_set key(lo,hi)ie _ w Ii' Bw).
* apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end.
Qed.
Theorem sep_chkR_sound se env lr ix ie q(u:state 64 F):chkR isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' & env' & lr' & ix' & ie' & A' & O' & OR' & Oi' & Ii' & S');exact(sep_chkR_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActR.
Lemma sep_storeR_site {F} H se env lr ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om & Rk)Oi Ii Og So D V;cbn[chkR]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(sep_ptr2_sound cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(sep_iptr_sound cell isW (fun _ _=>None) alts inS stat [] H env ie s de(8*n)dst Hd O Og Ii(rok_nil s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia) D);unfold signed_span,apart_span in *;lia.
Qed.
Lemma sep_byteR_site {F} H se env lr ix ie de dv(s:state 64 F) dst:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(StoreByte de dv)=true ->
sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof.
intros Hd A O(Om & Rk)Oi Ii Og D;cbn[chkR]in A;apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(sep_ptr2_sound cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(sep_iptr_sound cell isW (fun _ _=>None) alts inS stat [] H env ie s de 1 dst Hd O Og Ii(rok_nil s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de 1 dst Hd O Om Ii Rk A ltac:(lia) D);unfold signed_span,apart_span in *;lia.
Qed.
Lemma entry_sepR {F} H(s:state 64 F) f args vs bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->fcheckR isW alts inS stat rets prel prr rrel f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
(forall jp,In jp(prel f) ->sep_prel cell H jp vs) ->(forall P,In P(prr f) ->prr_holds P vs) ->
chkR isW alts inS stat rets prel prr rrel(params f)(env0(fun _=>fst al)f)(lr0 prel prr f)[] (ie0A al f)bd=true /\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\iok(ie0A al f)(set_locals ls(dec_clock s)) /\sepR H(lr0 prel prr f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C En Av Fc Sp Ip Pr Pq.
assert(LR:sepR H(lr0 prel prr f)(set_locals ls(dec_clock s))).
{ unfold fcheckR in Fc;destruct En as(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
set(x0:=set_locals(FEMPTY |++ ZIP(MAP fst ps,vs))(dec_clock s)).
assert(PN:forall i,(i<length ps)%nat ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros i Li;unfold x0,pname,params;cbn[locals set_locals];rewrite D;destruct(nth_error ps i)as[[x sh]|]eqn:Ni;[|apply nth_error_None in Ni;lia].
apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Ni;reflexivity]. }
assert(PNx:forall P:plin,forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P)=true ->forall i,In i(map fst(snd P)) ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros P Fb i I;apply in_map_iff in I as([i' a] & <- & I);rewrite forallb_forall in Fb;pose proof(Fb _ I)as Li;apply Nat.ltb_lt in Li;exact(PN i' Li). }
apply andb_true_iff in Fc as(Fc & _);apply andb_true_iff in Fc as(Fp & Fq).
rewrite forallb_forall in Fp,Fq;split.
- intros x L px I Lx;unfold lr0 in I;cbn[fst]in I;apply in_map_iff in I as([j P] & Eq & I);injection Eq as <- <-;cbn[fst snd]in Lx|-*.
pose proof(Fp _ I)as Fj;cbn[fst snd]in Fj;apply andb_true_iff in Fj as(Lj & Ft);apply Nat.ltb_lt in Lj.
change(FLOOKUP(locals x0)(pname f j)=Some(ValWord px))in Lx;rewrite(PN j Lj)in Lx;destruct(Pr _ I px Lx)as(pv & Pv & B).
exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(leval_ptrans x0 f P vs(PNx P Ft));exact Pv.
- intros L I;unfold lr0 in I;cbn[snd]in I;apply in_map_iff in I as(P & <- & I).
destruct(Pq _ I)as(pv & Pv & B);exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(leval_ptrans x0 f P vs(PNx P(Fq _ I)));exact Pv. }
destruct En as(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C in L.
unfold fcheckR,ie0A,env0,pname,params in Fc,Sp,Ip|-*;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
apply andb_true_iff in Fc as(_ & Fa).
rewrite forallb_forall in Fa;specialize(Fa al Ial).
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fa as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split;[|split;[|exact LR]]].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(rel_len _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(mmap_nth_rev _ _ _ j _ Av Nv)as(xe & Nx & Ex).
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
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkR isW alts inS stat rets prel prr rrel se0 en0 lrs [] [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rl:sepR H lrs start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckR isW alts inS stat rets prel prr rrel f=true.
Hypothesis HRall:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRRall:forall(s:state 64 F) f args vs body ls rt val u,code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Theorem sep_actR_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->
exists se env lr ix ie,chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true /\sepH cell H env u /\sepR H lr u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H rb start C Hd HS _ _ HRall HRRall se0 en0 lrs [] [] q u Root Ro Rl(okIx_nil _)(iok_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
pose proof(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie p f args Ap Here)as Cok.
pose proof En as En0;destruct En0 as(vs & Av & _).
pose proof(HGall p s(act_reached isW rb start _ _ _ _ A))as Og.
destruct(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip Og Cok Av)as(Pr & Pq).
unfold cokR in Cok;rewrite Wf in Cok;apply andb_true_iff in Cok as(Cok & _);apply andb_true_iff in Cok as(Cok & _).
apply andb_true_iff in Cok as(Si & Ex);apply existsb_exists in Ex as(al & Ial & Alok);unfold altokR in Alok;apply andb_true_iff in Alok as(Rooms & Ci).
assert(Oix:okIx(ixi ie++ix)s) by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(sep_ptr2_sound cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env _ s _ r a Hd Op Oix Og P(csub_eval ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iargR in P;cbn[fst snd]in P;rewrite N in P.
destruct(lbi ie(snd lr)x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(mmap_nth _ _ _ j x Av N)as(v & _ & Ev).
destruct(lbi_sound ie(snd lr)s x l h v Iip(proj2 ORp)Ae Ev)as(w & -> & Bw);exists w;split;[exact Ev|lia]. }
pose proof(path_code _ _ C _ _(act_reached isW rb start _ _ _ _ A))as Cs.
destruct(entry_sepR isW alts inS stat rets prel prr rrel H s f args vs bd ls rt al Ial Hd Cs En Av(Fall f Si)Bds Iarg Pr Pq)as(Ab & Ob & Sb & Ib & Rb).
refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ HRall HRRall _ _ _ [] _ q u Ab Ob Rb(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actR_store b0 e0 de dv(s:state 64 F) dst v:act isW rb start b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(sep_storeR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst v Hd Ap K Op ORp Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actR_byte b0 e0 de dv(s:state 64 F) dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof.
intros A D;destruct(sep_actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(sep_byteR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst Hd Ap Op ORp Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))D).
Qed.
 
Theorem sep_actR_wcall b0 e0 q(s:state 64 F) f args vs:act isW rb start b0 e0 q s ->calls_here q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->sep_prel cell H jp vs) /\(forall P,In P(prr f) ->prr_holds P vs).
Proof.
intros A Here Av;destruct(sep_actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie q f args Ap Here)Av).
Qed.
End GlobalR.
End SeparatedR.
End Qcl3.

Module Qcl4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ Qah QvU QmX QiS.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qrk Qyx Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qes QtN QyG.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QuE QcbN QaC6 Qcl3.
Definition modexp_static:renv:=[(strlit "pre_hdr_buf",96)].
Example modexp_check:chkR isWR ralts(fun g=>memb g rS)modexp_static retsR prelR prrR rrelR [] [] ([],[]) [] [] (bodyof mR)=true /\
forallb(fcheckR isWR ralts(fun g=>memb g rS)modexp_static retsR prelR prrR rrelR)rS=true /\root_keeps(bodyof mR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma modexp_fall f:memb f rS=true ->fcheckR isWR ralts(fun g=>memb g rS)modexp_static retsR prelR prrR rrelR f=true.
Proof. intro M;pose proof(proj1(proj2 modexp_check))as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Section Apart7.
Variable cell:word 64.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Start:sepG cell H modexp_static start.
Lemma modexp_globals q(u:state 64 F):reached(bodyof mR)start q u ->sepG cell H modexp_static u.
Proof.
intros R g n p I L;assert(J:In(g,n)statT)by(destruct I as[<-|[]];right;right;left;reflexivity).
pose proof(proj2(proj2 modexp_check))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ J) _ _ _ _ C (K _ J) R))in L.
exact(Start g n p I L).
Qed.
Lemma modexp_locals:sepH cell H [] start.
Proof. intros x c p []. Qed.
Theorem apart7_wcall b0 e0 q(s:state 64 F) f args vs:act isWR(bodyof mR)start b0 e0 q s ->calls_here q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prelR f) ->sep_prel cell H jp vs) /\(forall P,In P(prrR f) ->prr_holds P vs).
Proof.
exact(sep_actR_wcall cell isWR ralts _ modexp_static retsR prelR prrR rrelR H(bodyof mR)start [] [] ([],[])C Hd HS HAall(proj1 modexp_check)modexp_globals modexp_locals(sepR_nil cell H start)(sok7 start)
modexp_fall(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 q s f args vs).
Qed.
Ltac pvs Q:=cbv beta iota delta[pval fst snd]in Q;repeat(erewrite pvt_cons in Q by reflexivity);rewrite pvt_nil in Q;cbv beta iota delta[option_map fst snd]in Q;apply(f_equal(fun o=>match o with Some z=>z |None=>0%Z end))in Q;cbv beta iota in Q;rewrite<-Q in *.
 
Theorem apart7_divmnu b0 e0 q(s:state 64 F) args vq vr vu vm vv vn vun vvn:act isWR(bodyof mR)start b0 e0 q s ->calls_here q(strlit "bn_divmnu")args ->
extra.OPT_MMAP(eval s)args=Some[vq;vr;vu;vm;vv;vn;vun;vvn] ->
exists m n,vm=ValWord m /\vn=ValWord n /\w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,vq=ValWord p ->apart_span cell H p (8*w2n m)) /\(forall p,vr=ValWord p ->apart_span cell H p (8*w2n n)) /\
(forall p,vun=ValWord p ->apart_span cell H p (8*w2n m+8)) /\(forall p,vvn=ValWord p ->apart_span cell H p (8*w2n n)).
Proof.
intros A Here Av;destruct(apart7_wcall b0 e0 q s _ args _ A Here Av)as(Pr & Pq);rewrite prelR_divmnu in Pr;rewrite prrR_divmnu in Pq.
destruct(Pq _(or_introl eq_refl))as(pv & Pv & B).
destruct vm as[[m]| |],vn as[[n]| |];try(cbn in Pv;discriminate Pv).
pvs Pv.
destruct(Pq _(or_intror(or_introl eq_refl)))as(pv1 & Pv1 & B1);pvs Pv1.
destruct(Pq _(or_intror(or_intror(or_introl eq_refl))))as(pv2 & Pv2 & B2);pvs Pv2.
exists m,n;split;[reflexivity|split;[reflexivity|]];split;[lia|split;[lia|split;[lia|]]].
split;[|split;[|split]];intros p ->.
- destruct(Pr _(or_introl eq_refl)p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold signed_span,apart_span in *;lia.
- destruct(Pr _(or_intror(or_introl eq_refl))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold signed_span,apart_span in *;lia.
- destruct(Pr _(or_intror(or_intror(or_introl eq_refl)))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold signed_span,apart_span in *;lia.
- destruct(Pr _(or_intror(or_intror(or_intror(or_introl eq_refl))))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold signed_span,apart_span in *;lia.
Qed.
End Apart7.
End Qcl4.

Module QdiF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qx4 Qhk Qmv Qah QvU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qhk Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qab QaB QyE QaZ QoQ Qdy QaM QzF QsG QxS.
Local Opaque guest_table guestAst evaluate.
Import QDB QaC6 Qa9G QcbK QcbN Qcl3.
 
Section SeparatedL.
Variable cell:word 64.
Lemma sep_asgR_ok {F} H env ie lr(s:state 64 F) y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->eval s e=Some val ->
sepR cell H(asgR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii OR E;unfold asgR;destruct(subpat y e)as[c|]eqn:Sp;[|exact(sep_decR_ok cell H env ie lr s y e val Hd O Ii OR E)].
pose proof(subpat_sound y e c Sp)as ->.
destruct(ent ie(snd lr)_)eqn:En;[|exact(sepR_keep cell H lr(neqv y)s _ OR(fun k K=>set_var_key s y val k(neqv_true y k K)))].
destruct(sub_inputs s _ _ _ E)as(w & c' & Ew & Ec & ->);cbn[eval]in Ew,Ec;injection Ec as <-.
destruct OR as(Om & Rk).
pose proof(ent_sound ie(snd lr)s _ _ Ii Rk En(leval_sub s _ _ _ _(leval_const s _)(leval_lx s y w Ew)))as Le.
split.
- intros x L px I Lx;apply in_map_iff in I as([x0 L0] & Eq & I);injection Eq as <- <-;apply filter_In in I as(I & Nx);cbn[fst snd]in *.
apply negb_true_iff in Nx;assert(Nxy:x0<>y) by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Nx;discriminate Nx).
rewrite set_var_key in Lx by(intro Q;exact(Nxy(eq_sym Q))).
destruct(Om x0 L0 px I Lx)as(v & Ev & B);exists v;split;[exact(leval_shift s y w c L0 v Ew ltac:(lia) Ev)|exact B].
- intros L I;apply in_map_iff in I as(L0 & <- & I);destruct(Rk L0 I)as(v & Ev & B).
exists v;split;[exact(leval_shift s y w c L0 v Ew ltac:(lia) Ev)|exact B].
Qed.
Lemma sep_postL_ok {F} H env ie lr p(s t:state 64 F):H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->evaluate(p,s)=(None,t) ->sepR cell H(postL env ie p lr)t.
Proof.
intros Hd O Ii OR E;destruct p;try exact(sep_postR_ok cell H ie lr _ s t Ii OR E).
destruct v;[|exact(sep_postR_ok cell H ie lr _ s t Ii OR E)].
destruct(assign_none _ _ _ _ E)as(val & Ev & ->);exact(sep_asgR_ok H env ie lr s _ _ val Hd O Ii OR Ev).
Qed.
 
Lemma sep_cdkeep_ok {F} H j b lr(s u:state 64 F) wj wj':sepR cell H lr s ->(forall k,keeps_local k b=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->
FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->w2n wj'<=w2n wj ->sepR cell H(cdkeep j b lr)u.
Proof.
intros(Om & Rk)K Ls Lu Le.
assert(T:forall L v,lkeep(fun k=>keeps_local k b || bool_decide(k=j))L=true ->(0<=?coefv j L)%Z=true ->leval s L=Some v ->
exists v',leval u L=Some v' /\(v'<=v)%Z).
{ intros L v Kp Cn Ev;apply Z.leb_le in Cn.
assert(Kk:forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k I N;unfold lkeep in Kp;rewrite forallb_forall in Kp;pose proof(Kp k I)as P;apply orb_true_iff in P as[P|P];
[exact(K k P)|apply bool_decide_spec in P;contradiction]. }
rewrite(leval_j s u j wj wj' L v Kk Ls Lu Ev);eexists;split;[reflexivity|nia]. }
split.
- intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & P);repeat rewrite andb_true_iff in P;destruct P as((Px & PL) & Pc).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v & Ev & B);destruct(T L v PL Pc Ev)as(v' & Ev' & B');exists v';split;[exact Ev'|unfold signed_span in *;lia].
- intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & P);apply andb_true_iff in P as(PL & Pc).
destruct(Rk L I)as(v & Ev & B);destruct(T L v PL Pc Ev)as(v' & Ev' & B');exists v';split;[exact Ev'|lia].
Qed.
Lemma sep_lkeepW_same {F} H g b lr(s:state 64 F):sepR cell H lr s ->sepR cell H(lkeepW g b lr)s.
Proof.
intro OR;unfold lkeepW;destruct(cdpat g b)as[j|];[|exact(sepR_keep cell H lr _ s s OR(fun k _=>eq_refl))].
destruct(FLOOKUP(locals s)j)as[[[wj]| |]|]eqn:Lj.
- exact(sep_cdkeep_ok H j b lr s s wj wj OR(fun k _=>eq_refl)Lj Lj(N.le_refl _)).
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
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
scratchStart<=H /\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F) f args vs body ls rt val u,code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkL_step se env lr ix ie p(s:state 64 F) q u:lreach b e p s ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->
sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR cell H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkL]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+ exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ exact(sep_decR_ok cell H env ie lr s x e0 val Hd O Ii OR H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postL env ie p lr),(ck(fun k=>keeps_local k p)ix),(postSL ie(snd lr)p);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sep_postL_ok H env ie lr p s u Hd O Ii OR H0).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postSL_ok ie(snd lr)p s u Ii(proj2 OR)H0).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(gdec_sound ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok [] g ie s w Ii(rok_nil s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(gdec_sound ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0))) by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(lkeepW g p lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;reflexivity.
+ exact(sepR_same cell H _ s(dec_clock s)eq_refl(sep_gaddR_ok cell H J _ s true g w(Mono s Ii)(sep_lkeepW_same H g p lr s OR)H0 Pw)).
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(lkeepW g p lr),(ck(fun k=>keeps_local k p)ix),J;
split;[cbn[chkL];rewrite(ifix_closed _ 7 J Cl),!ck_idem,lkeepW_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|unfold lkeepW;destruct(cdpat g p)as[j|]eqn:Cp;
[destruct(cd_step g p j s u w r Cp G Nz Ev Hr)as(wj & wj' & Lj & Lj' & Le);
exact(sep_cdkeep_ok H j p lr s u wj wj' OR(fun k K=>keeps_local_sound k(p,dec_clock s)K r u Ev NE)Lj Lj' Le)
|apply(sepR_keep cell H lr _ s u OR);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)]
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(sepR_keep cell H lr _ s _ OR);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd |None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+ assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _) end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(aconst_eval ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt w val Cs En Ar'(proj2(HA key sh _ q s At))Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;unfold apart_span in *;lia.
+ assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)
by(intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep cell H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>neqv_true key k K(eq_sym Q))))as(Om' & Rk').
destruct OR as(Om & Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
pose proof En as En0;destruct En0 as(vs & Av & _);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
* apply (sepRm_app cell);[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as <-.
destruct(lb_sound ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv & -> & l0 & h0 & El & _ & Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(proj2(HA key sh _ q s At))Ev)as(pp & -> & Bd) end.
intros x L px[Eq|[]];injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-.
exists l0;split;[rewrite(leval_agree s _ La(fun k I=>Kk k(fun Q=>memv_false key La k M I(eq_sym Q))));exact El|unfold signed_span,apart_span in *;lia].
* apply rok_app;[|exact Rk'].
refine(rrel_sound ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w & pv & -> & Pv & B);exists w,pv;split;[apply setv_here|split;assumption].
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
* lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w & -> & Bw) end.
assert(Ii':iok ie(set_locals(locals s)u)) by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(iok_set key(lo,hi)ie _ w Ii' Bw).
* apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end.
Qed.
Theorem sep_chkL_sound se env lr ix ie q(u:state 64 F):chkL isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR cell H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR cell H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' & env' & lr' & ix' & ie' & A' & O' & OR' & Oi' & Ii' & S');exact(sep_chkL_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActL.
Lemma sep_storeL_site {F} H se env lr ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om & Rk)Oi Ii Og So D V;cbn[chkL]in A;rewrite K in A;destruct(vsz se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsz_sound se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(sep_ptr2_sound cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(sep_iptr_sound cell isW (fun _ _=>None) alts inS stat [] H env ie s de(8*n)dst Hd O Og Ii(rok_nil s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia) D);unfold signed_span,apart_span in *;lia.
Qed.
End ProvL2.

End SeparatedL.
End QdiF.

Module QcQ3.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qc8 Qhk Qbo QJ Qac QbK Qa7 Qkq SiteEm QN QT.

Open Scope N_scope.

Import QDt QaC6 Qyp.
Local Opaque guest_table evaluate.
Definition division_separated_stores {F}(en:state 64 F)(a:word 64)(H:N):Prop:=
forall de dv s dst v,
lreach bn_division_body en (panLang.Store de dv) s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->
apart_span a H dst (8*LENGTH(flatten v)).

Theorem division_preserves_apart {F}(en t:state 64 F)a r H:
code en=guest_table ->H<dimword 64 ->division_separated_stores en a H ->
evaluate(bn_division_body,en)=(r,t) ->memory t a=memory en a.
Proof.
intros Code Hd Bound Run.
destruct ProofBatch0072.QDt.bn_division_sites_checked as(Root & NoBytes & Checked).
destruct dvC_ok as(_ & Closed & Stores).
assert(Scope:forall p(s:state 64 F),reached bn_division_body en p s ->
lreach bn_division_body en p s \/exists g,In g dvC /\In p(subs(bodyof g))).
{ intros p s R;exact(reached_closure bn_division_body en dvC Code
(fun f I=>memb_in f dvC(proj1(forallb_forall _ _)Root f I))
(fun g f Ig I=>memb_in f dvC(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)Closed g Ig)f I))p s R). }
assert(Layout:table_writes_separate bn_division_body en a).
{ split.
- intros de dv s dst v R D V.
destruct(Scope _ _ R)as[L|(g & G & I)].
+ destruct(Bound _ _ _ _ _ L D V)as(Fit & [Low|High]);[apply misses_below;exact Low|apply misses_above;lia].
+ exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N.
- intros de dv s dst R D;exfalso.
destruct(Scope _ _ R)as[L|(g & G & I)].
+ pose proof(proj1(forallb_forall _ _)NoBytes _(lreach_sub _ _ _ _ L))as N;discriminate N.
+ pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N. }
exact(run_memory_cell bn_division_body en a Code Layout(bn_division_body,en)
(reached_root _ _)Checked r t Run).
Qed.
End QcQ3.

Module QcQ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qx4 Qhk Qmv Qah QvU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qhk Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qab QaB QyE QaZ QoQ Qdy QaM QzF QsG QxS.
Import QDB Qc8 QDt QDL QJ.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import QcQN QcbN Qcl3 QdiF QaC6 QcQ3.
Theorem division_rooms_apart {F}(a:word 64)(en:state 64 F)(H:N) q r m n un vn:code en=guest_table ->H<dimword 64 ->
FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->
FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->apart_span a H p (8*w2n m)) ->(forall p,r=ValWord p ->apart_span a H p (8*w2n n)) ->
(forall p,un=ValWord p ->apart_span a H p (8*w2n m+8)) ->(forall p,vn=ValWord p ->apart_span a H p (8*w2n n)) ->
division_separated_stores en a H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck & Na & No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach bn_division_body en(DecCall y sh(strlit "alloc")args tl)s0 ->
scratchStart<=H /\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n a+8<=w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold dv_noalloc in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach bn_division_body en p s0 ->sepG a H [] s0) by(intros p s0 _ g c p0[]).
assert(OR:sepR a H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as <- <-.
+ rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);unfold apart_span in *;unfold signed_span;exists(8*Z.of_N(w2n m))%Z;split;[exact(leval_scale en 8(lx vm)_(leval_lx en vm m Lm))|lia].
+ rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);unfold apart_span in *;unfold signed_span;exists(8*Z.of_N(w2n n))%Z;split;[exact(leval_scale en 8(lx vn')_(leval_lx en vn' n Ln))|lia].
+ rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);unfold apart_span in *;unfold signed_span;exists(8+8*Z.of_N(w2n m))%Z;split;
[exact(leval_add en(lconst 8)(lscale 8(lx vm))_ _(leval_const en 8)(leval_scale en 8(lx vm)_(leval_lx en vm m Lm)))|lia].
+ rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);unfold apart_span in *;unfold signed_span;exists(8*Z.of_N(w2n n))%Z;split;[exact(leval_scale en 8(lx vn')_(leval_lx en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+ exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(leval_sub en(lx vn')(lx vm)_ _(leval_lx en vn' n Ln)(leval_lx en vm m Lm))|lia].
+ exists(1-Z.of_N(w2n n))%Z;split;[exact(leval_sub en(lconst 1)(lx vn')_ _(leval_const en 1)(leval_lx en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(sep_chkL_sound a (fun _=>true)dvA(fun _=>false)[] dvRets dvL dvP dvRR H bn_division_body en C Hd HA HG
(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I))
[] [] dv_lr [] dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)
as(se & env & lr & ix & ie & A & O & ORs & Oi & Is & So).
assert(K:ev_offset de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[dv_nooff]in X;destruct(ev_offset de);[discriminate X|reflexivity]. }
exact(sep_storeL_site a (fun _=>true)dvA(fun _=>false)[] dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
Theorem divmnu_entry_apart {F} a(s:state 64 F) args body ls rt q r u m v n un vn(H:N):
code s=guest_table ->H<dimword 64 ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->apart_span a H p (8*w2n m)) ->(forall p,r=ValWord p ->apart_span a H p (8*w2n n)) ->
(forall p,un=ValWord p ->apart_span a H p (8*w2n m+8)) ->(forall p,vn=ValWord p ->apart_span a H p (8*w2n n)) ->
forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs & Args & Look & _)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as <-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s)) in Run.
assert(Ce:code en=guest_table) by exact Code.
assert(Bd:division_separated_stores en a H).
{ apply(division_rooms_apart a en H q r m n un vn Ce Ha);try reflexivity;assumption. }
exact(division_preserves_apart en t a res H Ce Ha Bd Run).
Qed.
End QcQ4.

Module QbHX.
Import QEZ.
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
Import QuE Qyx QiS Qrk Qhk Qxx LinRel QwO Qzk QAo QAV QjZ QqN Qaq Qya QeM QeT Qnd QBy QrX Qvj QJ Qan Qaf QN QT QG QQ Qkq SiteEm Qlw QU QmX.

Open Scope N_scope.
Local Opaque evaluate.
Import Qsm QcbN QaC6 Qcl3 Qcl4 QXP QalI QcbM QcQ4.
Local Opaque guest_table.
Local Lemma relative_argument_apart {F} (a:word 64)(s:state 64 F) args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
sep_prel a scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
apart_span a scratchStart dst (w2n len).
Proof.
intros Map D L EvalD EvalL Room.
pose proof(ProofBatch0072.Qsm.evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(ProofBatch0072.Qsm.evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(pvt_cons vs j 1%Z [] len AtL),pvt_nil in PV.
cbn[option_map]in PV;injection PV as <-.
change(signed_span a scratchStart dst (0+(1*Z.of_N(w2n len)+0))%Z)in Fit.
apply signed_span_nat;rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma modular_copy_apart {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
sep_prel a scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0072.Qsm.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0072.Qsm.memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0072.Qsm.memcpy_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter ProofBatch0072.Qsm.memcpy_decl eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_apart a s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold apart_span in Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
assert(Length:has_word (set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(memcpy_separate_range (set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof ProofBatch0072.Qsm.scratch_word;lia)ltac:(pose proof ProofBatch0072.Qsm.scratch_word;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_apart {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
sep_prel a scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0072.Qsm.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0072.Qsm.memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0072.Qsm.memzero_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter ProofBatch0072.Qsm.memzero_decl eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_apart a s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold apart_span in Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
refine(memzero_separate_range (set_locals ls(dec_clock s))base(w2n len)a Base _ _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof ProofBatch0072.Qsm.scratch_word;lia.
- pose proof ProofBatch0072.Qsm.scratch_word;lia.
- lia.
Qed.

Local Lemma modular_buffer_apart {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
sep_prel a scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0072.Qsm.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0072.Qsm.buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter ProofBatch0072.Qsm.buffer_decl eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter ProofBatch0072.Qsm.buffer_decl eq_refl eq_refl)
as(n & _ & EvalL & Size).
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
exact(buffer_read_apart s _ _ ls rt a Code Enter size out dst n eq_refl eq_refl EvalL EvalD
(relative_argument_apart a s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)).
Qed.
Import Qafw QaNp Qbo Qyp Q1E QkI.
Theorem modexp_older {F}(caller:state 64 F) args ls rt ev c:
code caller=guest_table ->
QJ.entry_call caller mR args (bodyof mR) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof mR)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
sepG c scratchStart modexp_static en ->
invocation_cell_post c caller (bodyof mR) ls.
Proof.
intros C Entry Ev Fr Below en HAall Statics res last RunAll Flow.
pose proof ProofBatch0072.Qsm.modular_portable as Port.
pose proof ProofBatch0072.Qsm.scratch_word as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
refine(activation_keeps_cell isWR (bodyof mR) en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(portable_precompile_handlers _ _ _ _ _ _ C Port Entry) _ _ res last RunAll _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(ev_offset de)as[k|]eqn:K end.
* exact(portable_precompile_ev_store caller s mR args(bodyof mR)ls rt _ _ k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
* destruct(sep_actR_store c isWR ralts _ modexp_static retsR prelR prrR rrelR scratchStart(bodyof mR)en [] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check)
(modexp_globals c scratchStart en Ce Statics)(modexp_locals c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)
modexp_fall(retsR_sound(F:=F))(rrelR_sound(F:=F)) b0 e0 _ _ s dst v A K D V)as(Fit & [Under|Over]);
[apply misses_below;exact Under|apply misses_above;lia].
+ intros dst D E;destruct(sep_actR_byte c isWR ralts _ modexp_static retsR prelR prrR rrelR scratchStart(bodyof mR)en [] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check)
(modexp_globals c scratchStart en Ce Statics)(modexp_locals c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)
modexp_fall(retsR_sound(F:=F))(rrelR_sound(F:=F)) b0 e0 _ _ s dst A D)as(_ & [Under|Over]);
[subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over E)].
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en C _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (QiS.bodyof mR)en rS
ProofBatch0072.Qsm.modular_helpers b be p s f actual C ProofBatch0072.Qsm.modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(apart7_wcall c scratchStart en Ce Hd(N.le_refl _)HAall Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold ProofBatch0072.Qsm.modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(heap_helper_keeps_cell s out f actual bd als art r Cs Heap Enter Run c).
+ apply memb_in in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(portable_precompile_keeps_active caller mR args _ ls rt ev C Port Entry Ev
_ _ AtSite)as Current.
apply(invocation_cell_from_stores s _ _ _ als art c Cs Enter).
exact(charge_gas_writes s actual bd als art ev c Cs Current Enter Fr Out).
* exact(modular_buffer_apart s actual vs bd als art c Cs Enter Operands
(Relative _(or_introl eq_refl))).
* exact(modular_copy_apart s actual vs bd als art c Cs Enter Operands
(Relative _(or_introl eq_refl))).
* exact(modular_zero_apart s actual vs bd als art c Cs Enter Operands
(Relative _(or_introl eq_refl))).
*
pose proof(ProofBatch0072.Qsm.entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ ProofBatch0072.Qsm.division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(apart7_divmnu c scratchStart en Ce Hd(N.le_refl _)HAall Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
intros rr t Run _;exact(divmnu_entry_apart c s actual bd als art q r u mw v nw un vn scratchStart Cs Hd Enter Operands
Order Pos Limit Q R Un Vn rr t Run).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbHX.

Module Qbc2.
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
Import QT QN Qad Qae QbT QaA QQ.
Import QaCW QaW Qa1.
Import list.
Import QaN2 QJ Qah Qij Qax Qju Qcd Qcv Qm8 QcC QaP QbR Qc2 Qan Qao ProtectedGlobal QbK QaL Qau.
Import extra.
Import Parameters.
Import QhX Qis Qkt QbW Qay QpY Qbc QG Qa1 Qk2 Qao.
Import QAK.
Import QMy Qac.
Import Qmo.
Import Q09 Q8l QdH.
Open Scope N_scope.
Import Qbgt QmX Qaf Qb6 Qag QGj Qb29 Qv5 Qjr Qbu QY.
Definition header_key:=strlit "pre_hdr_buf".
Local Example header_kept:keeps_key header_key(sallow header_key)after_key_startup=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Theorem evm_initializer_header {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->
exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\heap_ptr_at t hp /\
w2n hdr+96<=w2n hp<=w2n heap_limit.
Proof.
intros M A Run;destruct evm_key_prefix_checked as(Checked & Good).
destruct(normal_tail_path _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u & last & Path & At & _ & Tail).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Tail)as(z & Same & Exit);rewrite Run in Same;injection Same as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(c & Prefix & SameGlobals).
destruct(marked_check_sound checkpoint_env checkpoint_env_sound _ [] Good s c None M A (fun k I=>False_rect _ I)Prefix Logic.I)
as(key & fp & sp & (H & _) & Base & Limit & _ & _ & _ & Al & _).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(returning_sequence (allocate_global_bytes evm_key_name 32) _ u last ret eq_refl Tail)as(b & Key & Rest).
destruct(allocate_global_layout u b evm_key_name 32 key C H Limit eq_refl Key)as(Grow & High & _ & G).
set(next:=heap_next key(n2w 32))in *.
destruct(returning_sequence (allocate_global_bytes(strlit "pre_hdr_buf")96) _ b last ret eq_refl Rest)as(y & Header & End).
assert(P:heap_ptr_at b next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' & High' & _ & G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
exists next,(heap_next next(n2w 96));split;[|split].
- change(FLOOKUP(globals(state_frame t))header_key=Some(ValWord next));rewrite Exit;change(FLOOKUP(globals y)header_key=Some(ValWord next));unfold header_key;rewrite G',FLOOKUP_UPDATE;reflexivity.
- change(heap_ptr_at(state_frame t)(heap_next next(n2w 96)));rewrite Exit;change(heap_ptr_at y(heap_next next(n2w 96)));unfold heap_ptr_at;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- lia.
Qed.
Lemma evm_header_global {F}(s t:state 64 F):
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\heap_ptr_at t hp /\w2n hdr+96<=w2n hp<=w2n heap_limit.
Proof.
intros M A Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & z & Args & Look & Ev & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "evm_init")=Some([],(function_body guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(evm_initializer_header(set_locals ls(dec_clock s))z v M A Ev).
Qed.
Theorem evm_header_before_block {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->allocates_bs p=true ->
exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\allocated_through(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_header_global s t M A Run)as(key & hp & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;split.
- rewrite(proj2(reached_keeps_key _ _ (stat_closed_g header_key 96 (or_intror(or_intror(or_introl eq_refl)))) _ _ _ _ Ct header_kept At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+96)Ct _ allocates_bs (proj2 block_key_marks) Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma block_header_spine {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site allocates_bs key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->allocates_bs p=true ->reached(key_spine xs)e p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\allocated_through(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(block_key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
exact(evm_header_before_block e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(block_key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
exact(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem block_allocation_header {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->allocates_bs p=true ->reached QG.entry_call start p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\allocated_through(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(block_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
exact(block_header_spine key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest).
Qed.
End Qbc2.

Module QcyM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.

Import QcQ1 QbzP QaL0 QmX Qlw QhR Qav Qmo Qww QbT Qap QkX QaA Qeo QiM Qb6 QGj QdC Qbu.
Local Opaque guestAst guest_table evaluate.
Import Qbc2 Qbgt QaP.
Theorem initialized_tail_header input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) initialized_attempt_tail st ->
exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
exists hdr,FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n bs.
Proof.
intros D Site;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root _ _ last v (reached_root _ _) Run)
as(u & stop & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ E At)as Creation.
assert(AllocAt:reached QG.entry_call start (allocate_global_bytes(strlit "bs")80) u).
{ eapply reached_child;[exact Creation|apply seq_left_run]. }
destruct(block_allocation_header start u (allocate_global_bytes(strlit "bs")80) M (declaration_base _ _ _ D) eq_refl AllocAt)
as(hdr & Header & bs & Ptr & Low & High).
pose proof(path_code _ _ (proj1 M) _ _ Creation)as Cu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u stop v eq_refl Whole)
as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_ & _ & _ & Gl).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(run_keeps_key _ _ (proj1 QkX.block_pointer_after_init)
(block_state_fields,mid) Cm ltac:(vm_compute;reflexivity) _ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exists hdr;split;[|exact Low].
assert(Member:List.In(header_key,96)statT)by(right;right;left;reflexivity).
assert(Checked:root_keeps block_creation=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(run_keeps_key _ _ (stat_closed_g _ _ Member)(block_creation,u) Cu
(Checked(header_key,96)Member) _ _ Whole).
exact Header.
Qed.
End QcyM.

Module Qb3I.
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
Import QT QN Qk3 Qbz Qlm Qay QG QJ QY Qaq.
Open Scope N_scope.
Import Qai QaK Qef Qc5 QyI QdR QbE QZ.
Import Qac Qp6.
Import QpV Qaa Qag Qab QQ Qak Qa9F Qct QgM QaH Qqj.

Import Qbnz Q1l QaG Qjv Qlw QqN Qa4 Qan QiS QB1 QaP Qaf Qad Qc8.

Local Opaque evaluate guest_table.
Definition portable_interval_frame {F}(head:state 64 F)(floor a:word 64):Prop:=
forall site s args ls rt p f actual als art,
reached (function_body guestFn_frame_start) head site s ->
calls_here site (strlit "run_precompile") args ->
QJ.entry_call s (strlit "run_precompile") args precompile_dispatch ls rt ->
let en:=set_locals ls(dec_clock s) in
reached precompile_dispatch en p en ->calls_here p f actual ->
portable_precompile f=true ->
QJ.entry_call en f actual (QiS.bodyof f) als art ->
let entry:=set_locals als(dec_clock en) in
code entry=guest_table ->memory_globals entry=memory_globals head ->
(forall z y sh xs tail,
reached (QiS.bodyof f) entry (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp,heap_ptr_at z hp /\ w2n floor<=w2n hp<=scratchStart) ->
invocation_cell_post a en (QiS.bodyof f) als.

Lemma portable_interval_word {F}(head:state 64 F)floor a:
code head=guest_table ->allocated_through (w2n floor)(globals head) ->
portable_interval_frame head floor a -> precompile_word_at head a.
Proof.
intros C Init Keep site s args ls rt r t Reach Here Call Same Run Flow.
pose proof(path_code _ _ C _ _ Reach)as Code.
set(en:=set_locals ls(dec_clock s))in *.
refine(dispatch_keeps_assertion en t r (word_points_to a(memory s a)) Code _ Run Flow _);[|reflexivity].
intros p z f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(portable_call_origin en z p f actual Code At Called Name)as Origin;subst z.
pose proof(Qc8.entry_body en f actual bd als art Code Enter)as ->.
refine(Keep site s args ls rt p f actual als art Reach Here Call At Called Name Enter Code Same _).
intros z y sh xs tail Visit.
refine(reached_precompile_heap_fits (set_locals als(dec_clock en)) z f _ y sh xs tail Name Code _ Visit).
change(allocated_through (w2n floor)(globals s)).
assert(G:globals s=globals head)by exact(f_equal snd Same);rewrite G.
exact Init.
Qed.
End Qb3I.

Module Qbp2.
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
Import QT QN Qk3 Qbz Qlm Qay QG QJ QY Qaq.
Open Scope N_scope.
Import Qai QaK Qef Qc5 QyI QdR QbE QZ.
Import Qac Qp6.
Import QpV Qaa Qag Qab QQ Qak Qa9F Qct QgM QaH Qqj.

Import Qbnz Q1l QaG Qjv Qlw QqN Qa4 Qan QiS QB1 QaP Qaf Qad Qc8.


Import Qa63 Qap Qhk QBR Qbwr QCM.
Local Opaque evaluate.
Import QmX Qah.
Import QaL0.

Import QcbJ Qbr Qbb QkX QaV.
Import Qa0p Qa0q QUJ QbK.
Import QbDC.
Import QbHQ Qbo Qts QtH.
Import QbHR QbHS.
Import QbRs QbHT.
Import QbHU QbW9 Qnr.
Import QbXa QbHV QCu.
Import QbHW QbRt QbzM.
Import QbHX Qyx QcyM Qbc2 QaC6 Qcl4.
Import Qb3I.

Local Lemma remaining_cases name: List.In name after_bls ->
name=kzg_root \/ List.In name bn_roots \/ name=p256_root \/ name=recovery_root \/ name=pR \/ name=mR.
Proof.
unfold after_bls,kzg_root,bn_roots,p256_root,recovery_root,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.

 
Theorem initialized_interval_word input ctxt s0 k f s head child bs hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start (function_body f) s ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached (function_body f) s (function_body guestFn_frame_start) head ->
active_child head child -> frame_record child ->
FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->precompile_word_at head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Name Ptr High Above Bound.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct Qa0p.quiet_after_init as(Closed & Init & Static & Delegate & K).
assert(Bad:before_cut tail_marker Qa0p.gas_pop Qa0p.before_gas (function_body f)=false)
by(destruct Kind as[->| ->];assumption).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_tail_late input ctxt s0 k st D InitAt)as(base & Bs & Front & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as <-.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(portable_interval_word head hp a (path_code _ _ C _ _ Root)
(ex_intro _ hp (conj Ptr (conj (N.le_refl _) High))) _).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:active_child entry child)by(unfold active_child;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by(unfold late_rooms;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit
(call_child site u _ args _ ls rt Here Dispatch)) At). }
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p entry D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:QiS.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older entry actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start (function_body guestFn_frame_start) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals entry h x pad)by(unfold rmd_globals;rewrite G;exact RG).
assert(B:QiS.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older entry actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (QiS.bodyof b2R) handler a).
{ refine(blake_separated entry actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (QiS.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
destruct(digit_order_in_attempt input ctxt s0 k st _ head D InitAt ToHead)as(ws & digitBase & Ws & Bs' & Fit).
rewrite (proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead)) in Bs'.
rewrite Bs in Bs';injection Bs' as <-.
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,
reached (QiS.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in entry actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart entry name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (QiS.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older entry actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p entry D Caller Mark)as(_ & Layout).
exact(recovery_older entry actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older entry actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p entry)
(call_child p entry _ actual _ als art Called Enter)) VisitZ).
- destruct(initialized_tail_header input ctxt s0 k st D InitAt)as(headerBase & Bs' & hdr & Header & Limit).
rewrite Bs in Bs';injection Bs' as <-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older entry actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (QiS.bodyof name) handler a).
{ refine(closed_above entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (QiS.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.
End Qbp2.

Module QdiG.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QJw Qp6 Qqj.
Import Qad6 QcbI QJu QjA.
Import Qb3G QcyL QGn.
Import QcQY QcQZ Qap Qa9F QfD.
Theorem indexed_quiet_generic_interval input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
lookup_handles s bs pl rows n bo arr tx log builder rootmsg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
quiet_generic_arguments s ->
w2n sponge_frontier<=w2n bs ->
exists head child cr,
reached begin_generic s(function_body guestFn_frame_start)head /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
lookup_handles head bs pl rows n bo arr tx log builder rootmsg fence first /\
linked_frame_state head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b /\
((forall hp,heap_ptr_at head hp ->w2n hp<=scratchStart ->
forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->precompile_word_at head addr) ->
indexed_driver_live t bs pl rows n bo arr tx log builder rootmsg fence first).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run Q Floor.
destruct(indexed_quiet_generic_stack input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b
D Site Ev Arenas Ar Geo Ix G Run Q)
as(head & last & out & child & cr & R & Fr & Sep & Low & Gap & Ih & Live & Quiet & Body & End & St & Finish).
exists head,child,cr;split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact Ih|split;[exact Live|]]]]]].
intro Calls;apply Finish.
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
apply(start_interval_lookup input ctxt s0 k head last out bs pl rows n bo arr tx log builder rootmsg fence first
D At Ih Floor Body).
intros hp Ptr Roof addr Above Below.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(proj1 Live)as(Active & Cur & Empty & _).
refine(quiet_start_word_at head last child cr out addr (path_mapped _ _ _ _ M At)
Empty Active Cur Fr Gap _ Quiet (Calls hp Ptr Roof addr Above Below) Body).
destruct Fr as(Base & Fit & _);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst addr;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst addr;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdiG.

Module QcQ5.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QJw Qp6 Qqj.
Import Qad6 QcbI QJu QjA.
Import Qb3G QcyL QGn.
Import QcQY QcQZ Qap Qa9F QfD.
Import Qbp2 QdiG.

 
Theorem indexed_quiet_generic_live input ctxt s0 k f caller s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start (function_body f) caller ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached (function_body f) caller begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
lookup_handles s bs pl rows n bo arr tx log builder rootmsg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
quiet_generic_arguments s ->
w2n sponge_frontier<=w2n bs ->
indexed_driver_live t bs pl rows n bo arr tx log builder rootmsg fence first.
Proof.
intros D start Site Kind Into Ev Arenas Ar Geo Ix G Run Q Floor.
destruct(indexed_quiet_generic_interval input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b
D (reached_trans _ _ _ _ _ _ Site Into) Ev Arenas Ar Geo Ix G Run Q Floor)
as(head & child & cr & R & Fr & Low & Gap & Ih & Live & Finish).
apply Finish;intros hp Ptr High addr Above Below.
destruct Live as((Active & _) & Tables & _).
destruct Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Name & _).
exact(initialized_interval_word input ctxt s0 k f caller head child bs hp addr D Site Kind
(reached_trans _ _ _ _ _ _ Into R) Active Fr Name Ptr High Above Below).
Qed.
End QcQ5.

Module QcyN.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import Qco.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Local Opaque guestAst guest_table evaluate.
Import Qaaf QaXw QaPM QT0.
Import Qgh Qc5 Qcaw QauP QqM QbE Qaq QPp Qqq.
Lemma ordered_region_links {F}(s t:state 64 F)child msg (fence first:word 64):
frame_record child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
(forall a,w2n child<=w2n a ->memory t a=memory s a) ->
(forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->
child_message_links s child msg ->child_message_links t child msg.
Proof.
intros(Hi & Fit & Al) Lo End Above Below Links.
assert(C:forall i,i<280 ->load_table(memory t)child i=load_table(memory s)child i).
{ intros i Small;unfold load_table;f_equal;apply Above;rewrite frame_slot_offset by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Small;unfold load_table;f_equal;apply Below;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
unfold child_message_links in *;rewrite !C,!B by lia;exact Links.
Qed.
Import QP5 Qcl1 QamW QbW7.
Theorem reached_initialized_ext_access_rows {scope:prog 64} input ctxt s0 k sys en ex ef target value child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->frame_record child ->child_message_links ex child msg ->child_access_rows ex floor child a b ->w2n bs<=w2n(table_address a) ->w2n bs<=w2n(table_address b) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->exists next,child_access_rows ef next child a b.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Fr Links Rows LA LB Run.
set(buf:=block_key_address bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables & C & A & Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Rm:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first)by(eapply runtime_msg_state_frame;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
pose proof(account_read_mark_keeps_code_cache mark after bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame ex mark _ _ Entry C) (or_introl eq_refl) eq_refl Mm Addr Mark)as Ca.
pose proof(optional_account_indexes input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr & Cr & Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi & Fit)|(H & _)];[left;auto|right;exact H]. }
assert(Sm:FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(state_frame mark))(strlit "scratch_ptr")=Some(ValWord sp));now rewrite Entry).
pose proof(child_message_links_frame ex mark _ _ (f_equal (@memory _ _)Entry)Links)as Lm.
destruct(reached_optional_account_access_rows input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Sub After) Rm Phase Mm Addr Mark Sm Cap Fr Lm (child_access_rows_frame ex mark _ _ _ _ Entry Rows) LA LB Floor U P Time Tail)as(hr & RowR).
pose proof Rr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & Fence & Msg & First & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof Tables as(h0 & o & f & w & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qdc.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Rk:runtime_message_tables lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(runtime_message_frame result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
assert(Lr:child_message_links result child msg).
{ apply(ordered_region_links mark result child msg fence first Fr Fence Msg);[| |exact Lm].
- intros cell Bound;apply(reached_optional_account_high_cell input ctxt s0 k sys en mark after result target rv cell sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Sub After) Rm Phase Mm Addr Mark Sm ltac:(lia) ltac:(pose proof(proj1 Fr);lia) U P Time Tail).
- intros cell Lo End;exact(reached_optional_account_fenced_cell input ctxt s0 k sys en mark after result target rv cell lower bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Sub After) Rm Phase Mm Addr Mark Lo End Floor U P Time Tail). }
destruct(rebase_child_rows result bs pl rows n bo arr tx log builder msg fence first child hr a b Rr RowR(proj1 Lr)(proj2 Lr))as(h' & H' & _ & _ & Reb).
assert(Eq:hp=h')by(unfold heap_ptr_at in H,H';rewrite H in H';now injection H');subst h'.
assert(Above:forall cell,scratchStart<=w2n cell ->memory lookup cell=memory result cell)by(intros cell High;exact(matched_account_return_mark input ctxt s0 k _ ex result lookup cell D (reached_trans _ _ _ _ _ _ Sys Site) Matched High)).
pose proof(child_rows_heap_scratch_frame result lookup hp child a b Reb Fr Dom Byte Old Above)as RowsK.
assert(Lk:child_message_links lookup child msg).
{ apply(ordered_region_links result lookup child msg fence first Fr Fence Msg);[| |exact Lr];intros;[apply Above;pose proof(proj1 Fr);lia|apply Old;lia]. }
destruct(runtime_code_child_rows lookup codefin bs pl rows n bo arr tx log builder msg fence first cv hp child a b (path_mapped _ _ _ _ M Root) Rk Buf (proj1 Order)(proj2 Order)Fr RowsK Lk Code)as(stop & RowsF).
exists stop;exact(child_access_rows_frame codefin ef _ _ _ _ Exit RowsF).
Qed.
End QcyN.

Module Qcl5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qbh QX7 Qg2 Q5I QaH.
Import Qaqf Qaw.
Theorem runtime_get_code_fenced {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a.
Proof.
intros buf R Tables Lo Floor M Buf Run a Low End.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Bound:w2n buf+64<=w2n heap_limit)by lia.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a) Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(runtime_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al (conj (N.le_refl _) Lim) _ _ _ _ _).
- unfold heap_ptr_at;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt heap_limit);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt heap_limit);lia) Make)as(Gz & Around);
assert(Rentry:R entry)by(eapply (runtime_msg_state_frame en entry);[reflexivity|exact Re]);
pose proof(runtime_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Rz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply (runtime_msg_state_frame z u);[unfold u;reflexivity|exact Rz]).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
rewrite Mem,(transaction_read_mark_owned u mid bs pl rows n bo arr tx log builder msg fence first code_row "k" buf Ru Member Mu Key Write fence (w2n first-w2n fence) a (or_intror(conj eq_refl eq_refl)) ltac:(unfold contained_word;lia)).
change(memory z a=memory s a);rewrite(Around a ltac:(right;lia));exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End Qcl5.

Module QcbO.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import Qco.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Local Opaque guestAst guest_table evaluate.
Import Qaaf QaXw QaPM QT0.
Import Qcl5.
Import QP5 QbW7.
Theorem reached_initialized_ext_fenced_cell {scope:prog 64} input ctxt s0 k sys en ex ef target value addr lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
w2n fence<=w2n addr ->w2n addr+8<=w2n first ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Low End Run.
set(buf:=block_key_address bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables & C & A & Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Rm:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first)by(eapply runtime_msg_state_frame;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
pose proof(account_read_mark_keeps_code_cache mark after bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame ex mark _ _ Entry C) (or_introl eq_refl) eq_refl Mm Addr Mark)as Ca.
pose proof(optional_account_indexes input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr & Cr & Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi & Fit)|(H & _)];[left;auto|right;exact H]. }
pose proof(reached_optional_account_fenced_cell input ctxt s0 k sys en mark after result target rv addr lower bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Sub After) Rm Phase Mm Addr Mark Low End Floor U P Time Tail)as Hr.
pose proof Rr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & Fence & Msg & First & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
assert(Hk:memory lookup addr=memory result addr)by(apply Old;lia).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof Tables as(h & o & f & w & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qdc.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Rk:runtime_message_tables lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(runtime_message_frame result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(runtime_get_code_fenced lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk (proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root) Buf Code addr Low End)as Hf.
change(memory(state_frame ef)addr=memory(state_frame ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End QcbO.

Module Qbws.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import Qco.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Local Opaque guestAst guest_table evaluate.
Import Qaaf QaXw QaPM QT0.
Import QP5 QamW.
Theorem reached_initialized_ext_high_cell {scope:prog 64} input ctxt s0 k sys en ex ef target value addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap High Run.
set(buf:=block_key_address bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables & C & A & Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Rm:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first)by(eapply runtime_msg_state_frame;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
pose proof(account_read_mark_keeps_code_cache mark after bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame ex mark _ _ Entry C) (or_introl eq_refl) eq_refl Mm Addr Mark)as Ca.
pose proof(optional_account_indexes input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr & Cr & Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi & Fit)|(H & _)];[left;auto|right;exact H]. }
assert(Sm:FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(state_frame mark))(strlit "scratch_ptr")=Some(ValWord sp));now rewrite Entry).
pose proof(reached_optional_account_high_cell input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Sub After) Rm Phase Mm Addr Mark Sm Cap High U P Time Tail)as Hr.
pose proof(matched_account_return_mark input ctxt s0 k _ ex result lookup addr D (reached_trans _ _ _ _ _ _ Sys Site) Matched High)as Hk.
pose proof Rr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & Fence & Msg & First & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof Tables as(h & o & f & w & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qdc.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Rk:runtime_message_tables lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(runtime_message_frame result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(runtime_get_code_high lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk (proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root) Buf Code addr High)as Hf.
change(memory(state_frame ef)addr=memory(state_frame ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End Qbws.

Module QcyO.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import Qco.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Local Opaque guestAst guest_table evaluate.
Import Qaaf QaXw QaPM QT0.
Import QgD Qcq QdP Qaq Qsp.
Import QbE Qc5.
Import QP5 Qbws QcbO.
Theorem reached_initialized_ext_links {scope:prog 64} input ctxt s0 k sys en ex ef target value (ev:word 64) child sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->w2n ev<=w2n child ->frame_record child ->child_message_links ex child msg ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->child_message_links ef child msg.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Below (Hi & Roof & Al) Links Run.
pose proof Ix as((hp & old & fresh & warm & H & A & Lim & Bs & Tx & Fence & Msg & First & _) & _).
assert(High:forall i,i<280 ->load_table(memory ef)child i=load_table(memory ex)child i).
{ intros i Small;unfold load_table;f_equal.
apply(reached_initialized_ext_high_cell input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite frame_slot_offset by(change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Low:forall i,i+8<=176 ->load_table(memory ef)msg i=load_table(memory ex)msg i).
{ intros i Small;unfold load_table;f_equal.
apply(reached_initialized_ext_fenced_cell input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run].
all:rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold child_message_links in *;rewrite !High,!Low by lia;exact Links.
Qed.
End QcyO.

Module QbiI.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import Qco.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Local Opaque guestAst guest_table evaluate.
Import Qaaf QaXw QaPM QT0.
Import QgD Qcq QdP Qaq Qsp.
Example ext_keeps_frame_pointer:keeps_key frame_ptr_key leaves_frame_ptr(function_body guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Import QP5 Qbws.
Theorem reached_initialized_ext_frame_fields {scope:prog 64} input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
placed_stack ex ev ->frame_record ev ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->(forall i,i<280 ->gas_cell ef ev i=gas_cell ex ev i) /\(placed_frame_buffer ex ev ->placed_frame_buffer ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Stack Fr Run.
destruct Stack as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Below).
destruct Fr as(High & End & Al).
assert(Cells:forall i,i<280 ->gas_cell ef ev i=gas_cell ex ev i).
{ intros i Small;unfold gas_cell.
apply(reached_initialized_ext_high_cell input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite frame_slot_offset by(change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Cells|apply buffer_fields_transfer].
- assert(Code:code start=guest_table)by exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D).
exact(unchanged_frame_pointer _ ex ef _ (path_code _ _ (path_code _ _ (path_code _ _ Code _ _ Sys) _ _ Active) _ _ Sub) ext_keeps_frame_pointer Run).
- intros i Off;apply Cells;destruct Off as[->|[->| ->]];lia.
Qed.
End QbiI.

Module QcyP.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import Qco.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Local Opaque guestAst guest_table evaluate.
Import Qaaf QaXw QaPM QT0.
Import QgD Qcq QdP Qaq Qsp.
Import QbLM QbQM QagS Qct Qk3.
Import QP5 QbiI.
Theorem reached_initialized_ext_setup_placement {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
guest_arenas ex ->startup_stack ex ev rec ->child_arena ex rec ->frame_record ev ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->guest_arenas ef /\startup_stack ef ev rec /\child_arena ef rec /\(placed_frame_buffer ex ev ->placed_frame_buffer ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Arenas Stack Child Fr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys)Active)Sub)as Me.
destruct(reached_initialized_ext_frame_fields input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode (proj2(proj2(proj2 Stack))) Fr Run)as(Fields & Buffer).
destruct(ext_returns_placement ex ef ev rec value Me Stack Child Fields Run)as(St & Ch).
split;[|exact(conj St(conj Ch Buffer))].
destruct(initialized_lookup_indexes input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active Sub) U P Time Floor Ix Order Key Mode Run)as((next & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _) & _).
destruct Arenas as(hp & fp & top & (Hp & Fp & Sp) & (_ & _ & A & B & C & _ & Af & As_)).
exists next,fp,top;split.
- split;[exact H|split;[|exact(ext_returns_scratch ex ef top value Me Sp Run)]].
change(FLOOKUP(globals ef)frame_ptr_key=Some(ValWord fp));rewrite(unchanged_frame_pointer _ ex ef _ (proj1 Me) ext_keeps_frame_pointer Run);exact Fp.
- assert(Low:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
unfold ordered_arenas;change(w2n heap_limit)with scratchStart in Lim;repeat split;assumption || lia.
Qed.
End QcyP.

Module QcyQ.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import Qco.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Local Opaque guestAst guest_table evaluate.
Import Qaaf QaXw QaPM QT0.
Import QgD Qcq QdP Qaq Qsp.
Import QbLM QbQM QagS Qct Qk3.
Import Qrd Qku Qef Qgh.
Import QP5 QcyO QcyP.
Theorem reached_initialized_ext_setup_rows {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
frame_record ev ->frame_record root ->w2n ev<=w2n root ->
message_setup_state ex ev rec root bs pl rows n bo arr tx log builder msg fence first ->
(forall hp a b,child_access_rows ex hp root a b ->exists next,child_access_rows ef next root a b) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->message_setup_state ef ev rec root bs pl rows n bo arr tx log builder msg fence first /\(placed_frame_buffer ex ev ->placed_frame_buffer ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo (A & Ch & St & Links & a & b & G & (hp & Rows) & RL) RowsAfter Run.
destruct(reached_initialized_ext_setup_placement input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode A St Ch Fr Run)as(Ae & Se & Ce & Buffer).
destruct(initialized_lookup_indexes input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active Sub) U P Time Floor Ix Order Key Mode Run)as(Re & _).
destruct(proj2(proj2(proj2 St)))as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Cap).
pose proof(reached_initialized_ext_links input ctxt s0 k sys en ex ef target value ev ev sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap (N.le_refl _) Fr Links Run)as L.
pose proof(reached_initialized_ext_links input ctxt s0 k sys en ex ef target value ev root sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Geo Root RL Run)as Rl.
split;[|exact Buffer];split;[exact Ae|split;[exact Ce|split;[exact Se|split;[exact L|]]]].
exists a,b;exact(conj Re(conj(RowsAfter hp a b Rows)Rl)).
Qed.
End QcyQ.

Module QbDD.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import Qco.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Local Opaque guestAst guest_table evaluate.
Import Qaaf QaXw QaPM QT0.
Import QgD Qcq QdP Qsp.
Import QbLM QbQM QagS Qct Qk3.
Import Qrd Qku Qef Qgh.
Import QcwT QbE Qaq.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=
w2n bs<=w2n(load_table(memory s)msg 152) /\w2n bs<=w2n(load_table(memory s)msg 160).
Import QP5 QcyN QcbO QcyQ.
Theorem reached_initialized_ext_setup {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
frame_record ev ->frame_record root ->w2n ev<=w2n root ->
message_setup_state ex ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles ex bs msg ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->message_setup_state ef ev rec root bs pl rows n bo arr tx log builder msg fence first /\ordered_message_handles ef bs msg /\(placed_frame_buffer ex ev ->placed_frame_buffer ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Handles Run.
pose proof Setup as(_ & _ & St & _ & a & b & R & _ & RootLinks).
pose proof(proj2(proj2(proj2 St)))as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Cap).
assert(Rows:forall hp a b,child_access_rows ex hp root a b ->exists next,child_access_rows ef next root a b).
{ intros hp ra rb Rows;pose proof Rows as(A & B & _);destruct Handles as(La & Lb);destruct RootLinks as(L & S).
apply(reached_initialized_ext_access_rows input ctxt s0 k sys en ex ef target value root hp ra rb sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp ltac:(lia) Root (conj L S) Rows);[rewrite A,L;exact La|rewrite B,S;exact Lb|exact Run]. }
destruct(reached_initialized_ext_setup_rows input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Rows Run)as(SetupT & Buffer).
split;[exact SetupT|split;[|exact Buffer]].
destruct R as(h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _).
assert(Keep:forall i,i+8<=176 ->load_table(memory ef)msg i=load_table(memory ex)msg i).
{ intros i Small;unfold load_table;f_equal;apply(reached_initialized_ext_fenced_cell input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Handles.
Qed.
End QbDD.

Module Qcl6.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad.
Import QaW Qc6 Qqu Qkl Qct Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import Qb5 Qrd Qxs Qan Qbt.
Import QwG QJc QJy Qg0 Qd4 Qaw QaJ Qcg Qar Qam Qbn Qca QaK.
Import Qams Qadp QeQ QUn Qke Qto QaH Qh6 Qae Qbh QaX.
Import QcF QaD QcV.
Import Qoy QaiF QJd Qbgg.
Import Qpt Qbig.
Import Qbk QMQ.
Import QaA Qbkp QaBT QlJ Qa9 QcS Qbx Qaq.
Import Qbl Qbnf Qba QxK.
Import Qac6 QRm Q2b.
Import QOx Qcq QgD.
Import Qa9d Q21 QaP.
Theorem delegation_price_handles {F}(s t:state 64 F)bs msg ret:
mapped s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->ordered_message_handles z bs msg /\allocated_through(w2n msg+176)(globals z)) ->ordered_message_handles t bs msg.
Proof.
intros M Run Code.
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate,s)=(Some(panSem.Return ret),t))in Run.
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Run)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto) Call)as(Bz & Hz).
apply(handles_data last t bs msg);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]cost_decision,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(arithmetic_reader_sound 12 _ (proj1 delegation_readers) ws pc l ty L (set_locals l(dec_clock mid)) y _ (proj1 Mm) Validate)as Ec.
apply(handles_data fin last bs msg);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(mapped_preserved _ _ _ _ Validate Mm).
assert(Bg:ordered_message_handles gate bs msg)by exact(handles_data z gate bs msg Ec Bz).
assert(Hg:allocated_through(w2n msg+176)(globals gate))by(destruct Hz as(h & Hp & Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq cost_guard cost_buffer,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(cost_guard,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(handles_data gate after bs msg (arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_guard (proj1(proj2 delegation_readers)) gate after _ (proj1 Mg) Guard) Bg).
- pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_guard (proj1(proj2 delegation_readers)) gate after _ (proj1 Mg) Guard)as Data.
assert(Ha:allocated_through(w2n msg+176)(globals after))by(destruct Hg as(h & Hp & Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(allocated_copy_handles after fin (strlit "da") cost_src cost_query bs msg ret (mapped_preserved _ _ _ _ Guard Mg) Ha (handles_data gate after bs msg Data Bg) Decision)as(u & out & Mu & Bu & Q & Eq).
apply(handles_data out fin bs msg(f_equal (@memory_globals _)Eq)).
exact(handles_data u out bs msg (arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_query (proj2(proj2 delegation_readers)) u out _ (proj1 Mu) Q) Bu).
Qed.
End Qcl6.

Module QdiH.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.
Import QwA QW1.
Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
frame_record ev ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals s ->
(forall addr,(forall i,List.In i [64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
warm_relative_key s(load_table(memory s)ev 168)key ->warm_relative_key t(load_table(memory t)ev 168)key.
Proof.
intros Fr (_ & _ & _ & (Av & Sv) & a & b & Tables & (floor & Rows) & A & B) Gl Mem (hp & Hp & Rel).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & ((HL & NR & _) & _) & _).
assert(Tab:load_table(memory s)ev 168=table_address a)by congruence.
assert(Hd:load_table(memory t)ev 168=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;[reflexivity|]. intros i [<-|[<-|[]]] E;apply Qa8.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Word:forall i,i<=80 ->load_table(memory t)(table_address a)i=load_table(memory s)(table_address a)i).
{ intros i Small;unfold load_table;rewrite Mem;[reflexivity|]. intros j J;apply scratch_frame_slot_disjoint;[exact Fr|cbn in J;intuition lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold heap_ptr_at;now rewrite Gl|]. rewrite Hd,Tab in *;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Import Qbzl Qi5.
Import Q21 QbE.
Theorem charge_handle_order {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->evaluate(delegation_charge,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Live Handles E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Gl:globals t=globals s)by(change(globals(state_frame t)=globals s);rewrite Frame;exact(setup_helper_globals en z _ _ (or_intror eq_refl)(proj1 M) Run)).
assert(Mem:forall addr,(forall i,List.In i [64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(state_frame t)addr=memory s addr);rewrite Frame.
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) (proj1(proj1(proj2(proj2 Live)))) (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl Away). }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ z Run). }
pose proof Live as(_ & _ & _ & _ & a & b & (hp & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _).
assert(Keep:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j Small;unfold load_table;f_equal;apply Mem;intros i In Eq.
destruct Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof;apply(f_equal w2n)in Eq.
destruct In as[<-|[<-|[]]];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;lia);change(w2n hp<=scratchStart)in Lim;lia. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Handles.
Qed.
End QdiH.

Module QaWr.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.
Import QwA QW1.
Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QYD Qbst QgD Qcq QiH.
Import Qi5 QZV QcwU QamI.
Import Qbc1 QdiH Q21 Qa9d.
Lemma delegated_warm_handles {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->frame_record ev ->frame_record root ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->
has_word s(strlit "code_address")key ->warm_relative_key s(load_table(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Live Handles Word Key E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
apply(handles_data z t bs msg(f_equal (@memory_globals _)Frame)).
exact(warm_address_handle_order en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M (message_setup_same s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) Handles Addr ltac:(right;right;exists key;auto) Run).
Qed.
Theorem priced_gate_handles {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->
priced_address s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word s(strlit "code_address")key) ->
evaluate(delegation_gate,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Geo Live Handles Priced Dl Project E.
change(evaluate(If (Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm) panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other & ->)|(key & fee & R & Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;exact Handles.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(delegation_charge_key s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm & At & L).
pose proof(charge_handle_order s mid ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Live Handles C)as Keep.
assert(Wm:has_word mid(strlit "code_address")key)by(unfold has_word;now rewrite L).
exact(delegated_warm_handles mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key (mapped_preserved _ _ _ _ C M) Fr Root Pm Keep Wm At E).
Qed.
End QaWr.

Module QcQ6.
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


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q21.
Import Qcl6 QaWr Qa9d QaP.
Import QjU Qmd.
Import QP5 QbDD.
Theorem reached_local_dispatch_price_and_warm {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->call_origins scope dispatch anchor origin ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->has_word s name orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name rest,s)=(None,t) ->
exists u last key,reached anchor origin rest u /\P u /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\Ready u /\ordered_message_handles u bs msg /\has_word u(strlit "code_address")key /\lookup_key u bs tx key /\evaluate(rest,u)=(None,last) /\state_frame t=state_frame last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D).
- exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & last & Args & L & CallAt & Call & Shape & BodyAt & Body & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fd L)as ->.
assert(RealPrice:reached scope dispatch cost_program en).
{ apply(Origins _ _ (strlit "calculate_delegation_cost") [Var Local name] cost_program ls rt At (conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
assert(Aen:has_word en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z /\(placed_frame_buffer s ev ->placed_frame_buffer z ev) /\ordered_message_handles z bs msg /\allocated_through(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws & Arg & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms:code en=guest_table) Fc Look)as ->.
assert(R:reached anchor origin(function_body guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=guest_table),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:has_word(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(reached_initialized_ext_setup input ctxt s0 k sys dispatch (set_locals l(dec_clock en)) y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry]) U Saved Time Floor (lookup_indexes_data s (set_locals l(dec_clock en)) _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Arg0 (or_introl(conj High Fit)) Fr Root ltac:(destruct Geo as[->|G];lia) (Same s (set_locals l(dec_clock en)) eq_refl Live) Handles E)as(Py & Hy & By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_ & _ & _ & _ & a & b & (h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(delegation_price_handles en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(delegation_from_code en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root (Same s en eq_refl Live)Call Inner)as Pz.
pose proof(delegation_returns_placed_address en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root (Same s en eq_refl Live)Call Inner)as Placed.
destruct(initialized_priced_lookup input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active RealPrice) U Saved Time Floor (lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Aen High Fit Call)as(Iz & Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[code_addr|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in * end.
destruct(evaluate(Seq delegation_gate rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq delegation_gate rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(delegation_gate,g))as[[res|]u]eqn:Gate in Tail;[discriminate Tail|].
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as <-;apply bind_same. }
destruct(priced_gate_lookup_indexes g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (lookup_indexes_data z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (priced_lookup_key_data z g _ _ _ Pr eq_refl eq_refl eq_refl) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate)as(Iu & (flag & key & fee & Form & Ku) & Loc).
assert(Kg:has_word g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as <-;apply bind_same. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(priced_gate_setup g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
- split.
+ intros Buf;apply(priced_gate_buffer g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
apply(delegation_price_buffer en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py & By & _);destruct(proj1 Py)as(h & fp & sp & (Hp & _) & _ & Hi & _);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+ split;[exact Iu|split;[|split;[unfold has_word;now rewrite Loc|exact(conj Ku(conj Tail eq_refl))]]].
exact(priced_gate_handles g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) Hz (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
Qed.
End QcQ6.

Module QcyR.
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


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QG2.
Import Qac7 Q21.
Import QjU Qmd.
Import QP5 QbDD QcQ6.
Theorem reached_local_dispatch_two_lookups {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->call_origins scope dispatch anchor origin ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name (actual_code_binding rest))s ->P s ->Ready s ->has_word s name orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name (actual_code_binding rest),s)=(None,t) ->
exists u last,reached anchor origin rest u /\P u /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\Ready u /\ordered_message_handles u bs msg /\evaluate(rest,u)=(None,last) /\state_frame t=state_frame last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(reached_local_dispatch_price_and_warm input ctxt s0 k sys dispatch anchor origin s t lower name (actual_code_binding rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)
as(u & last & key & Bind & Pu & Bu & Iu & Hu & Key & Mode & Body & Exit).
unfold actual_code_binding in Bind,Body.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Bind Body)as(vs & b & ls & rt & val & z & fin & Args & L & At & Call & Shape & RestAt & Tail & E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _ (strlit "ext_code_of")[Var Local(strlit "code_address")] b ls rt Bind (conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(normal_bind_clock _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(reached_initialized_ext_setup input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor (lookup_indexes_data u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) Order eq_refl (lookup_key_data u en _ _ _ Mode eq_refl eq_refl eq_refl) Fr Root ltac:(destruct Geo as[->|G];lia) (message_setup_same u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu) Hu Call)as(Pz & Hz & Bz).
pose proof(initialized_lookup_indexes input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active Real) U Saved Time Floor (lookup_indexes_data u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) Order eq_refl(lookup_key_data u en _ _ _ Mode eq_refl eq_refl eq_refl) Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in * end.
exists v,fin;split;[exact RestAt|split;[exact(message_setup_same z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(lookup_indexes_data z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End QcyR.

Module Qaoz.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.
Import QwA QW1.
Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import QaK Qls QbW QPG QbP Qbk.
Definition expansion_names:=member_name(map strlit ["frame_mem_alloc";"memzero"]).
Lemma expansion_arenas {F}(s t:state 64 F)ret:mapped s ->guest_arenas s ->
evaluate(function_body guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->guest_arenas t.
Proof.
intros M A E;refine(arena_check_sound expansion_names _ (function_body guestFn_extend_memory) eq_refl s t _ M A E Logic.I).
intros f Allow vs b ls sh L x y val Mx Ax Run;change(bool_decide(strlit "frame_mem_alloc"=f)||(bool_decide(strlit "memzero"=f)||false)=true)in Allow.
repeat rewrite orb_true_iff in Allow;destruct Allow as[X|[X|X]];[apply bool_decide_spec in X|apply bool_decide_spec in X|discriminate X];subst f.
- assert(Fn:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]. exact(frame_allocation_ordered (set_locals ls x) y val (proj1 Mx) Ax Run).
- assert(Fn:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct Ax as(h & fp & sp & Ptr & Ord);exists h,fp,sp;split;[unfold arena_pointers;rewrite(memzero_keeps_globals (set_locals ls x) y _ (proj1 Mx) Run);exact Ptr|exact Ord].
Qed.
Definition expansion_global_keys:=map strlit ["heap_ptr";"bs";"ts";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Definition expansion_memory {F}(s t:state 64 F)ev:=
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\
(forall a,w2n ev<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
Import Q4t Q3u QtC QGn QjA.
Definition indexed_message_setup {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_setup_same {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->indexed_message_setup s ev rec root bs pl rows n bo arr tx log builder msg fence first ->indexed_message_setup t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E D B (P & Ix);exact(conj(message_setup_same s t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B P)(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first Ix E D B)). Qed.
Theorem indexed_expansion_frame {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
guest_arenas t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
indexed_message_setup s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
indexed_message_setup t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Arenas Keys D B Mem (Live & Ix);split;[exact(expanded_setup_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Arenas Keys D B Mem Live)|].
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros k In;apply Keys;cbn in In|-*;tauto|exact(proj1 Mem)].
Qed.
Theorem indexed_setup_slot_frame {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,(forall i,List.In i [32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
indexed_message_setup s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
indexed_message_setup t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Gl D B Mem (Live & Ix);split;[exact(message_setup_slot_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Gl D B Mem Live)|].
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros;now rewrite Gl|].
intros addr H;apply Mem;intros i In;apply scratch_frame_slot_disjoint;try exact Fr;cbn in In;intuition lia.
Qed.
End Qaoz.

Module QcyS.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba.
Import Q6O Qac6.
Import QwA QW1 QJt Qacv.
Import QG2 QaI QaC Qb5 Qa8 QaK QgD Qcq Qbst.
Definition buffer_setup_leaf (p:prog 64):=(match p with panLang.Store a e=>slot_write [64;72;184] a e|_=>false end)||arithmetic_read_only(arithmetic_reader 5)p.
Definition buffer_warm_leaf op(p:prog 64):bool:=buffer_setup_leaf p || match p with
|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=original_warm(masked_operand_name op))
|DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost") &&bool_decide(p=price_and_warm(masked_operand_name op)(lookup_tail op))
|_=>false end.
Lemma buffer_warm_leaf_cases op p:buffer_warm_leaf op p=true ->buffer_setup_leaf p=true \/p=original_warm(masked_operand_name op) \/p=price_and_warm(masked_operand_name op)(lookup_tail op).
Proof.
unfold buffer_warm_leaf;rewrite orb_true_iff;intros[L|C];[left;exact L|right];destruct p;try discriminate C;apply andb_true_iff in C as[_ Eq];apply bool_decide_spec in Eq;auto.
Qed.
Example buffer_warm_sites op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)post_price_allow(setup_prefix op)=true /\
keeps_operand_on_descent(masked_operand_name op)(buffer_warm_leaf op)(setup_prefix op)=true /\
fallthrough_check buffer_setup_leaf post_price_allow(lookup_tail op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity] end;auto. Qed.
Import Qane Qaoz QtC QGn QjA.
Lemma indexed_normal_buffer_setup_leaf {F}op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->buffer_setup_leaf q=true ->
fallthrough_preserves(setup_prefix op)s(fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first /\placed_frame_buffer u ev)q.
Proof.
intros M Fr Root Order Q x y R ((P & Ix) & Buf) Run.
destruct(normal_buffer_setup_leaf op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Order Q x y R (conj P Buf) Run)as(Py & By).
split;[split;[exact Py|]|exact By].
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Ex:active_child x ev)by exact(proj1(proj1(proj2(proj2 P)))).
apply orb_true_iff in Q as[Store|Read].
- destruct q;try discriminate Store;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Run with evaluate(panLang.Store ?a ?e,_) = _=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E end.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ x ev dst v Store Ex A V)as(i & scalar & J & -> & ->).
apply(lookup_handles_heap_words x y bs pl rows n bo arr tx log builder msg fence first Ix);try assumption.
+ intros;now rewrite(proj2(store_keeps_bindings _ _ _ _ Run)).
+ intros addr Small;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));apply scratch_frame_slot_disjoint;try exact Fr;cbn in J;intuition lia.
- apply(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first Ix);[exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Read x y None (path_code _ _ (proj1 M) _ _ R) Run)|exact Dom|exact Byte].
Qed.
End QcyS.

Module QcQ7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4t Qls Qrd QQ QaI Q3u QaC Qaj Qaq Qay QaF Qag QG Qbt QaA Qb5 Qxs.
Import string.
Import mlstring.
Open Scope N_scope.

Import QU QbcM Qaoz.
Lemma indexed_clear_inside_frame_buffer {F}(s t:state 64 F) dst len base size
ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->
evaluate(dynamic_clear dst len,s)=(None,t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->locals t=locals s /\ P t.
Proof.
intros M Fr Root Order D N Low High Run P Live.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(dynamic_clear_range s t dst len base size (proj1 M) D N
ltac:(change(size+32<18446744073709551616);lia) ltac:(pose proof(w2n_lt ev);lia) Run)as(L & G & W).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
split;[exact L|]. apply(indexed_expansion_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order);try assumption.
- destruct(proj1(proj1 Live))as(h & fp & top & Ptr & Ord);exists h,fp,top;split;[unfold arena_pointers in *;now rewrite G|exact Ord].
- intros k _;now rewrite G.
- split;[intros a A;apply W;left;lia|intros a A _ _;apply W;right;lia].
Qed.

Lemma indexed_store_expansion_length {F}(s t:state 64 F) e w
ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s e=Some(ValWord w) ->evaluate(panLang.Store (gas_addr(strlit "ev")32) e,s)=(None,t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros Fr Root Order V Run P Live.
pose proof(gas_address_eval s _ ev 32 (proj1(proj1(proj2(proj2(proj1 Live))))))as Addr.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(indexed_setup_slot_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order (proj2(store_keeps_bindings _ _ _ _ Run)) Dom End);[|exact Live].
intros a H;apply(proj2(proj2(stored_word _ _ _ _ _ _ Addr V Run)));apply H;cbn;auto.
Qed.

Lemma indexed_expansion_tail_setup {F}(s t:state 64 F) dst len base size newlen rv
ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->has_word s(strlit "nlen")newlen ->
evaluate(expansion_tail dst len,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order D N Low High New Run P Live.
destruct(returning_sequence (dynamic_clear dst len) _ _ _ _ eq_refl Run)as(u & Clear & Rest).
destruct(returning_sequence (panLang.Store (gas_addr(strlit "ev")32) (Var Local(strlit "nlen"))) _ _ _ _ eq_refl Rest)as(v & Store & End).
destruct(indexed_clear_inside_frame_buffer s u dst len base size ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order D N Low High Clear Live)as(Loc & Pu).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(has_word u(strlit "nlen")newlen);unfold has_word in *;now rewrite Loc).
pose proof(indexed_store_expansion_length u v _ newlen ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order V Store Pu)as Pv.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;first[exact Pv|exact(indexed_setup_same v (empty_locals v) ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Pv)].
Qed.
End QcQ7.

Module QdiI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4t Qls Qrd QQ QaI Q3u QaC Qaj Qaq Qay QaF Qag QG Qbt QaA Qb5 Qxs.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbcM QU QT QaU Qba QY Qbz Qc7 QhI QdR Qi3 QaMp Qig Qct QN.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower (Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add [frame_slot 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match expand_body with Seq _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (If _ p _) _))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq (If expansion_cond growth_arm panLang.Skip)(expansion_tail clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(frame_slot 32)(Dec(strlit "cap")One(frame_slot 40)
(Dec(strlit "nlen")One(Op Add [Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:expand_body=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.

Import QYj Qaoz QcQ7.
Theorem indexed_expansion_within_capacity {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N) rv:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Floor Enough Limit Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite seq_from_skip in B3 by(rewrite if_zero by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read entry ev 24 _ Ev (scalar_frame_access s ev 24 M Fr ltac:(lia) eq_refl) Base)as Slot.
remember(frame_slot 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Pe:P entry)by exact(indexed_setup_same s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
pose proof(indexed_expansion_tail_setup entry u3 clear_address expand_quantity (n2w(base+len)) size (n2w(len+size)) rv ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order A Sz
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) New B3 Pe)as Pu.
unfold P;apply(indexed_setup_same u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End QdiI.

Module QdiJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4t Qls Qrd QQ QaI Q3u QaC Qaj Qaq Qay QaF Qag QG Qbt QaA Qb5 Qxs.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbcM QU QT QaU Qba QY Qbz Qc7 QhI QdR Qi3 QaMp Qig Qct QN.
Local Opaque evaluate.
Import Qbzn QYj QaZ Qls Qgc QZ QalI QIF.
Definition capacity_delta:=Op Sub [Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add [frame_slot 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(gas_addr(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(reserve_frame capacity_delta)(Seq(dynamic_clear slack_start capacity_delta)install_capacity).


Lemma eval_capacity_delta {F}(s:state 64 F) cap nc:has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.

Import QbG6 Qaoz.
Lemma indexed_reserve_and_clear_setup {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap nc:word 64):
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t /\locals t=locals s /\gas_cell t ev 24=Word base /\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Rest);destruct(seq_done _ _ _ _ Rest)as(v & Clear & Store).
destruct(reserve_frame_effect s u _ fp sp (nc-cap)%w (proj1 M)(proj1(proj1 Live)) Fp Sp Ord
(eval_capacity_delta s cap nc Cap New) Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2(proj1 Live)))))).
assert(Cu:has_word u(strlit "cap")cap)by(unfold has_word;now rewrite Lu).
assert(Nu:has_word u(strlit "ncap")nc)by(unfold has_word;now rewrite Lu).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(frame_slot 24)=Some(ValWord base)).
{ apply(frame_slot_read u ev);[exact Ev|apply(scalar_frame_access u ev 24 Mapped Fr ltac:(lia) eq_refl)|unfold gas_cell;rewrite Mu;exact Base]. }
unfold slack_start;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(dynamic_clear_range u v slack_start capacity_delta (base+cap)%w amount (proj1 Mapped) D Count
ltac:(change(amount+32<18446744073709551616);lia) ltac:(lia) Clear)as(Lv & Gv & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store))as Lt;pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Gt.
assert(Addr:eval v(gas_addr(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply gas_address_eval;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(has_word v(strlit "ncap")nc);unfold has_word;now rewrite Lv).
pose proof(proj2(proj2(stored_word _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:guest_arenas t).
{ destruct Au as(h & f & top & Ptr & Good);exists h,f,top;split;[unfold arena_pointers;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[|split;[congruence|split;[|lia]]].
- pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(indexed_expansion_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order At);try assumption.
+ intros k I;rewrite Gt,Gv;apply Keys;exact I.
+ split;[intros a H;rewrite Wt by(apply scratch_frame_slot_disjoint;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu|intros a H _ Dif;exact(High a H Dif)].
- unfold gas_cell;rewrite High;[exact Base|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa8.offset_equal ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
End QdiJ.

Module QdiK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4t Qls Qrd QQ QaI Q3u QaC Qaj Qaq Qay QaF Qag QG Qbt QaA Qb5 Qxs.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbcM QU QT QaU Qba QY Qbz Qc7 QhI QdR Qi3 QaMp Qig Qct QN.
Local Opaque evaluate.
Import Qbzn QYj QaZ Qls Qgc QZ QalI QIF.
Import QbG6 QaB.
Definition cap_name:=strlit "ncap".
Definition growth_choice:=match growth_arm with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Definition initial_capacity:=match growth_arm with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition proposed_capacity (c len:word 64):=if w2n c <? w2n len then (len+n2w 1024)%w else c.
Definition choice_state {F}(s:state 64 F)(c len:word 64):=
if w2n c <? w2n len then set_var cap_name(ValWord(len+n2w 1024)%w)s else s.
Lemma doubled_capacity {F}(s:state 64 F) cap:has_word s(strlit "cap")cap ->
eval s initial_capacity=Some(ValWord(cap*n2w 2)%w).
Proof. intro C;cbn[initial_capacity growth_arm expand_body function_body guestFn_extend_memory body eval extra.OPT_MMAP];rewrite C;reflexivity. Qed.
Lemma capacity_choice_run {F}(s t:state 64 F)c len:
has_word s cap_name c ->has_word s(strlit "nlen")len ->evaluate(growth_choice,s)=(None,t) ->
t=choice_state s c len.
Proof.
intros C L E.
change(evaluate(If(Cmp Lower (Var Local cap_name)(Var Local(strlit "nlen")))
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

Import QbLN Qaoz QdiJ.
Theorem indexed_growth_arm_setup {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap newlen:word 64):
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t /\gas_cell t ev 24=Word base /\w2n base+w2n newlen<=w2n ev /\
(forall k w,k<>cap_name ->has_word s k w ->has_word t k w).
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(seq_done _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:has_word en(strlit "nlen")newlen)by(apply bind_other;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen (bind_same _ _ _) L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->has_word s k w ->has_word after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply bind_other;[congruence|]);exact H. }
assert(Nc:has_word after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply bind_same).
assert(Ca:has_word after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:memory_globals after=memory_globals s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
pose proof(indexed_setup_same s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:gas_cell after ev 24=Word base)by(unfold gas_cell;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(indexed_reserve_and_clear_setup after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc
Ma Fr Root Order ltac:(now rewrite Gl) ltac:(now rewrite Gl) Ord Below Floor Covered ltac:(lia) Ba Ca Nc Rest Pa)as(Pu & Lu & Bu & Room).
split;[unfold P;apply(indexed_setup_same u);[reflexivity|reflexivity|reflexivity|exact Pu]|].
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply leave_word;[congruence|unfold has_word;rewrite Lu;apply Keep;assumption].
Qed.
End QdiK.

Module QdiL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4t Qls Qrd QQ QaI Q3u QaC Qaj Qaq Qay QaF Qag QG Qbt QaA Qb5 Qxs.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbcM QU QT QaU Qba QY Qbz Qc7 QhI QdR Qi3 QaMp Qig Qct QN.
Local Opaque evaluate.
Import QYj QbLN QaK.
Import Qaoz QcQ7 QdiK.
Theorem indexed_expansion_with_growth {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N)(fp sp:word 64) rv:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
assert(Pe:P entry)by exact(indexed_setup_same s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
destruct(indexed_growth_arm_setup entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Root Order Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch Pe)as(Pm & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Branch (M:mapped entry)).
assert(Lm:has_word mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read mid ev 24 _ (proj1(proj1(proj2(proj2(proj1 Pm))))) (scalar_frame_access mid ev 24 Mm Fr ltac:(lia) eq_refl) Bm)as Slot.
unfold clear_address;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(indexed_expansion_tail_setup mid u3 clear_address expand_quantity (n2w(base+len)) size (n2w(len+size)) rv ev rec root bs pl rows n bo arr tx log builder msg fence first Mm Fr Root Order A (Keep (strlit "expand_by")(n2w size) ltac:(discriminate) Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep (strlit "nlen")(n2w(len+size)) ltac:(discriminate) New) Tail Pm)as Pu.
unfold P;apply(indexed_setup_same u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End QdiL.

Module QdiM.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qan Qbt.
Import QwA QEK.
Import QJt QG2.
Import QIF Qig.
Import QYj.

Import QJM.
Import Qcq.
Import Qaoz QdiI QdiL.
Lemma indexed_placed_expansion_returns {F} op(u v out:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first val:
(op=244 \/op=250) ->mapped u ->frame_record ev ->w2n rec+104<=w2n ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached(setup_prefix op)u expand_body v ->indexed_message_setup v ev rec root bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(locals v)(strlit "expand_by")<>Some(ValWord(n2w 0:word 64)) ->evaluate(expand_body,v)=(Some(panSem.Return val),out) ->
placed_frame_buffer v ev ->indexed_message_setup out ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op Mu Ev Gap Fr Order R Pv Nonzero Expand (fp & Fp & Floor & Len & Cap).
pose proof(path_mapped _ _ _ _ Mu R)as Mv;destruct(handler_request_bound op u v Op (proj1 Mu) R)as(amount & Sz & Bound).
destruct(proj1(proj2(proj1 Pv)))as(f & sp & Fp' & Sp & Ord & Below);rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(intro E;apply Nonzero;rewrite <-E;exact Sz').
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
- exact(indexed_expansion_within_capacity v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount) val Mv Ev Fr Order B L C Sz' NZ Floor Within ltac:(lia) Expand Pv).
- exact(indexed_expansion_with_growth v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Fr Order B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand Pv).
Qed.
End QdiM.

Module QcbP.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qan Qbt.
Import QwA QEK.
Import QJt QG2.
Import QIF Qig.
Import QYj.

Import Qbq Qid Qax Qko Qbc.
Import Qpn QaKx QW1.
Import QJM Qbl.
Import QaK QQ Q5u QgD Qcq QiH Qa8 QaI QaC Qcm.
Import QalA QRm QalX Qbst Q3V QOx.
Import QcwV Qbzm Qaad.
Import QcwW Q9k.
Import Qac7 Qane.
Definition remaining_setup_call f:=post_price_allow f &&negb(bool_decide(f=strlit "ext_code_of")).
Example remaining_setup_checks op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)remaining_setup_call(setup_prefix op)=true /\
fallthrough_check buffer_setup_leaf remaining_setup_call(after_code_lookup op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity] end;auto. Qed.
Import Qaom Qaoz QdiM QSl.
Theorem indexed_remaining_setup_invocation {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun v=>indexed_message_setup v ev rec root bs pl rows n bo arr tx log builder msg fence first in
forall q f args,remaining_setup_call f=true ->calls_here q f args ->returned_invocation(setup_prefix op)s(fun v=>P v /\placed_frame_buffer v ev)q f args.
Proof.
intros Op M Fr Gap Root Order P q f args Allow Here x p ls rt rv z R (Px & B) Entry Run.
assert(Same:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y).
{ intros u v E;exact(indexed_setup_same u v ev rec root bs pl rows n bo arr tx log builder msg fence first (f_equal (@memory_globals _) E) (f_equal (@memaddrs _ _) E) (f_equal (@be _ _) E)). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude];pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(entered_setup_site _ _ _ _ _ _ _ _ _ R Here Entry)as Site.
set(en:=set_locals ls(dec_clock x))in *;assert(Pen:P en)by exact(Same x en eq_refl Px).
assert(Be:placed_frame_buffer en ev)by exact(buffer_data_transfer x en ev eq_refl B).
pose proof Entry as(vs & _ & L & _);assert(Ev:active_child x ev)by exact(proj1(proj1(proj2(proj2(proj1 Px))))).
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 Mx)in L;pose proof(arithmetic_reader_sound 12 f Read vs p ls rt L en z _ (proj1 Mx) Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);split;[exact(indexed_setup_same en z ev rec root bs pl rows n bo arr tx log builder msg fence first Data D Byte Pen)|exact(buffer_data_transfer en z ev Data Be)]. }
unfold setup_effect_names in Named;apply member_name_in in Named;destruct Named as[<-|[<-|Names]].
+ split;[exact(gas_price_entry x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order (or_introl eq_refl) Px Entry Run)|exact(slot_buffer x z (strlit "charge_gas") args p ls rt ev _ eq_refl Mx Ev Entry Run B)].
+ split;[exact(gas_price_entry x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order (or_intror eq_refl) Px Entry Run)|].
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(expansion_cost,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
exact(buffer_data_transfer x z ev (combined_quote_data en z ev rv Mx Fr Ev Run) B).
+ destruct Names as[<-|[<-|[<-|[<-|[]]]]];try discriminate Exclude.
* discriminate NotExt.
* assert(Fe:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fe L)as ->.
destruct(classical_dec(FLOOKUP(locals en)(strlit "expand_by")=Some(ValWord(n2w 0:word 64))))as[Zero|NZ].
-- pose proof(empty_expansion_returns en z rv Zero Run)as Eq;split;[exact(Same en z Eq Pen)|exact(buffer_data_transfer en z ev (f_equal (@memory_globals _) Eq) Be)].
-- split;[exact(indexed_placed_expansion_returns op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site Pen NZ Run Be)|exact(placed_expansion_buffer_after op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site (proj1 Pen) NZ Run Be)].
Qed.
End QcbP.

Module QaqU.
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


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QwA QW1 QJt Qacv.
Import QG2 Qaow Qaic QgD Qcq.
Import QjU Qaom Qane.
Import QP5 QcyR.
Import QcyS QcbP Qaoz QbW8.
Theorem indexed_handler_setup {scope:prog 64} input ctxt s0 k sys dispatch op s t lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch (operand_suffix op)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->frame_record ev ->w2n rec+104<=w2n ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=masked_operand_name op in let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->placed_frame_buffer s ev ->has_word s name(ev+n2w 240)%w ->evaluate(setup_prefix op,s)=(None,t) ->
P t /\placed_frame_buffer t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:call_origins scope dispatch(setup_prefix op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(before_mark_call_origins started_mark (operand_suffix op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u /\placed_frame_buffer u ev).
assert(Same:forall x y:state 64 _,state_frame y=state_frame x ->J x ->J y).
{ intros x y E (Px & B);split;[apply(indexed_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)|exact Px]|exact(buffer_data_transfer x y ev(f_equal (@memory_globals _)E)B)]. }
pose proof(indexed_normal_buffer_setup_leaf op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(indexed_remaining_setup_invocation op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_ & Keeps & _);destruct(remaining_setup_checks op Op)as(Checked & Tail).
refine(operand_leaf_check_sound (setup_prefix op)s J (masked_operand_name op)(ev+n2w 240)%w Same (buffer_warm_leaf op)remaining_setup_call _ _ _ Checked Keeps s t(reached_root _ _) (conj Ps Buf) Key Run).
- intros q Allow x y R (Px & B) Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+ exact(Leaf q M Fr Root Geo L x y R (conj Px B) E).
+ subst q;split;[exact(original_warm_price_entry x y (masked_operand_name op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R) Fr Root Px Word E)|exact(original_warm_buffer x y (masked_operand_name op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R) Fr Root (proj1 Px) Word E B)].
+ subst q;destruct(proj2 Px)as(Ix & Handles).
pose proof(handler_code_binding op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite frame_slot_offset;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(reached_local_dispatch_two_lookups input ctxt s0 k sys dispatch (setup_prefix op)s x y lower (masked_operand_name op)(after_code_lookup op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R (proj1 Px) Ix Word ltac:(change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia) ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia) E)as(u & last & At & Pu & Bu & Iu & Hu & Rest & Eq).
apply(Same last y Eq);exact(fallthrough_check_sound (setup_prefix op)s J Same buffer_setup_leaf remaining_setup_call (fun q C=>Leaf q M Fr Root Geo C) Call _ Tail u last At (conj (conj Pu(conj Iu Hu))(Bu B)) Rest).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
Qed.
End QaqU.

Module QcQ8.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qbh Qbg QqM Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QwA Qrd.
Import Qcq.
Import QjA QcQW.
Import QGn.
Import QFt QahF Qmg.
Import QcQ5 QJu QaqU Qai Qap Qa6 QvD Qct.
Theorem indexed_quiet_handler_live {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch (function_body(opcode_decl op))s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
P s ->placed_frame_buffer s ev ->evaluate(function_body(opcode_decl op),s)=(Some(panSem.Return ret),t) ->
indexed_driver_live t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars & Ar & Stack & Links & a & b & G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(tracked_lookup_root_live op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto) Ms Ars Ar Geo Fr SeparatedRanges Stack (conj Buf Entries) Links G Run)
as(u & last & Suffix & Body & End & Key & Bu & ArsU & ArU & StU & LinkU & GU).
assert(Cut:prefix_target started_mark [] (operand_suffix op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(operand_suffix op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(indexed_checked_call op _ u last ret Op eq_refl Cut (path_mapped _ _ _ _ Ms Suffix) Body)as(pre & en & mid & flag & Prefix & Data & Inner & Call & Args & Exit & SuffixTransfer).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu & Iu).
destruct(indexed_handler_setup input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Handler Suffix) U Saved Time Floor Order Op (proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges (conj AtU Iu) Bu Key Prefix)as((Pre & Ipre) & Bpre).
assert(En:ready en).
{ apply(message_setup_same pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(reached_domain _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:lookup_handles en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(reached_domain _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE & ArE & StE & LinkE & ac & sk & GE).
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2: { assert(Rejected:indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(rejected_generic_indexes en mid ev rec flag bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ien) Call Zero)as(_ & Im).
exact(indexed_stack_transfer last t ev rec bs pl rows n bo arr tx log builder msg fence first End (SuffixTransfer ev rec bs pl rows n bo arr tx log builder msg fence first (proj1 Geo) Im)). }
destruct Rejected as(S & It);split;[exact It|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo)) S)]]].
destruct Live as((hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & _) & (f & top & Fp' & Sp' & Inside) & _).
rewrite Sp in Sp';injection Sp' as <-;lia.
}
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(indexed_quiet_generic_live input ctxt s0 k _ s en mid ev rec tail bs pl rows n bo arr tx log builder msg fence first ac sk
D Site Kind (reached_trans _ _ _ _ _ _ Suffix Inner) (proj1 StE) ArsE ArE Geo Ien
(linked_memory_shared_child en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE (proj1 Geo) LinkE)
Call Args Floor)as(Im & child & cr & Fc & Low & Gap & St).
split;[exact(indexed_handles_frame mid t bs pl rows n bo arr tx log builder msg fence first Eq Im)|].
exists child,cr;split;[exact Fc|split;[exact Low|split;[exact Gap|]]].
exact(startup_stack_data mid t child cr (f_equal (@memory_globals _)Eq) St).
Qed.
End QcQ8.

Module QaqV.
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


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QwA QW1 QJt Qacv.
Import QG2 Qaow Qaic Qcq.
Import QjU Qaom Qane.

Import QapN QSl.
Import QjA.
Import QP5.
Import QaR QaN QaF QbO QcY Qct QJu QmC QaT Qbf QgD Qku.

Import QcQ8.
Theorem indexed_quiet_dispatch_live input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys driver head ->reached driver head frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->placed_frame_buffer s ev ->evaluate(frame_dispatch_call,s)=(None,t) ->
indexed_driver_live t bs pl rows n bo arr tx log builder msg fence first \/
(exists exn z,evaluate(dispatcher,dispatch_entry s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Cs _ _ (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Drive Site)))).
pose proof(reached_dispatch_entry driver head s t (n2w op) C Site Fetch Call)as Ds.
destruct(source_work_total statement_steps frame_dispatch_call s)as(j & W).
destruct(frame_call_execution s t (n2w op) j C Fetch Call W)as(z & cost & Price & [(rv & Run & -> & _)|(exn & h & Fail & _)]).
2:{ right;exists exn,z;exact Fail. }
destruct(call_handler_return driver head (dispatch_entry s(n2w op)) z op rv Op C eq_refl Ds Run)as(en & last & ret & Hen & Entry & Body & End).
pose proof(f_equal (@memory_globals _) Entry:memory_globals en=memory_globals s)as Data.
pose proof(indexed_quiet_handler_live input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo (indexed_handles_frame s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data (f_equal (@memaddrs _ _) Entry)(f_equal (@be _ _) Entry) Live)(buffer_data_transfer s en ev Data Buf) Body)as Good.
assert(Same:state_frame(set_locals(locals s)z)=state_frame last)by exact End.
assert(Transfer:indexed_driver_live last bs pl rows n bo arr tx log builder msg fence first ->indexed_driver_live(set_locals(locals s)z) bs pl rows n bo arr tx log builder msg fence first).
{ intros(I & active & ptr & F & Low & Gap & St);split;[exact(indexed_handles_frame last _ bs pl rows n bo arr tx log builder msg fence first Same I)|exists active,ptr;split;[exact F|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame(set_locals(locals s)z))active ptr);now rewrite Same]]]]. }
left;exact(Transfer Good).
Qed.
End QaqV.

Module Qaqz.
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
Import Qao QU QJ QT QN QaB QQ Qac QFu QPg Qsr Qdk QbO QaT Qbf Qjf QBs Qaa Qdd QcY.
Local Opaque evaluate guest_table.
Import QJu Qmg Q3I QvO Qee Qct.

 
Lemma indexed_dispatch_catch {F}(s z t:state 64 F) exn bs pl rows n bo arr tx log builder msg fence first:
mapped z ->indexed_driver_live z bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_error_call,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
indexed_driver_live t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (Ix & ev & rec & Fr & Low & Gap & Stack) Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
destruct(caught_handler_body caught t exn (proj1 M) eq_refl Catch)
as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(indexed_stack_transfer z entry ev rec bs pl rows n bo arr tx log builder msg fence first
eq_refl (conj Stack Ix))as((Ev & Cur & Empty & Placed) & G).
pose proof(exception_stack_placement entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(exception_lookup_handles entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first
M G Empty Ev Fr Cur Low Gap Arg Body)as Iu.
destruct(indexed_stack_transfer u t ev rec bs pl rows n bo arr tx log builder msg fence first
End (conj St Iu))as(S & I).
split;[exact I|exists ev,rec;auto].
Qed.
End Qaqz.

Module Qari.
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


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QwA QW1 QJt Qacv.
Import QG2 Qaow Qaic Qcq.
Import QjU Qaom Qane.

Import QapN QSl.
Import QjA.
Import QP5.
Import QaR QaN QaF QbO QcY Qct QJu QmC QaT Qbf QgD.
Import Qoz QbA QbF QaqT Qb1 QIH Qmz Qku.
Import QaqV.
Import Q3B Qaqz Qmg Qaf Qaa QcP.
Theorem caught_quiet_prefix input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let L:=fun st=>indexed_driver_live st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->~unmodified_root a ->L a -> lookup_handles b bs pl rows n bo arr tx log builder msg fence first /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~indexed_opcode_case a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244 /\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,separated_records ev rec tail /\frame_record root /\(root=ev \/w2n ev+280<=w2n root) /\message_setup_state a ev rec root bs pl rows n bo arr tx log builder msg fence first /\placed_frame_buffer a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (function_body(opcode_decl(w2n op))) en ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body(opcode_decl(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last)) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head frame_loop x /\lookup_handles x bs pl rows n bo arr tx log builder msg fence first /\(enters_loop frame_guard x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
apply(indexed_driver_prefix head ended rv lower bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Hd)) Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary & Layout & Exit).
destruct(classic(w2n op=244 \/w2n op=250))as[Call|Different];[|apply Ordinary;tauto].
destruct(Layout Call)as(ev & rec & tail & root & Sep & Fr & Geo & Ready & Buf).
destruct(indexed_quiet_dispatch_live input ctxt s0 k sys head (w2n op) a b lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr Geo Fetch (proj1 La) Ready Buf Step)as[Done|[exn [z Fail]]];[exact Done|].
assert(Ma:mapped a)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd At)))).
pose proof(reached_dispatch_entry frame_dispatch_call a a b (n2w(w2n op)) (proj1 Ma) (reached_root _ _) Fetch Step)as Ds.
destruct(call_handler_exception frame_dispatch_call a (dispatch_entry a(n2w(w2n op))) z (w2n op) exn Call
(proj1 Ma) eq_refl Ds Fail)as(en & last & Hen & Entry & Body & End).
pose proof(f_equal (@memory_globals _) Entry:memory_globals en=memory_globals a)as Data.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hen Step Body)as TimeLast.
pose proof(Exit Call ev rec tail root en last exn Sep Fr Geo (reached_trans _ _ _ _ _ _ At Hen)
(message_setup_same a en ev rec root bs pl rows n bo arr tx log builder msg fence first Data
(f_equal (@memaddrs _ _) Entry)(f_equal (@be _ _) Entry) Ready)
(buffer_data_transfer a en ev Data Buf)
(indexed_handles_frame a en bs pl rows n bo arr tx log builder msg fence first Entry (proj1 La))
Body (N.le_trans _ _ _ Bound TimeLast))as(I & child & ptr & F & Low & Gap & Stack).
destruct(source_work_total statement_steps frame_dispatch_call a)as(j & W).
destruct(frame_call_execution a b (n2w(w2n op)) j (proj1 Ma) Fetch Step W)
as(z' & cost & Price & [(val & Run' & _)|(err & h & Run' & Catch & _)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as <- <-.
refine(indexed_dispatch_catch a z b exn bs pl rows n bo arr tx log builder msg fence first
(mapped_preserved _ (dispatch_entry a(n2w(w2n op))) _ _ Fail Ma) _ Catch).
destruct(indexed_stack_transfer last z child ptr bs pl rows n bo arr tx log builder msg fence first
End (conj Stack I))as(Sz & Iz).
split;[exact Iz|exists child,ptr;auto].
Qed.
End Qari.

Module QcQ9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qef QKP Qct.
Import QmO QgM.
Import Qjf QmN Qb6 Qbu QaL Qjr.
Import QiK Qqg QeK QJa QQ QSj Qafq QtG Qaj QaC.
Import QV7 Qat QeC.
Import Qca QYO Qba.
Import QwA QbMp Qcq.
Import QjA.
Import Qiu QeT QaB.
Import extra.

Local Example masked_quiet:evm_quiet_fn(strlit "to_address_masked")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma throwing_operand_binding {F} key sh f args q root (start s t:state 64 F) err price:
operand_binding_price f=Some price ->code s=guest_table ->
reached root start (DecCall key sh f args q) s ->
evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")err),t) ->
memory_globals t=memory_globals s \/
exists mid last,binding_reaches s mid key f args /\reached root start q mid /\
evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),last) /\state_frame t=state_frame last.
Proof.
intros Price C Site E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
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
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
+ apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as Eq;subst b.
left;exact(pop_exception_memory (set_locals ls(dec_clock s)) z _ _ C Call).
+ destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate Price].
exfalso;exact(evm_free_sound (b,set_locals ls(dec_clock s)) C
(quiet_callee _ _ _ _ _ _ C Entry masked_quiet) _ _ Call err eq_refl).
Qed.
End QcQ9.

Module QdiN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qef QKP Qct.
Import QmO QgM.
Import Qjf QmN Qb6 Qbu QaL Qjr.
Import QiK Qqg QeK QJa QQ QSj Qafq QtG Qaj QaC.
Import QV7 Qat QeC.
Import Qca QYO Qba.
Import QwA QbMp Qcq.
Import QjA.
Import QcQ9 Qmg QGn.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem scanned_throwing_operands {F} fuel p root(start s t:state 64 F) ev rec ret tail n (bound:bool) bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
(placed_frame_buffer s ev /\lookup_handles s bs pl rows count bo arr tx log builder msg fence first) ->linked_frame_state s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->has_word s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
indexed_stack_state t ev rec bs pl rows count bo arr tx log builder msg fence first \/
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
(placed_frame_buffer u ev /\lookup_handles u bs pl rows count bo arr tx log builder msg fence first) /\linked_frame_state u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\(scanned_to operand_name fuel p bound=true ->has_word u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac same_operands Scan s t:=right;injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- same_operands Scan s t.
- destruct p;try solve[same_operands Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn [scanned_to];cbn [scan_message_operands]in Scan;destruct(operand_binding_price f)as[cost|]eqn:Price;[|same_operands Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(throwing_operand_binding _ _ _ _ _ _ _ _ _ _ _ Price (proj1 M) Site Run)
as[Same|(mid & last & Bind & At & Body & End)].
{ left;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);split.
- exact(startup_stack_data s t ev rec Same (proj1 Live)).
- exact(lookup_handles_data s t _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Buf) Same D B). }
destruct(linked_operand_binding s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs & body & ls & rt & val & z & _ & _ & Call & ->);exact(mapped_preserved _ _ _ _ Call M)).
pose proof(binding_tracks_to operand_name s mid ev bound _ f _ M (proj1(proj1 Live)) Bind Prev)as NextTo.
pose proof(operand_binding_buffer s mid _ f _ ev cost Price M Fr (proj1(proj1 Live)) Bind (proj1 Buf))as Bmid.
pose proof(operand_binding_lookup_handles s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr (proj1(proj1 Live)) Bind (proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr (conj Bmid Hmid) New At NextTo Body)as[Early|(u & fin & Reach & Eval & Data & Bu & Group & High & Gend & To)].
{ left;exact(indexed_stack_transfer last t ev rec _ _ _ _ _ _ _ _ _ _ _ _ End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
Theorem throwing_lookup_operand_prefix {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->frame_record ev ->(placed_frame_buffer s ev /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first) ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(function_body(opcode_decl op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first \/
exists u last,reached(function_body(opcode_decl op))s(operand_suffix op)u /\
evaluate(operand_suffix op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
(placed_frame_buffer u ev /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first) /\linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\has_word u(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold operand_suffix,message_operands.
destruct(scan_message_operands 8(function_body(opcode_decl op)))as[q price]eqn:Cut;cbn.
destruct(scanned_throwing_operands (masked_operand_name op) 8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live (reached_root _ s) ltac:(discriminate) Run)as[Early|(u & last & R & E & Frame & Bu & G & Hi & Gl & Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QdiN.

Module Qarj.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag QpV.
Import QzW QmN Qjf.
Import QwA.
Import QcyJ Qcq.
Import QjA QcyK.
Import QdiN Qmg.
Theorem throwing_lookup_root_live {F} op(s t:state 64 F) ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->frame_record root ->
(root=ev \/w2n ev+280<=w2n root) ->startup_stack s ev rec ->(placed_frame_buffer s ev /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first) ->child_message_links s ev msg ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first root a b ->
evaluate(function_body(opcode_decl op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first \/
exists u last,reached(function_body(opcode_decl op))s(operand_suffix op)u /\
evaluate(operand_suffix op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
has_word u(masked_operand_name op)(ev+n2w 240)%w /\(placed_frame_buffer u ev /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first) /\guest_arenas u /\child_arena u rec /\startup_stack u ev rec /\child_message_links u ev msg /\
linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(linked_memory_shared_child s bs pl rows n bo arr tx log builder msg fence first root ev a b G (proj1 Geo) Links)as Child.
destruct(throwing_lookup_operand_prefix op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M (proj1 Geo) Buf (conj Stack Child) Run)
as[Done|(u & last & R & Body & Eq & Bu & (St & New) & High & Gl & Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h & f & top & Ptr & Ord);exists h,f,top;split;[unfold arena_pointers in *;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in *;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(above_frame_keeps_handles s u ev root High Fr Above)as(KeepA & KeepB).
assert(Share:child_message_links u root msg).
{ destruct G as(_ & (floor & A & B & _) & _);destruct New as(_ & (hp & Pa & Pb & _) & (At & Bt));unfold child_message_links;split;congruence. }
exact(linked_memory_shared_child u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End Qarj.

Module QarQ.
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


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV.
Import Qsf.
Import Qac Qag.
Import QzW QmN.
Import QuH Qp6 QaL QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import QG2 Qaow Qaic Qcq.
Import QjU Qaom Qane.

Import QapN QSl.
Import QjA.
Import QP5.
Import QaR QaN QaF QbO QcY Qct QJu QmC QaT Qbf QgD.
Import Qoz QbA QbF QaqT Qb1 QIH Qmz Qku.
Import QaqV.
Import Q3B Qaqz Qmg Qaf Qaa QcP.
Import Qari Qarj Qafq QwA Qjf Qbu.
Theorem operand_quiet_prefix input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let L:=fun st=>indexed_driver_live st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->~unmodified_root a ->L a -> lookup_handles b bs pl rows n bo arr tx log builder msg fence first /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~indexed_opcode_case a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244 /\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,separated_records ev rec tail /\frame_record root /\(root=ev \/w2n ev+280<=w2n root) /\message_setup_state a ev rec root bs pl rows n bo arr tx log builder msg fence first /\placed_frame_buffer a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (operand_suffix(w2n op)) en ->
has_word en (masked_operand_name(w2n op))(ev+n2w 240)%w ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(operand_suffix(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last)) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head frame_loop x /\lookup_handles x bs pl rows n bo arr tx log builder msg fence first /\(enters_loop frame_guard x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
apply(caught_quiet_prefix input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary & Layout & Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars & Ar & Stack & Links & ac & sk & G).
destruct(throwing_lookup_root_live (w2n op) en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto) Me Ars Ar Geo Fr Place Stack (conj Buf Ix) Links G Body)
as[(S & I)|(u & z & Reach & Eval & End & Key & (Bu & Iu) & Au & Cu & Su & Lu & Gu)].
- split;[exact I|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo)) S)]]].
destruct Ready as((hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & _) & (f & top & Fp' & Sp' & Inside) & _).
rewrite Sp in Sp';injection Sp' as <-;lia.
- pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Body Eval)as Tz.
destruct(Exit Call ev rec tail root u z exn Geo Fr Place
(reached_trans _ _ _ _ _ _ Site Reach) Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu)))))) Bu Iu Eval (N.le_trans _ _ _ TimeLast Tz))
as(I & child & ptr & F & Low & Gap & St).
destruct(indexed_stack_transfer z last child ptr bs pl rows n bo arr tx log builder msg fence first
End (conj St I))as(S & J).
split;[exact J|exists child,ptr;auto].
Qed.
End QarQ.

Module QarR.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QrT Qalw Qaab QaeQ QaaW Qbu QT QaL QaF QaN QgH QQ Qgw QdD QrC QJV.
Open Scope N_scope.
Import finite_map.
Import QN QmK QJ Qa5 Qbs.
Local Opaque evaluate source_work guest_table function_body.
Import asm.
Import Q4V Qjr Qat Qac Qcz QU.
Import QaRt Qe5 QbvW QU2.
Import Qp6.
Import Qb6 QmN Qag.
Import Qab Qaq Qmg Qea Qel QdZ QbC Qaa.
Import QeT QFt QYm.
Local Example tail_quiet:evm_free evm_quiet_fn after_started=true.
Proof. vm_compute;reflexivity. Qed.

Theorem throwing_checked_call {F} op(s t:state 64 F)err:
(op=244 \/op=250) ->mapped s ->
evaluate(operand_suffix op,s)=(Some(Exception(strlit "EvmErr")err),t) ->
evaluate(setup_prefix op,s)=(Some(Exception(strlit "EvmErr")err),t) \/
exists pre en mid,evaluate(setup_prefix op,s)=(None,pre) /\memory_globals pre=memory_globals en /\
reached (operand_suffix op) s (function_body guestFn_generic_call) en /\
quiet_generic_arguments en /\
evaluate(function_body guestFn_generic_call,en)=(Some(Exception(strlit "EvmErr")err),mid) /\
state_frame t=state_frame mid.
Proof.
intros Kind M Run.
assert(Cut:prefix_target started_mark [] (operand_suffix op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(operand_suffix op)))after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ (reached_root _ s) Run)
as[Early|(site & last & Path & Site & Bind)];[left;exact Early|right].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
assert(Q:quiet_generic_arguments(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code guest_table(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(reached_code _ _ _ _ Site)).
pose proof(handler_generic_arguments op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Fn;apply generic_body_lookup in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(started_parts(operand_suffix op)))(function_body guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site (bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(function_body guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_ && _)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as -> _.
exfalso;refine(evm_free_sound (after_started,_) _ tail_quiet _ _ Tail err eq_refl).
exact(proj1(mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
exists pre,(set_locals ls(dec_clock site)),mid;exact(conj Exec(conj Data(conj At(conj Q(conj Body Exit))))).
Qed.
End QarR.

Module Qasa.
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


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV.
Import Qsf.
Import Qac Qag.
Import QzW QmN.
Import QuH QaL QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import QG2 Qaow Qaic Qcq.
Import QjU Qaom Qane.

Import QapN QSl.
Import QjA.
Import QP5.
Import QaR QaN QaF QbO QcY Qct QJu QmC QaT Qbf QgD.
Import Qoz QbA QbF QaqT Qb1 QIH Qmz Qku.
Import QaqV.
Import Q3B Qaqz Qmg Qaf Qaa QcP.
Import Qari Qarj Qafq QwA Qjf Qbu.
Import QarQ QarR QaqU Qp6 QGn.
Theorem split_quiet_prefix input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let L:=fun st=>indexed_driver_live st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->~unmodified_root a ->L a -> lookup_handles b bs pl rows n bo arr tx log builder msg fence first /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~indexed_opcode_case a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244 /\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,separated_records ev rec tail /\frame_record root /\(root=ev \/w2n ev+280<=w2n root) /\message_setup_state a ev rec root bs pl rows n bo arr tx log builder msg fence first /\placed_frame_buffer a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (operand_suffix(w2n op)) en ->
has_word en (masked_operand_name(w2n op))(ev+n2w 240)%w ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
(evaluate(setup_prefix(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last) /\
(forall g, reached (operand_suffix(w2n op)) en begin_generic g ->
message_setup_state g ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer g ev ->lookup_handles g bs pl rows n bo arr tx log builder msg fence first ->
quiet_generic_arguments g ->evaluate(begin_generic,g)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last))) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head frame_loop x /\lookup_handles x bs pl rows n bo arr tx log builder msg fence first /\(enters_loop frame_guard x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
apply(operand_quiet_prefix input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary & Layout & Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(throwing_checked_call (w2n op) en last exn Call Me Body)
as[Early|(pre & g & mid & Prefix & Data & Reach & Quiet & Throw & End)].
- exact(proj1(Exit Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix) Early TimeLast).
- destruct(indexed_handler_setup input ctxt s0 k sys head (w2n op) en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call (proj1 Geo)(proj1(proj2 Geo)) Fr Place (conj Ready Ix) Buf Key Prefix)
as((Pre & Ipre) & Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(reached_domain _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Body Throw)as Tmid.
destruct(proj2(Exit Call ev rec tail root en mid exn Geo Fr Place Site Key Ready Buf Ix)
g Reach (message_setup_same pre g ev rec root bs pl rows n bo arr tx log builder msg fence first (eq_sym Data) Dom Byte Pre)
(buffer_data_transfer pre g ev (eq_sym Data) Bpre)
(lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre (eq_sym Data) Dom Byte)
Quiet Throw (N.le_trans _ _ _ TimeLast Tmid))as(I & child & ptr & F & Low & Gap & St).
destruct(indexed_stack_transfer mid last child ptr bs pl rows n bo arr tx log builder msg fence first
End (conj St I))as(S & J).
split;[exact J|exists child,ptr;auto].
Qed.
End Qasa.

Module QdiO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import QgM Qef Q76.
Import QtC.
Import QRx QbW4 QbW5 Qrr QrT QnI QaA Qmg.
Import Qaby Qaci QeT.
Local Example refund_quiet:evm_free evm_quiet_fn refund_if_charged=true.
Proof. vm_compute;reflexivity. Qed.
Lemma indexed_throwing_reject_branch {F}(s t:state 64 F)ev rec rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(reject_branch,s)=(Some(Exception evm_tag rv),t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(quiet_before_throw (refund_slot 64 "gas") _ s t rv (proj1 M) eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw (refund_slot 72 "reservoir") _ u t rv (proj1 (mapped_preserved _ _ _ _ A M)) eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t rv (proj1 (mapped_preserved _ _ _ _ B (mapped_preserved _ _ _ _ A M))) refund_quiet End)as(w & Cond & Push).
pose proof(indexed_refund_store s u ev rec (gas_addr(strlit "ev")64)(Op Add [gas_load(strlit "ev")64;Var Local(strlit "gas")]) bs pl rows n bo arr tx log builder msg fence first eq_refl Fr I A)as Iu.
pose proof(indexed_refund_store u v ev rec (gas_addr(strlit "ev")72)(Op Add [gas_load(strlit "ev")72;Var Local(strlit "reservoir")]) bs pl rows n bo arr tx log builder msg fence first eq_refl Fr Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(indexed_optional_refund v w ev rec bs pl rows n bo arr tx log builder msg fence first Mv Fr Iv Cond)as Iw.
exact(indexed_stack_phrase_flow reject_push_tail w t ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr Iw Push eq_refl).
Qed.
End QdiO.

Module QdiP.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import MessageFields Qmg QtC QeH QGK QqG QdP QaK Qct.
Local Opaque evaluate guest_table.
Lemma indexed_child_allocation {F}(s t:state 64 F) ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first:
code s=guest_table ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
message_arguments s gas bank ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return val),t) ->
(exists m,val=ValWord m) /\ indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fr ((Ev & Cur & (empty & Empty) & Stack) & Ix) Args Run.
pose proof Stack as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Floor & Ord & Top).
destruct(child_message_globals s t fp sp val C Sp Fp Ord Run)as(m & V & Low & High & Globals).
destruct(constructed_child_message_footprint s t fp sp gas bank val C Sp Fp Ord Args Run)
as(region & Above & End & Keep).
assert(Key:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Globals,FLOOKUP_UPDATE;match goal with |-context[if ?b then _ else _]=>destruct b eqn:E end;[congruence|reflexivity]. }
split;[now exists m|split].
- unfold startup_stack,active_child;rewrite Key by discriminate;split;[exact Ev|].
rewrite Key by discriminate;split;[exact Cur|split].
+ exists empty;rewrite Key by discriminate;exact Empty.
+ apply(placed_stack_from_fields s t ev Stack).
* intros a (i & In & ->);apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* exists fp,m;split;[rewrite Key by discriminate;exact Fp|].
rewrite Globals,FLOOKUP_UPDATE;split;[reflexivity|lia].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first Ix _ D B _).
+ intros k In;apply Key;destruct In as[<-|[<-|[<-|[]]]];discriminate.
+ intros a H;apply Keep;left;lia.
Qed.
End QdiP.

Module QdiQ.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import MessageFields Qmg QtC QeH QGK QqG QdP QaK Qct.
Local Opaque evaluate guest_table.
Import QdiP QYm Qh7 Qqr QeT QagI Qjr Qbg.
Lemma indexed_throwing_launch {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(snd depth_parts,s)=(Some(Exception evm_tag err),t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run.
destruct(throwing_prefix_path _ _ _ Qvn.child_binding_cut _ _ _ _ _ _ (reached_root _ s) Run)
as[Early|(v & last & Path & Here & Bind)].
{ destruct(evaluate_invariants _ _ _ _ Early)as(D & _ & B & _).
exact(indexed_stack_same_data s t ev rec bs pl rows n bo arr tx log builder msg fence first
(read_only_sound _ (@mark_readers_sound F) _ child_prefix_is_read_only s t _ (proj1 M) Early) D B I). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(w & Prefix & Data).
pose proof(read_only_sound _ (@mark_readers_sound F) _ child_prefix_is_read_only s w None (proj1 M) Prefix)as Keep.
pose proof(indexed_stack_same_data s v ev rec bs pl rows n bo arr tx log builder msg fence first
(eq_trans(eq_sym Data)Keep)(reached_domain _ _ _ _ Here)(Qbg.reached_byte_order _ _ _ _ Here) I)as Iv.
assert(Cv:code v=guest_table)by(rewrite(reached_code _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
assert(Avoid:@callee_avoids F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(child_entry_arguments x vs p ls rt Look)as(-> & _).
exact(evm_free_sound (function_body guestFn_child_message,x) Code ltac:(vm_compute;reflexivity) _ _ Bad ex eq_refl). }
destruct(finished_bind_to_frame true _ _ _ _ (strlit "cm") One (strlit "child_message") binding_actuals launch_tail err Cv Avoid Here Bind)
as(vs & b & ls & rt & val & mid & fin & Args & Look & R & Body & Launch & Tail & End).
rewrite Cv in Look;destruct(child_entry_arguments(dec_clock v)vs b ls rt Look)as(-> & gas & bank & Typed).
destruct(indexed_child_allocation (set_locals ls(dec_clock v)) mid ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first Cv Fr
(indexed_stack_transfer v (set_locals ls(dec_clock v)) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Iv) Typed Body)as([m ->] & Im).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in * end.
assert(Cm:has_word site(strlit "cm")m)by(unfold site,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=guest_table)by(rewrite(reached_code _ _ _ _ Launch);exact(proj1 M)).
pose proof(launch_tail_throw site fin m err Cs Cm Tail)as Same.
apply(indexed_stack_transfer fin t ev rec bs pl rows n bo arr tx log builder msg fence first (eq_trans Exit End)).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
exact(indexed_stack_same_data site fin ev rec bs pl rows n bo arr tx log builder msg fence first Same D B
(indexed_stack_transfer mid site ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Im)).
Qed.
End QdiQ.
