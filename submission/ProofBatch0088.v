From Candidate Require Import ProofBatch0086 ProofBatch0074 ProofBatch0054 ProofBatch0047 ProofBatch0051 ProofBatch0043 ProofBatch0075 ProofBatch0000 ProofBatch0022 ProofBatch0004 ProofBatch0013 ProofBatch0009 ProofBatch0014 ProofBatch0055 ProofBatch0036 ProofBatch0056 ProofBatch0044 ProofBatch0018 ProofBatch0005 ProofBatch0057 ProofBatch0063 ProofBatch0058 ProofBatch0071 ProofBatch0042 ProofBatch0049 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0046 ProofBatch0006 ProofBatch0015 ProofBatch0037 ProofBatch0024 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0053 ProofBatch0041 ProofBatch0080 ProofBatch0087 ProofBatch0072 ProofBatch0007 ProofBatch0030 ProofBatch0059 ProofBatch0019 ProofBatch0027 ProofBatch0003 ProofBatch0011 ProofBatch0012 ProofBatch0045 ProofBatch0010 ProofBatch0033 ProofBatch0068 ProofBatch0025 ProofBatch0031 ProofBatch0028 ProofBatch0069 ProofBatch0070 ProofBatch0061 ProofBatch0008 ProofBatch0017 ProofBatch0032 ProofBatch0066 ProofBatch0065 ProofBatch0073 ProofBatch0060 ProofBatch0020 ProofBatch0067 ProofBatch0064 ProofBatch0076 ProofBatch0077 ProofBatch0078 ProofBatch0079 ProofBatch0084 ProofBatch0082 ProofBatch0062 ProofBatch0083 ProofBatch0081.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.

Module QUt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Quf Qyi Qcr Qar Qbj QaX Qam Qhx QU QaA Qae Qad QxD QY QQ QJ QGR Qb2 Qbw Qa4 Qpy QOD Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGR QRw QkB Qb2 Qar Qam QjZ QaA Qgf QY QU QZ Qtk.
Import Qhw Qh6 Qd4.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import words.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY QU Qat Qaj QdU Qdc.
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
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn QbN.
Import Qeh.
Import QbE Qlz Qb2 QvA Qa2 Qaw QaH Qad QZ Q1Y.
Import Q5v Qh6 QPj Qvk Qbh Qam.
Import Qgh Qaq.
Import Q83 QbL Qc5 Qef Qku.
Import Qagj Qyi QoK.
Import asm.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import QJ Qan QU Quy Qae Qat Qa1 Qhl QcS Qbp QlH QdS Qod Qdy Qcj Qjj.

Import QbT QlM QeJ QdG Qap.
Import QeK QhH QkR QjB Qaj QhG Qbl.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qjq Qax Qbi QB2 QN Qa6 Qbv.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg.
Import QxU Qac.
Import QbU Qbd.
Import QaQ QbL.
Import QEM.
Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke.
Import QGo Qy5.
Import QGX.
Import Qa2 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ.

Import QHv QEe QCl.
Import QAZ QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QHf Qv6.
Import Qr7 Q8m QHw Qar Qad Qdh Qrt QtD QnR QiL QaE.

Import Qco.
Import Qam QaH Qeh Qjm.
Import Qbk.
Import Qbh Qbe QaD Qbn Qaw QY QZ.
Import QoK Qd4 Qb2 Qhw Qc5 QbE Qaq.
Import ffi.
Import Qaw Qbj QbI QbP Qci Qdk QlG Qtx QY QT Qah QU QbX Qba Qb9 Qax Qabb Qaax Q7T Q0j QQO Qap QZ Qcj Qdf Qck QcK Qcd QaO QgC QcM QbT QaD QaL QQ Qat QSQ Qa2 Qdz Qab QaB QcT QrF Ql9 QaZ QbQ QJ Qbw Qe8 Qa5 Qaa QN QcD Qei Qch Qad Qao QhZ Qn8 QagU QzL Qh0 Q7b Qae.
Import Qhx Qacy Qb2 Qau QaH Qar Qac Qeh QaX Qg7 Qcg Qlz Qam QcU Qjm QafY QoK.
Import Q0U Q9W QNn Qahg Qdh Qd4 Qbh.

Import Qyi Quz QIA Qby.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Theorem warm_address_frames {F}(s t:state 64 F) child r hp a ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 168=Word(table_address r) ->
has_word s(strlit "addr")a ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->apart_from(fun b len=>b=a /\len=24)r ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
(forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell) /\
(forall key,List.In key[strlit "bs";strlit "ts";builder_index_name false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
cbn[eval lookup_kvar]in Ek;unfold has_word in Ha;rewrite Ha in Ek;injection Ek as <-.
assert(Etr:tab=table_address r).
{ pose proof(load_glob_w s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.
assert(Tr2:truncate_row e2 hp r)by exact(truncate_row_data s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:heap_ptr_at e2 hp)by exact H.
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
split.
- intros cell Hc;rewrite Mt;exact(reusable_set_high e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body cell Hc).
- intros key In;rewrite Gt;exact(block_set_names e2 z v Me2 Body key In).
Qed.

 
Theorem warm_address_prep_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child key written second pa pb ret:
let pair:=[auth_row written pa;auth_row second pb] in
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
prep_links s bs pl rows n bo arr tx log builder msg fence first child ->(exists v,gas_cell s child 168=Word v) ->
has_word s(strlit "addr")key ->aligned 3 key ->
(forall hp r,heap_ptr_at s hp ->gas_cell s msg 152=Word(table_address r) ->reusable_instance_ready s hp r ->
w2n key+24<=w2n hp /\apart_from(fun c k=>c=key /\k=24)r /\instance_group s hp(below_owns prefix_base written)pair /\
(forall row,List.In row pair ->apart_from(instance_segments row)r)) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists hp stop moved,heap_ptr_at s hp /\heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
gas_cell s msg 152=Word(table_address moved) /\truncate_row t stop moved /\instance_group t stop(below_owns prefix_base written)pair /\
(forall row,List.In row pair ->apart_from(instance_segments row)moved) /\
prep_links t bs pl rows n bo arr tx log builder msg fence first child.
Proof.
intros pair M Fr Ev(G & (C1 & C2) & L1 & L2)(v & V168)Key Ak KeyFacts Run.
destruct G as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tr & W & Gr & ND & Bnd).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Nab:table_address a<>table_address b).
{ rewrite map_app in ND;apply NoDup_app_remove_l in ND;cbn in ND;inversion ND as[|? ? Na _];intros E;apply Na;left;exact(eq_sym E). }
destruct(proj1 Gr a Ia)as(Ra & ApO).
pose proof(conj Ra(warm_link_instance s msg 152 hp a L1 Sa Ra))as TrA.
destruct(proj1 Gr b Ib)as(Rb & _).
pose proof(conj Rb(warm_link_instance s msg 160 hp b L2 Sb Rb))as TrB.
assert(Slot:gas_cell s child 168=Word(table_address a)).
{ unfold child_message_links,load_table in C1;unfold gas_cell in *;rewrite V168,Sa in C1;cbn in C1;subst v;exact V168. }
assert(Wb24:table_bytes a<=24)by(rewrite Wa;vm_compute;discriminate).
destruct(KeyFacts hp a H Sa Ra)as(Kh & ApK & Gp & PAp).
destruct(warm_address_pair_linked s t child a hp key written second pa pb ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Gp PAp Run)
as(stop & moved & Hs & Als & Sp & Ad & By & St & Tm & Gm & Pm & Xm & Keep & D & B).
destruct(warm_address_frames s t child a hp key ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Run)as(Hi & Gn).
assert(High:forall off,off=168 \/off=176 ->memory t(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros off Off;apply Hi;pose proof(proj1 Fr)as Lw;change(w2n heap_limit<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
rewrite frame_slot_offset by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);lia. }
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
assert(KeepB:forall b0 len x,88<=w2n b0 ->24<=len ->w2n b0+len<=w2n hp ->(forall c k,instance_segments a c k ->segment_apart b0 len c k) ->
contained_word b0 len x ->memory t x=memory s x).
{ intros b0 len x L0 L24 Lh Sep C;apply(Keep b0 len x L0 L24 Lh);[|exact C].
intros b' n0 c k(-> & ->)Sg;exact(Sep c k Sg). }
destruct(rt_member_replace s t bs pl rows n bo arr tx log builder msg fence first hp old fresh[a;b][]a moved stop Lay Gr(fun q m Q=>match Q with end)Ia
Hs Als Sp(Gn _(or_introl eq_refl))(Gn _(or_intror(or_introl eq_refl)))D B KeepB Ad By St(proj1 Tm)Xm)as(RMt & _).
destruct(Bnd fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(F88 & F24 & Fh).
assert(MsgKeep:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply(KeepB fence(w2n first-w2n fence));[exact F88|exact F24|exact Fh| |].
- intros c k Sg;exact(ApO fence(w2n first-w2n fence)c k(or_intror(conj eq_refl eq_refl))Sg).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
assert(TrBt:truncate_row t stop b).
{ apply(truncate_row_mono t hp stop b);[|exact(proj1 Sp)].
apply(truncate_row_segments s t hp b TrB D B).
intros c k x Sg Cx.
destruct(reusable_table_contents_segments s hp _ _ _ _(proj2(proj2(proj2 Rb)))(proj1 Rb)(proj1(proj2(proj2 Rb)))c k Sg)as(C88 & C24 & Ch).
apply(KeepB c k x C88 C24 Ch);[|exact Cx].
intros c' k' Sa';exact(proj2 Gr a b Ia Ib Nab c k c' k' Sg Sa'). }
exists hp,stop,moved;split;[exact H|split;[exact Hs|split;[exact Als|split;[exact Sp|split;[rewrite Ad;exact Sa|split;[exact Tm|split;[exact Gm|split;[exact Pm|]]]]]]]].
split;[exact RMt|split].
- unfold child_message_links,load_table in *;rewrite(High 168),(High 176),(MsgKeep 152),(MsgKeep 160)by auto;exact(conj C1 C2).
- split.
+ exists stop,moved;split;[unfold gas_cell;rewrite(MsgKeep 152)by auto;rewrite Ad;exact Sa|exact Tm].
+ exists stop,b;split;[unfold gas_cell;rewrite(MsgKeep 160)by auto;exact Sb|exact TrBt].
Qed.
End QUt.

Module Q6h.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL QdK.
Import Qvq QIA.
Import QbI QPq QdI QZw QnZ.
Import QcT Qds QY0 QGA Qep Q9n QadM QgZ.
Import Qaf5 Qagk Qagl.
Import words alignment.
Import Qadr QeS Qar QaX Qam QhT Qde QiJ Qcw Qng QOG QfI QkV Qva Qxw Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Import QRb QOl QaH.
Import Q1v QbI Qtw.
Import Qafg Qacy Qb2.
Import Parameters.
Import Qar Qjm QaX QaeB QgC Qbh QeE Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import QxY QlT QkB QAU QAp QDo Qei QcU Qeh Qke.
Import Qacy.
Import Qab5.

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qvq QVt QbI QcT.
Import QIA QkL.
Import Qagm Qaet Qb2 Qjz Qlz.
Import QagK Qadc.
Import QCc Qhz Qil.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).

 
Theorem registered_warm_insertion_cover {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
index_message_separation s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->truncate_row s h target /\
resident_table_query(table_address target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target))
(array_capacity(table_arrays_at target))(table_stride target)key(table_bytes target)) ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X /\index_message_separation t msg) /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(exists hp top target arrays,heap_ptr_at s hp /\reusable_instance_ready s hp target /\heap_ptr_at t top /\table_address target=dst /\
truncate_row t top(replace_arrays target arrays) /\(replace_arrays target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros(RunTables & Catalog) Index Bo To Fence Slot Strong M T K V Run.
destruct(runtime_warm_insertion_linked s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong T K V Run)as(Final & Frame & Moved).
split;[|exact(conj Frame Moved)].
set(extra:=fun (top:word 64) parts records zones=>(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg) /\
(forall b len,directory_read_piece t top dir parts records zones b len ->X b len)).
assert(After:packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs /\index_message_separation t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto))as Global.
refine(transport_packet_catalog_fields s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep ((Packet & Heat) & Cov).
destruct(warm_insertion_regions_ready s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds & warm & Bind & Unique & Gr).
set(ext:=warm_insertion_regions owns msg old fresh index)in *.
destruct RunTables as(h & os & fs & ws & H & A & Max & _);unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(warm_directory_insertion_linked s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl))) Bounds Slot (fun row I=>Strong hp row Hp(proj1(proj1 Gr row I))) M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep & ReadCells & ExD).
exists top,(external_regions parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r & [->|I] & Piece)]].
+ now left.
+ now left.
+ right;right;now left.
+ right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(registered_packet_after_growth s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(directory_read_piece_origin s t hp top dir parts(external_regions parts hp top)records zones Dir
(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(index_message_separation_from_rows t msg top index later _ _ BoundRows (fun r I=>proj1(proj1 NewGroup r I)) _).
+ now rewrite Global.
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+ intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h & ps & rs & zs & old & fresh & index & H & D & B & Tx & Group & Rdy & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heated & IX) & Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End Q6h.

Module QaVx.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
Import SourceSemantics Parameters.
Import Qacz QaNo QKD QcJ QbG Qcc Qap Qak Qai QaY.
Theorem initialized_registered_prior_account input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
apply(registered_prior_account block_lookup_tail s s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret
(path_mapped _ _ _ _ M Full)(reached_root _ _)Init Arg Slot Row);[|exact Run].
intros u v r W Inv E.
assert(K:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out u _ D Root(reached_trans _ _ _ _ _ _ At W)),
<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ W)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(account_witness_registered_tables input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib r
D (reached_trans _ _ _ _ _ _ Full W) K L F I U P Inv E ltac:(lia)).
Qed.
End QaVx.

Module QbHY.
Import Qas.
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
Import QBZ QbV Qby QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qbh Qbe Qan2 Qrx QG QQe QZ Qac Qab.
Import Qdh QkL Qep Qah QIl.
Local Abbreviation allocation:=(index_record_alloc false).
Import Q9n Qjm.
Import Qb3n QaBv QaFq.
Theorem account_allocation_separation {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->index_message_separation t msg.
Proof.
intros owns M Base Root Low Before Hi Align KB Init Stable Run.
destruct(registered_allocation_runtime initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Stable Run)as(Final & MsgWords & WarmWords).
destruct Init as((h & os & fs & ws & Ph & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & More) &
hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(none:=fun (_:word 64)(_:N)=>False).
assert(Away:apart_from(with_builder_buffer none buf)index)by(intros b k q n0 [[]|B];apply Scratch;exact B).
assert(Range:forall b k,with_builder_buffer none buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp)
by(intros b k [[]|(-> & ->)];unfold sourceBase in Low;lia).
destruct(index_allocation_updates_row_origin initial s t hp index buf rv none M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & _).
assert(R:forall r,List.In r ws ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(index_separation_after_relocation s t msg hp top index (replace_arrays index arrays) ws Stable H ltac:(lia) Name Ready _ New eq_refl Origin Warm _ R _).
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s)(path_code _ _ (proj1 M) _ _ Root)(proj2 fill_preserves_builder_index) _ _ Run);exact Name.
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(R r I)as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte (fun b k a=>WarmWords hp ws H Warm R r b k a I)).
Qed.
End QbHY.

Module Qbwu.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
Import SourceSemantics Parameters.
Import Qacz QaNo QKD QcJ QbG Qcc Qap Qak Qai QaY.
Import Qep Q1U QbDo QaFu QaWp QNN Qhy.
Theorem initialized_prior_account_separation input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
index_message_separation t msg.
Proof.
intros owns D start Root At Nib lo L F I U P Init Stable Low Hi Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- exact(index_separation_same_frame s t msg Eq Stable).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
pose proof(registered_read_mark_separation en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te (index_separation_same_frame s en msg Entry Stable) In Exec)as Se.
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
destruct(registered_account_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
exact(index_separation_same_frame last t msg Exit(account_witness_index_separation input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P
(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf) Low Hi (index_separation_same_frame fin before msg Next Se) RunW ltac:(lia))).
Qed.
End Qbwu.

Module QbHZ.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
Import SourceSemantics Parameters.
Import Qacz QaNo QKD QcJ QbG Qcc Qap Qak Qai QaY.
Import Qep Q1U QbDo QaFu QaWp QNN Qhy.
Import QbzK QbDp QQe.
Theorem initialized_prior_account_fields input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
scan_table_descriptor_words s t tx /\forall b len a,owns b len ->contained_word b len a ->lo<=w2n a ->memory t a=memory s a.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[split|].
+ exact(f_equal(fun z=>gas_cell z tx 16)Eq).
+ intros q Sq off O;exact(f_equal(fun z=>gas_cell z q off)Eq).
+ intros b len a Own Cell Lo;exact(f_equal(fun z=>memory z a)Eq).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
destruct(registered_read_mark_fields en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te In Exec)as((Aw & Fields) & MarkW).
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
destruct(registered_account_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
destruct(account_witness_scan_fields input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P
(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf) RunW ltac:(lia))as((Bw & Later) & WitW).
assert(Bf:gas_cell before tx 16=gas_cell fin tx 16)by(exact(f_equal(fun z=>gas_cell z tx 16)Next)).
split;[split|].
+ change(gas_cell(state_frame t)tx 16=gas_cell(state_frame s)tx 16);rewrite Exit,<-Entry;exact(eq_trans Bw(eq_trans Bf Aw)).
+ intros q Sq off O;change(gas_cell(state_frame t)q off=gas_cell(state_frame s)q off);rewrite Exit,<-Entry.
assert(Se:gas_cell en tx 16=Word q)by(change(gas_cell(state_frame en)tx 16=Word q);rewrite Entry;exact Sq).
exact(eq_trans(Later q(eq_trans Bf(eq_trans Aw Se))off O)(eq_trans(f_equal(fun z=>gas_cell z q off)Next)(Fields q Se off O))).
+ intros b len a Own Cell Lo;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(eq_trans(WitW b len a Own Cell Lo)(eq_trans(f_equal(fun z=>memory z a)Next)(MarkW b len a Own Cell))).
Qed.
End QbHZ.

Module Qb3M.
Import Qas.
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
Import QBZ Qby QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qbh Qbe Qan2 Qrx QG QQe QZ Qac Qab.
Import QayB QaJ QaS.
Import QbL QbV.
Theorem account_allocation_keeps_block_index {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:

mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(index_record_alloc false)s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(index_record_alloc false,s)=(Some(panSem.Return rv),t) ->
forall h r,heap_ptr_at t h ->instance_ready t h r ->gas_cell t bs 72=Word(table_address r) ->exists hp,heap_ptr_at s hp /\instance_ready s hp r /\gas_cell s bs 72=Word(table_address r).
Proof.
intros M Base Root Low Before Hi Align KB (Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest) Run.
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & _).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>builder_protected_segments bs tx(old++fresh)b k \/(b=n2w 88 /\k=prefix)).
assert(IdxEnd:w2n(table_address index)+88<=w2n hp)by(exact(proj2(instance_span s hp index _ _ Ready (or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,with_builder_buffer pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L & W & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:apart_from(with_builder_buffer pinned buf)index)by(intros b k q m [[A|(-> & ->)]|A] Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(instance_span s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(index_allocation_updates_row_origin initial s t hp index buf rv pinned M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & _ & _ & _ & _ & _ & _ & Words).
intros h r P R Slot.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Bl Member)as(xs & q & ys & Eq & Bind & _).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InQ(or_introl Q))as Rq;pose proof(proj2 Bind)as S;change(gas_cell s bs 72=Word(table_address q))in S.
assert(Cell:gas_cell t bs 72=gas_cell s bs 72).
{ unfold gas_cell;apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);unfold sourceBase in Low;lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);left;lia]. }
assert(Id:table_address r=table_address q)by congruence.
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
assert(Pin:pinned(table_address q)88)by(left;right;right;exists q;auto).
destruct(Range _ _ (or_introl Pin))as(_ & _ & End).
assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(Kp:forall off,List.In off [0;8;32;40;48;80] ->gas_cell t(table_address q)off=gas_cell s(table_address q)off).
{ intros off O;unfold gas_cell;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in O;lia).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q InQ) _ _ _ _ Own Seg);[right|left];lia. }
assert(D:read_table_instance t(table_address q)=read_table_instance s(table_address q))by(unfold read_table_instance,read_table_word;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:r=q)by(rewrite <-(read_reusable_instance t h r(fresh_instance_is_reusable t h r R)),Id,D;exact(read_reusable_instance s hp q(fresh_instance_is_reusable s hp q Rq))).
subst r;exists hp;auto.
Qed.
End Qb3M.

Module QbRx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q12 Qas Qaw QaH Qbh Qaks Qcs Qfd Qarg QkB Qam Qar QaS Qa2 Qbj QbL Qad QY QaX QZ QaJ QU Qbn Qi4 Qbe Qbw QaG.
Import lemmas.
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import Qatv QakZ QauV Qaun QlN Qnt QlV Qds.

Import QZh Qan2 Qa0m Qa76 Qrx Qep QdE QaFq QaG QaLY Qt3 Qas QZ QbV Qcw QaxI Qse Qby QaEn Qhz Qui.
Local Abbreviation allocation:=(index_record_alloc false).
Theorem account_index_allocation_storage {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop) out:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b len,instance_segments ix b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership X s dir out) ->
index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership Y t dir out) /\
exists top ix,heap_ptr_at t top /\instance_ready t top ix /\(forall b len,instance_segments ix b len ->Y b len) /\FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)).
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Run.
pose proof(registered_account_index_allocation initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB (registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init) Stable Run)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
set(keep:=storage_index_private_reads s hp dir registry R ks ns ord half parts records zones).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & Hp & Al & Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap & os & fs & ws & P & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(heap=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs & Tx & Cell & Buf & Key).
assert(Bounds:forall b n0,with_builder_buffer keep buf b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros b n0 [Phys|(-> & ->)];[exact(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b n0 Phys)|unfold sourceBase in Low;lia]. }
assert(Apart:apart_from(with_builder_buffer keep buf)ix).
{ intros b n0 c k [Phys|BufReg] Piece;[|exact(Scratch _ _ _ _ BufReg Piece)].
exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir (Cov hp ix H Name Ready c k Piece)(SI c k Piece) b n0 Phys). }
destruct(index_allocation_updates_row_origin initial s t hp ix buf rv keep M Base Root H Al ltac:(lia) Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Hit & A & Grow & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run)).
split.
- refine(register_storage_after_physical_growth X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Ms AT (ex_intro _ top(conj Hit(conj A Grow))) _ Dom Byte Names Final (fun top T=>read_mark_regions_extend s t hp top X H T)).
intros b len a Phys Cell0;apply(Words b len a Phys Cell0).
pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb Buf b len Phys)as Away.
unfold contained_word,segment_apart in *;lia.
- exists top,(replace_arrays ix arrays);refine(conj Hit(conj New(conj _ _)));[|rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index) _ _ Run);exact Name].
exact(read_mark_relocated_segments s t hp top X ix (replace_arrays ix arrays) H Hit New eq_refl Origin(Cov hp ix H Name Ready)).
Qed.
End QbRx.

Module Qb3N.
Import Qas.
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
Import QBZ QbV Qby QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qbh Qbe Qan2 Qrx QG QQe QZ Qac Qab.
Import Qdh QkL Qep Qah QIl.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qah.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qah.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qcyk.
Import Qye QalL.
Theorem account_allocation_lookup_coverage {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
forall X,covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns X.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run X Cov.
destruct(registered_allocation_runtime_with_words initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)as(Words & _).
pose proof(proj1 Tables)as R;pose proof R as(hp & os & fs & ws & H & Rest).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_coverage_return s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros os0 fs0 ws0;exact(Words hp os0 fs0 ws0 H).
Qed.
End Qb3N.

Module QcbR.
Import Qtp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q12 Qas Qaw QaH Qbh Qaks Qcs Qfd Qarg QkB Qam Qar QaS Qa2 Qbj QbL Qad QY QaX QZ QaJ QU Qbn Qi4 Qbe Qbw QaG.
Import lemmas.
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import Qatv QakZ QauV Qaun QlN Qnt QlV Qds.

Import QZh Qan2 Qa0m Qa76 Qrx Qep QdE QaFq QaG QaLY Qt3 Qas QZ QbV Qcw QaxI Qse Qby QaEn Qhz Qui.
Local Abbreviation allocation:=(index_record_alloc false).
Import QbRx QFL Qu7 Qa9B QbsL QbE QasS QhT.
Import QxV.
Theorem account_allocation_indexed_scan {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b len,instance_segments ix b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
index_message_separation s msg ->named_storage_index_span s dir buf ->named_builder_indices_apart s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
storage_index_origin s t /\ named_storage_index_span t dir buf /\named_builder_indices_apart t /\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(account_index_allocation_storage initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(registered_account_index_allocation initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB (registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init) Stable Run)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
set(keep:=fun b len=>storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len \/ instance_segments item b len \/ (b=tx /\len=72)).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & Hp & Al & Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap & os & fs & ws & P & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(heap=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs & Tx & Cell & Buf & Key).
assert(Bounds:forall b n0,with_builder_buffer keep buf b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros b n0 [[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0 & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:apart_from(with_builder_buffer keep buf)ix).
{ intros b n0 c k [[Phys|[Seg|TxSeg]]|BufReg] Piece;[|exact(builder_indices_apart_sym _ _ (Pairs hp ix item H Name Named Ready Ready60) b n0 c k Seg Piece)|exact(IXapart _ _ _ _ (or_intror(or_introl TxSeg)) Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir (Cov hp ix H Name Ready c k Piece)(SI c k Piece) b n0 Phys). }
destruct(index_allocation_updates_row_origin initial s t hp ix buf rv keep M Base Root H Al ltac:(lia) Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Hit & A & Grow & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run)).
assert(NamedT:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Ret:instance_ready t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0 & Wi & Wide & Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item)_ Live (proj1 Grow) Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg)) C);specialize(Slab b len Seg);unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row s t hp top item H Named Ready60 NamedT Ret)|split;[exact(named_storage_index_span_from_instance t dir buf top item NamedT Ret (Span hp item H Named Ready60))|split]]].
- refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir Ms Dom Byte Hit (proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a (or_introl Phys) C).
pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold contained_word,segment_apart in *;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(reusable_address_unique t h top st item(fresh_instance_is_reusable t h st Rs)(fresh_instance_is_reusable t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=replace_arrays ix arrays).
{ apply(reusable_address_unique t h top ac _ (fresh_instance_is_reusable t h ac Ra)(fresh_instance_is_reusable t top _ New)).
assert(NamedA:FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)))by(rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index) _ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(builder_indices_apart_relocate s t hp top ix item _ Ready60 New eq_refl Origin (Pairs hp ix item H Name Named Ready Ready60)).
- unfold load_table;rewrite(Words tx 72 _ (or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End QcbR.

Module Qbc4.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
Import SourceSemantics Parameters.
Import Qacz QaNo QKD QcJ QbG Qcc Qap Qak Qai QaY.
Import QaVx QFI Qrx.
Import alignment.
Import Qa0m QbHY Qav.
Import QrB Qa76 QbHZ.
Import QU8 Qb3M QbV QbL QUA QbRx Qhz Qui QZh Qbwu Qep Q1U.
Import Qavv Qb3N Qye.
Import Qay1 QFL Qu7 QaAJ QaFv QHx Qtp QbE QcbR.
Theorem initialized_account_miss_indexed_scan input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
named_storage_index_span s dir buf ->scan_index_separation s bs ->evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->storage_index_origin s t /\named_storage_index_span t dir buf /\scan_index_separation t bs /\load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\account_index_tables_covered t bs Y /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(initialized_prior_account_indexed_scan input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (named_storage_span_frame s g dir buf En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).
assert(IndexA:forall h r,heap_ptr_at a h ->FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address r)) ->instance_ready a h r ->forall b len,instance_segments r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(builder_index_origin_trans s g a (builder_index_origin_frame s g En)(builder_index_origin_trans g m a Origin(builder_index_origin_frame m a After)) h r P0 R0 N0)as(h0 & H0 & Ready0 & Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(initialized_prior_account_separation input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P (registered_scan_with_tables g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (index_separation_same_frame s g msg En Stable) Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(indexed_storage_ownership_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(scan_index_separation_frame m a bs After SepM)as SepA.
destruct(account_allocation_indexed_scan start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Ext _ _ Buf) IndexA RegA (index_separation_same_frame m a msg After Sep)(named_storage_span_frame m a dir buf After SpanM)(proj1 SepA) Alloc)as(DoneI & OriginS & SpanZ & PairZ & WZ).
destruct(account_index_allocation_storage start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Ext _ _ Buf) IndexA (forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (index_separation_same_frame m a msg After Sep) Alloc)as(Done & top & ix & Ptr & IxR & NewCover & IxName).
assert(SepZ:scan_index_separation z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(block_pointer_from_runtime z bs tx msg fence first owns (proj1 DoneI))as(tab & Cell).
change(table_address r=theWord(gas_cell z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0 & H0 & Ready0 & B0).
destruct(OriginS h st P0 N0 Rs)as(h1 & H1 & St & SR).
unfold heap_ptr_at in H0,H1;rewrite H0 in H1;injection H1 as <-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(table_address r=theWord(gas_cell a bs 72));now rewrite B0. }
split;[exact(storage_index_origin_trans s g _ (storage_index_origin_frame s g En) (storage_index_origin_trans g m _ OriginM (storage_index_origin_trans m a _ (storage_index_origin_frame m a After) (storage_index_origin_trans a z _ OriginS (storage_index_origin_frame z t Exit)))))|].
split;[exact(named_storage_span_frame z t dir buf Exit SpanZ)|split;[exact(scan_index_separation_frame z t bs Exit SepZ)|split]].
{ change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-En;change(load_table(memory z)tx 40=load_table(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40) After). }
exists(read_mark_regions a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(lookup_coverage_same_frame m a bs tx msg owns Y After (Track(lookup_coverage_same_frame s g bs tx msg owns X En Cs)))as Ca.
pose proof(account_allocation_lookup_coverage start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_tables_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After (registered_scan_with_tables m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (index_separation_same_frame m a msg After Sep) Alloc Y Ca)as Cz.
apply(lookup_coverage_same_frame z t bs tx msg owns _ Exit).
exact(lookup_coverage_ext z bs tx msg owns Y(read_mark_regions a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(indexed_storage_ownership_frame z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(account_index_covered_frame z t bs _ Exit);intros hp r H R [Field|Name] b0 len Piece.
- destruct(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_tables_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After (registered_scan_with_tables m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) Alloc hp r H R Field)as(h0 & P0 & R0 & Field0).
left;exact(block_index_covered_frame m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(reusable_address_unique z hp top r ix(fresh_instance_is_reusable z hp r R)(fresh_instance_is_reusable z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
End Qbc4.

Module QYn.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
Import SourceSemantics Parameters.
Import Qacz QaNo QKD QcJ QbG Qcc Qap Qak Qai QaY.
Import QaVx QFI Qrx.
Import alignment.
Import Qa0m QbHY Qav.
Import QrB Qa76 QbHZ.
Import QU8 Qb3M QbV QbL QUA QbRx Qhz Qui QZh Qbwu Qep Q1U.
Import Qavv Qb3N Qye.
Import Qay1 QFL Qu7 QaAJ QaFv QHx Qtp QbE QcbR.
Import Qjm Qbc4 Qh1 Qcf QbR Qcv Qax Qf2 QgR Qhy QkB Qe4 Qfk Qan2 QdE.

 
Lemma reusable_ready_frame {F}(s t:state 64 F)hp r:state_frame t=state_frame s ->reusable_instance_ready s hp r ->reusable_instance_ready t hp r.
Proof.
intros E(L & W & Wide & Content).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs(state_frame s));now rewrite E).
assert(Be:be t=be s)by(change(be(state_frame t)=be(state_frame s));now rewrite E).
assert(Mem:memory t=memory s)by(change(memory(state_frame t)=memory(state_frame s));now rewrite E).
split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.

Theorem account_miss_keeps input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix (K:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
named_storage_index_span s dir buf ->scan_index_separation s bs ->(forall h b len,heap_ptr_at s h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) ->
(forall b len,K b len ->segment_apart b len buf 64) ->
(forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->apart_from K r) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r) ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->owns_kept K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(initialized_prior_account_indexed_scan input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (named_storage_span_frame s g dir buf En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).

pose proof(proj1 Init)as(hs & os & fs & ws & Hs & Als & Ms & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & Wl & Gr & ND & OB).
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:gas_cell s bs 72=Word(table_address q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:heap_ptr_at g hs)by(change(heap_ptr_at(state_frame g)hs);rewrite En;exact Hs).
assert(Cg:code g=guest_table)by(change(code(state_frame g)=guest_table);rewrite En;exact C).
destruct(returning_marked_heap_floor(builder_read_body false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm & Hm & HmB).
assert(KeepM:owns_kept K s m).
{ destruct(block_lookup_frame_reached_read block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2 & fin2 & before & last2 & rv2 & Mk & Entry2 & In2 & Exec2 & Next2 & _ & Visit2 & RunW & Exit2)].
- intros b len c Kb Cc;change(memory(state_frame m)c=memory s c);rewrite Fm;change(memory(state_frame g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=guest_table)by(change(code(state_frame en2)=guest_table);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(state_frame g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:leaf_table_slot en2 bs 72(table_address q))by(change(leaf_table_slot(state_frame en2)bs 72(table_address q));rewrite Entry2;change(leaf_table_slot(state_frame g)bs 72(table_address q));rewrite En;exact Slot72).
destruct(returning_block_mark en2 fin2 bs(table_address q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3 & fin3 & v3 & key3 & Entry3 & Exit3 & _ & T3 & K3 & V3 & Body3).
assert(R3:reusable_instance_ready en3 hs q)by(exact(reusable_ready_frame en2 en3 hs q Entry3(reusable_ready_frame g en2 hs q Entry2(reusable_ready_frame s g hs q En Rq)))).
assert(H3:heap_ptr_at en3 hs)by(change(heap_ptr_at(state_frame en3)hs);rewrite Entry3;change(heap_ptr_at(state_frame en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(state_frame en3));rewrite Entry3;change(mapped(state_frame en2));rewrite Entry2;change(mapped(state_frame g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->contained_word b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _).
exact(reusable_set_segment en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(apart_as_segments K q)Kq b len Kb)Cc). }
assert(He2:heap_ptr_at en2 hs)by(change(heap_ptr_at(state_frame en2)hs);rewrite Entry2;exact Hg).
destruct(returning_marked_heap_floor(function_body guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb & Hf2 & HbB).
assert(Hb:heap_ptr_at before hb)by(change(heap_ptr_at(state_frame before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=guest_table)by(exact(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached QG.entry_call start after_block_read before)by(exact(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ G Visit2))),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit2)as TimeW;change(evaluate(builder_read_body false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->contained_word b len c ->memory last2 c=memory before c).
{ intros b len c Kb (C1 & C2);destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & B4).
assert(Lo1:w2n nib+64<=w2n c /\w2n sponge_frontier<=w2n c)by(unfold lo in B4;lia).
apply(witness_word_kept before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(state_frame m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(state_frame before)c=memory s c);rewrite Next2;change(memory(state_frame fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(state_frame en3)c=memory s c);rewrite Entry3;change(memory(state_frame en2)c=memory s c);rewrite Entry2;change(memory(state_frame g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM & hp2 & parts & records & zones & old & fresh & ai & Ptr & Dir & B & T & G2 & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & _).
assert(hp2=hm)by(unfold heap_ptr_at in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' & _ & _ & _ & Hm' & AlM & _).
assert(hm'=hm)by(unfold heap_ptr_at in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:builder_index_origin s m)by(exact(builder_index_origin_trans s g m(builder_index_origin_frame s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0 & H0 & R0 & N0).
assert(h0=hs)by(unfold heap_ptr_at in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:heap_ptr_at a hm)by(change(heap_ptr_at(state_frame a)hm);rewrite After;exact Hm).
assert(RA:instance_ready a hm ai)by(change(instance_ready(state_frame a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address ai)))by(change(FLOOKUP(globals(state_frame a))(builder_index_name false)=Some(ValWord(table_address ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,with_builder_buffer K buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hm).
{ intros b len [Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _);lia|unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;lia]. }
destruct(index_allocation_updates_row_origin start a z hm ai buf ret K M(declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top & arrays & _ & _ & _ & _ & _ & _ & KeepZ).
intros b len c Kb Cc.
change(memory(state_frame t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold segment_apart in Sa;lia].
change(memory(state_frame a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
End QYn.

Module Q6U.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Quf Qyi Qcr Qar Qbj QaX Qam Qhx QU QaA Qae Qad QxD QY QQ QJ QGR Qb2 Qbw Qa4 Qpy QOD Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGR QRw QkB Qb2 Qar Qam QjZ QaA Qgf QY QU QZ Qtk.
Import Qhw Qh6 Qd4.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import words.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY QU Qat Qaj QdU Qdc.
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
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn QbN.
Import Qeh.
Import QbE Qlz Qb2 QvA Qa2 Qaw QaH Qad QZ Q1Y.
Import Q5v Qh6 QPj Qvk Qbh Qam.
Import Qgh Qaq.
Import Q83 QbL Qc5 Qef Qku.
Import Qagj Qyi QoK.
Import asm.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import QJ Qan QU Quy Qae Qat Qa1 Qhl QcS Qbp QlH QdS Qod Qdy Qcj Qjj.

Import QbT QlM QeJ QdG Qap.
Import QeK QhH QkR QjB Qaj QhG Qbl.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qjq Qax Qbi QB2 QN Qa6 Qbv.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg.
Import QxU Qac.
Import QbU Qbd.
Import QaQ QbL.
Import QEM.
Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke.
Import QGo Qy5.
Import QGX.
Import Qa2 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ.

Import QHv QEe QCl.
Import QAZ QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QHf Qv6.
Import Qr7 Q8m QHw Qar Qad Qdh Qrt QtD QnR QiL QaE.

Import Qco.
Import Qam QaH Qeh Qjm.
Import Qbk.
Import Qbh Qbe QaD Qbn Qaw QY QZ.
Import QoK Qd4 Qb2 Qhw Qc5 QbE Qaq.
Import ffi.
Import QbP Qci Qdk QlG Qtx QbX Qba Qb9 Qax Qabb Qaax Q7T Q0j QQO Qap Qcj Qdf Qck QcK Qcd QaO QcM QbT QaL Qat QSQ Qdz QaB QrF Ql9 QaZ QbQ Qbw Qe8 Qa5 QcD Qch Qao QhZ Qn8 QagU QzL Qh0 Q7b.
Import Qhx Qau Qg7 Qcg QafY QoK.
Import Q0U Q9W QNn Qahg Qdh Qd4.
Import Qyi Quz.
Import Qas.
Import QuJ Qbj QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QcO Qnm.
Import QgF Qd9 QiI Qby.
Import QZv QA7 QdK.

Import QPq QdI QZw QnZ.
Import Qds QY0 QGA Qep Q9n QadM QgZ.
Import Qaf5 Qagk Qagl.
Import Qadr QeS QhT Qde QiJ Qcw Qng QOG QfI QkV Qva Qxw Qah Qaf Qab.
Import QRb QOl.
Import Q1v Qtw.
Import Qafg.
Import Qar Qjm QaX QaeB QgC Qbh QeE Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import QxY QlT QkB QAU QAp QDo Qei QcU Qeh Qke.
Import Qacy.
Import Qab5.

Import QqW QaQ QaH Qaw Qu6 QRu QbV Qbn.
Import Qvq QVt QbI QcT.
Import QIA QkL.
Import Qagm Qaet Qb2 Qjz Qlz.
Import QagK Qadc.
Import QCc Qhz Qil.
Import QUt Q6h QRw QbL.
Import QkK QYn.
Import pan_commonProps.
Import Qaz QbX Qd1 Qap.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj QjS Qhh Qds QiB QdE QbU Qk1 QiI Qd3.
Import Qr2.
Import QaJ Qia QuG Qi4 QFi Qaa Qaf QaD QaG Qbw.
Import Qby QhT Qde Qcw QjV Qdq.
Import Qaw QY QT QU Qb4 QZ QaE Qfx QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.
Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QdI QnZ QIl Qdh Qjm.
Import Qbn.
Import Qye.

Import QCc Qhz.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).

 



 
Theorem warm_address_scan_cover {F}(s t:state 64 F)(X:word 64->N->Prop) child r hp a ret bs pl rows n bo arr tx log buf cell dir floor packet(endp:word 64)msg fence first owns:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 168=Word(table_address r) ->
has_word s(strlit "addr")a ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->apart_from(fun b len=>b=a /\len=24)r ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X ->index_message_separation s msg ->
covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b n0,instance_segments ix b n0 ->X b n0) ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
exists z:state 64 F,mapped z /\memory_globals t=memory_globals z /\memaddrs t=memaddrs z /\be t=be z /\
(read_covered_scan z bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X /\index_message_separation z msg) /\
(forall b len a0,owns b len ->contained_word b len a0 ->memory z a0=memory s a0) /\
(exists h0 top target arrays,heap_ptr_at s h0 /\reusable_instance_ready s h0 target /\heap_ptr_at z top /\table_address target=table_address r /\
truncate_row z top(replace_arrays target arrays) /\(replace_arrays target arrays=target \/w2n h0<=w2n(array_keys arrays))).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run S152 Scan Ix Cov IxCov Bo To Fo.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
cbn[eval lookup_kvar]in Ek;unfold has_word in Ha;rewrite Ha in Ek;injection Ek as <-.
assert(Etr:tab=table_address r).
{ pose proof(load_glob_w s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.
assert(Tr2:truncate_row e2 hp r)by exact(truncate_row_data s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:heap_ptr_at e2 hp)by exact H.
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
assert(Strong:forall h target,heap_ptr_at e2 h ->reusable_instance_ready e2 h target ->table_address target=table_address r ->
truncate_row e2 h target /\resident_table_query(table_address target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))
(array_order(table_arrays_at target))(array_capacity(table_arrays_at target))(table_stride target)a(table_bytes target)).
{ intros h target Hh Rt0 Ad.
assert(Eh:h=hp)by(unfold heap_ptr_at in Hh,H2;rewrite H2 in Hh;injection Hh as ->;reflexivity);subst h.
assert(Et:target=r)by exact(eq_sym(reusable_address_unique e2 hp hp r target(proj1 Tr2)Rt0(eq_sym Ad)));subst target.
split;[exact Tr2|exact(allocated_region_supplies_resident_query hp r a 3 Aa ltac:(cbn;lia)ltac:(cbn;lia)Ap)]. }
destruct(registered_scan_same_data s e2 bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns M eq_refl eq_refl eq_refl eq_refl Fo
(conj(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns _ Scan)Ix))as(_ & Ix2).
pose proof(registered_scan_keeps_read_cover s e2 bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first hp hp owns X M Scan H H2 Al(conj(N.le_refl _)Lim)Cov IxCov
(fun k _=>eq_refl)eq_refl eq_refl(fun b0 n0 a0 _ _=>eq_refl))as Scan2.
destruct(registered_warm_insertion_cover e2 z X bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first(table_address r)a vw v owns
Scan2 Ix2 Bo To Fo S152 Strong Me2 Ht Hk Hv Body)as(ScIx & Frame & Moved).
exists z;split;[exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M))(eq_trans Dz(proj2 M)))|].
split;[unfold memory_globals;rewrite Mt,Gt;reflexivity|split;[exact(eq_trans Dmt(eq_sym Dz))|split;[exact(eq_trans Bmt(eq_sym Bz))|]]].
split;[exact ScIx|split;[exact Frame|]].
destruct Moved as(h0 & top & target & arrays & Hh0 & Rd0 & Ht0 & At0 & Tt0 & Or0).
exists h0,top,target,arrays;split;[exact Hh0|split;[exact(reusable_ready_frame e2 s h0 target eq_refl Rd0)|split;[exact Ht0|split;[exact At0|split;[exact Tt0|exact Or0]]]]].
Qed.
End Q6U.

Module QabO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Quf Qyi Qcr Qar Qbj QaX Qam Qhx QU QaA Qae Qad QxD QY QQ QJ QGR Qb2 Qbw Qa4 Qpy QOD Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGR QRw QkB Qb2 Qar Qam QjZ QaA Qgf QY QU QZ Qtk.
Import Qhw Qh6 Qd4.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import words.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY QU Qat Qaj QdU Qdc.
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
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn QbN.
Import Qeh.
Import QbE Qlz Qb2 QvA Qa2 Qaw QaH Qad QZ Q1Y.
Import Q5v Qh6 QPj Qvk Qbh Qam.
Import Qgh Qaq.
Import Q83 QbL Qc5 Qef Qku.
Import Qagj Qyi QoK.
Import asm.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import QJ Qan QU Quy Qae Qat Qa1 Qhl QcS Qbp QlH QdS Qod Qdy Qcj Qjj.

Import QbT QlM QeJ QdG Qap.
Import QeK QhH QkR QjB Qaj QhG Qbl.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qjq Qax Qbi QB2 QN Qa6 Qbv.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg.
Import QxU Qac.
Import QbU Qbd.
Import QaQ QbL.
Import QEM.
Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke.
Import QGo Qy5.
Import QGX.
Import Qa2 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ.

Import QHv QEe QCl.
Import QAZ QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QHf Qv6.
Import Qr7 Q8m QHw Qar Qad Qdh Qrt QtD QnR QiL QaE.

Import Qco.
Import Qam QaH Qeh Qjm.
Import Qbk.
Import Qbh Qbe QaD Qbn Qaw QY QZ.
Import QoK Qd4 Qb2 Qhw Qc5 QbE Qaq.
Import ffi.
Import QbP Qci Qdk QlG Qtx QbX Qba Qb9 Qax Qabb Qaax Q7T Q0j QQO Qap Qcj Qdf Qck QcK Qcd QaO QcM QbT QaL Qat QSQ Qdz QaB QrF Ql9 QaZ QbQ Qbw Qe8 Qa5 QcD Qch Qao QhZ Qn8 QagU QzL Qh0 Q7b.
Import Qhx Qau Qg7 Qcg QafY QoK.
Import Q0U Q9W QNn Qahg Qdh Qd4.
Import Qyi Quz.
Import Qas.
Import QuJ Qbj QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QcO Qnm.
Import QgF Qd9 QiI Qby.
Import QZv QA7 QdK.

Import QPq QdI QZw QnZ.
Import Qds QY0 QGA Qep Q9n QadM QgZ.
Import Qaf5 Qagk Qagl.
Import Qadr QeS QhT Qde QiJ Qcw Qng QOG QfI QkV Qva Qxw Qah Qaf Qab.
Import QRb QOl.
Import Q1v Qtw.
Import Qafg.
Import Qar Qjm QaX QaeB QgC Qbh QeE Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import QxY QlT QkB QAU QAp QDo Qei QcU Qeh Qke.
Import Qacy.
Import Qab5.

Import QqW QaQ QaH Qaw Qu6 QRu QbV Qbn.
Import Qvq QVt QbI QcT.
Import QIA QkL.
Import Qagm Qaet Qb2 Qjz Qlz.
Import QagK Qadc.
Import QCc Qhz Qil.
Import QUt Q6h QRw QbL.
Import QkK QYn.
Import pan_commonProps.
Import Qaz QbX Qd1 Qap.
Import QbN Qas Qd9 QgF QjS Qhh QiB QdE QbU Qk1 QiI Qd3.
Import Qr2.
Import Qia QuG Qi4 QFi Qaa Qaf.
Import Qby QhT Qde QjV Qdq.
Import Qaw QT Qb4 QaE Qfx QQ Qab Qg2 Qac Qhr QN.

Import Qil.
Import Qu6 QGA QfI Qtj.
Import Qjm.
Import Qbn.



Import QkL.
Import Qadt Q1b Q5g QdI Qui Qcw QaH Qbh QaJ QaQ Qbw QaS Qa2 Qbe QbL Qad QaG Qam Qeh QaD Qdt QY QU Qae Qt3 QkV Qv4.
Import QXf QnZ QdK QiJ Qds QbV Qbd Qye Qdh.
Import QIl Qcr Qb8 Qa3 Qdn.
Import Qaj QJ6 QZ Qbj.
Import Qhz Qep Qabu.
Import Q9q QahI Qaem QVX QQc Qack Quf Q52 QxD Qan Qa7 QFF QqC Qa4 QaW Qm2 Qi8 Qkv Qbo QbI QagW QG Qah ProtectedGlobal Qbi Qao Qg9 Qhx QRK Qcg QJ QaX Qat Qar Qabe.
Import Q6U QNE QCc.
Open Scope N_scope.

 
Lemma read_covered_scan_mono {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.

Import Qb8 Qa3 QbL Qbh QJ6.
 
Lemma lookup_cover_after_warm {F}(s z:state 64 F)(bs tx msg fence first:word 64)(owns X:word 64->N->Prop)(hp:word 64)old fresh warm target moved(top:word 64):
heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->covers_runtime_lookup s bs tx msg owns X ->
w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first<=w2n hp ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len a,owns b len ->contained_word b len a ->memory z a=memory s a) ->
List.In target((old++fresh)++warm) ->heap_ptr_at z top ->reusable_instance_ready z top moved ->table_address moved=table_address target ->
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)target ->
contained_word base bytes cell ->memory z cell=memory s cell) ->
covers_runtime_lookup z bs tx msg owns(fun b len=>X b len \/instance_segments moved b len).
Proof.
intros Hp B T W G Cover Bsh Txh FM MF Fh Ob Ot Of Frame It Ht Rm Am Keep.
pose proof(w2n_lt hp)as HL.
apply(lookup_coverage_row_changes s z bs tx msg owns hp old fresh warm X _ Hp B T W G Cover(fun b len P=>or_introl P)).
- intros spec I.
assert(Off:record_offset spec+8<=80)by(apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]).
unfold gas_cell;apply(Frame bs 80 _ Ob);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- intros spec I.
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity ||(vm_compute;discriminate)).
unfold gas_cell;apply(Frame tx 72 _ Ot);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- intros spec[<-|[<-|[]]];unfold gas_cell;apply(Frame fence(w2n first-w2n fence)_ Of);unfold contained_word;
change(record_offset _)with 152 || change(record_offset _)with 160;rewrite frame_slot_offset by lia;lia.
- intros r q top' Ir Ht' Rq Aq.
destruct(classic(table_address r=table_address target))as[E|NE].
+ right;assert(Eq:q=moved).
{ unfold heap_ptr_at in Ht,Ht';rewrite Ht in Ht';injection Ht' as <-.
exact(reusable_address_unique z top top q moved Rq Rm(eq_trans Aq(eq_trans E(eq_sym Am)))). }
subst q;intros b len S;right;exact S.
+ left;destruct(proj1 G r Ir)as((Base & Wd & Wide & Rep) & _).
apply(unchanged_row_header_identity s z hp top' r q(conj Base(conj Wd(conj Wide Rep)))Rq Aq).
intros a C;destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide(table_address r)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
apply(Keep(table_address r)88 a H88 ltac:(lia)Hh);[|exact C].
intros b' n' c k(-> & ->)Sg.
exact(proj2 G target r It Ir(fun E=>NE(eq_sym E))(table_address r)88 c k(or_introl(conj eq_refl eq_refl))Sg).
Qed.

Import QbV.
 
Lemma builder_cover_after_warm {F}(s z:state 64 F)(hp top:word 64)ix0 moved(X:word 64->N->Prop):
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix0)) ->instance_ready s hp ix0 ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
FLOOKUP(globals z)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
unchanged_index_header s z(table_address ix0) ->heap_ptr_at z top ->
forall ix,FLOOKUP(globals z)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready z top ix ->
forall b n,instance_segments ix b n ->X b n \/instance_segments moved b n.
Proof.
intros H G0 R0 IxCov Gz Hd Ht ix Gix Rix b n Sg.
rewrite Gz,G0 in Gix;injection Gix as Ea.
assert(E:ix=ix0)by exact(unchanged_row_header_identity s z hp top ix0 ix(fresh_instance_is_reusable s hp ix0 R0)(fresh_instance_is_reusable z top ix Rix)(eq_sym Ea)Hd).
subst ix;left;exact(IxCov ix0 G0 R0 b n Sg).
Qed.

Import Qcr Qar.
 
End QabO.

Module QazD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Quf Qyi Qcr Qar Qbj QaX Qam Qhx QU QaA Qae Qad QxD QY QQ QJ QGR Qgf Qb2 Qbw Qa4 Qpy QOD Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QkB Qg4 QaH Qtk Qag Qac QjZ QN QJ Qjm Qeh Qaf.
Import QqC Qaaj QanR.
Import alist.
Definition query_setter_layout {F}(en:state 64 F) written second:=
forall hp a b,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)
[auth_row written a;auth_row second b] ->
exists dest,has_word en(strlit "t")(table_address dest) /\ reusable_instance_ready en hp dest /\
forall row,List.In row [auth_row written a;auth_row second b] ->apart_from(instance_segments row)dest.

Theorem setter_fixed_peers {F}(s t:state 64 F) xs body ls rt out written second hp a b:
mapped s ->w2n written<=w2n second ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second b] ->
QJ.entry_call s(strlit "htab_set")xs body ls rt ->
query_setter_layout(set_locals ls(dec_clock s))written second ->
evaluate(body,set_locals ls(dec_clock s))=(out,t) ->finish_or_error out ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\
instance_group t top (below_owns prefix_base written)[auth_row written a;auth_row second b].
Proof.
intros M Order H A Cap Group Enter Layout Run Good.
pose proof Enter as(vs & Av & _).
destruct warm_address_facts as(_ & Fn).
destruct(Qaaj.entry3 s _ _ _ _ _ _ vs body ls rt(proj1 M) Fn Av Enter)as(tab & key & val & -> & -> & Loc).
set(e:=set_locals ls(dec_clock s))in *.
destruct(setter_completed_return e t out(proj1 M)Run Good)as(rv & ->).
assert(Gr:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second b]).
{ apply(group_data_frame s e hp hp _ _ Group ltac:(lia) eq_refl eq_refl);reflexivity. }
destruct(Layout hp a b H Gr)as(dest & T & Ready & Peers).
assert(K:has_word e(strlit "key")key)by(unfold e,has_word;rewrite Loc;reflexivity).
assert(V:has_word e(strlit "value")val)by(unfold e,has_word;rewrite Loc;reflexivity).
destruct(setter_keeps_frontier (w2n hp)e t _ M (ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top & Pt & Size).
destruct(setter_keeps_heap_alignment e t _ M (ex_intro _ hp(conj H A))Run Logic.I)as(h & P & Al);rewrite Pt in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Size)|]]].
apply(group_data_frame e t hp top _ _ Gr (proj1 Size) D B).
intros row base n cell I Seg Inside;destruct(proj1(proj1 Gr row I))as(Base & Width & Wide & Contents).
destruct(table_contents_segments e hp _ _ _ _ Contents Base Wide base n Seg)as(L & Len & Hi).
assert(Apart:apart_from(fun c k=>c=base /\k=n)dest)by(intros c k x m (-> & ->) Part;exact(Peers row I _ _ _ _ Seg Part)).
exact(reusable_set_segment e t hp dest key val rv Ready H Cap M T K V Run base n cell L Len Hi
(proj1(apart_as_segments _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.

Theorem query_setter_pair {F}(s t:state 64 F) xs body ls rt out written second:
mapped s ->w2n written<=w2n second ->authorization_tables s written second ->
QJ.entry_call s(strlit "htab_set")xs body ls rt ->
query_setter_layout(set_locals ls(dec_clock s))written second ->
evaluate(body,set_locals ls(dec_clock s))=(out,t) ->finish_or_error out ->authorization_tables t written second.
Proof.
intros M Order(hp & a & b & H & A & Cap & Gr) Ent Layout E Good.
destruct(setter_fixed_peers s t xs body ls rt out written second hp a b M Order H A Cap Gr Ent Layout E Good)
as(top & Pt & Al & Size & Rows);exists top,a,b;auto.
Qed.
End QazD.

Module Qaw7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.
Import Qan5 Qyi Qb2 QGR QY Qcr.
Import QcW QhR QZi Qami Q9I Qal2 Qaig.
Import QazD QarT Qab4 Qrn Qpy QjC QpA Qa4 QOD Qss Qcv QaP.
Definition account_query f:=existsb(fun k=>bool_decide(f=strlit k))["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition query_boundary f:=bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "get_code") ||
bool_decide(f=strlit "ws_get_account_optional").
Definition terminal_query f:=arithmetic_reader 8 f ||bool_decide(f=strlit "acct_empty")||query_boundary f.
Fixpoint query_check (depth:nat) f:bool:=match depth with
|O=>terminal_query f
|S d=>terminal_query f ||invariant_check pure_statement(query_check d)(bodyof f)
end.
Example query_checks:forallb(query_check 5)(map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"])=true.
Proof. vm_compute;reflexivity. Qed.

Definition query_layouts {F} root(en:state 64 F) written second:=
(forall u,reached root en(function_body guestFn_htab_set)u ->query_setter_layout u written second) /\
(forall u hp a b,reached root en(function_body guestFn_get_code)u ->heap_ptr_at u hp ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second b] ->
code_peer_catalog u written second a b) /\
(forall u t hp cell out,reached root en witness_optional u ->authorization_tables u written second ->heap_ptr_at u hp ->
w2n written<=w2n cell ->w2n cell+8<=w2n hp ->evaluate(witness_optional,u)=(out,t) ->finish_or_error out ->memory t cell=memory u cell).

Lemma acct_empty_query_body:bodyof(strlit "acct_empty")=function_body guestFn_acct_empty.
Proof. vm_compute;reflexivity. Qed.
Lemma htab_set_query_body:bodyof(strlit "htab_set")=function_body guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Lemma get_code_query_body:bodyof(strlit "get_code")=function_body guestFn_get_code.
Proof. vm_compute;reflexivity. Qed.
Lemma ws_get_account_optional_query_body:bodyof(strlit "ws_get_account_optional")=function_body guestFn_ws_get_account_optional.
Proof. vm_compute;reflexivity. Qed.
Lemma query_empty_pair {F}(e t:state 64 F)written second r:
mapped e ->w2n written<=w2n second ->authorization_tables e written second ->
evaluate(function_body guestFn_acct_empty,e)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros Me Order Pe Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pe as(hp & a & d & H & A & Cap & _);
destruct(empty_account_floor (w2n hp)e t _ Me (ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top & Pt & Size);
destruct(empty_account_alignment e t _ Me(ex_intro _ hp(conj H A))Run Logic.I)as(h & Ph & Al);rewrite Pt in Ph;injection Ph as <-;
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Bt & _);
exact(authorization_tables_frame e t written second hp top Pe H Pt Al Size Dom Bt
(fun a _ Hi=>empty_account_preserves_older e t hp rv Me H Cap Run a ltac:(lia))Order).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (function_body guestFn_acct_empty,e)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_acct_empty) e (Raise(strlit "EvmErr")ex)v (proj1 Me) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
Qed.
Lemma query_get_code_pair {F}(e t:state 64 F)written second r:
mapped e ->w2n written<=w2n second ->authorization_tables e written second ->
(forall hp a d,heap_ptr_at e hp ->instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
code_peer_catalog e written second a d) ->
evaluate(function_body guestFn_get_code,e)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros Me Order Pe Codes Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pe as(hp & a & d & H & A & Cap & Gr).
exact(code_peer_frame e t hp written second a d rv Me Order H A Cap Gr (Codes hp a d H Gr)Run).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (function_body guestFn_get_code,e)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_get_code) e (Raise(strlit "EvmErr")ex)v (proj1 Me) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
Qed.
End Qaw7.

Module Qaup.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Quf Qyi Qcr Qar Qbj QaX Qam Qhx QU QaA Qae Qad QxD QY QQ QJ QGR Qgf Qb2 Qbw Qa4 Qpy QOD Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QkB Qg4 QaH Qtk Qag Qac QjZ QN QJ Qjm Qeh Qaf.
Import QqC Qaaj QanR.
Import alist.

Import QazD Qaw7 Qg9 QbY Qid Qfd Qcs QbgC QbsT QaQ QaS Qa2 Qa3 QaD Qaw Qajs QaJ QU Qc8 Qan.
Definition query_fields:=[block_reads;Qfd.transaction_reads;transaction_code].
Definition foreign_query_set(p:prog 64):=match p with
|Call _ f args |DecCall _ _ f args _=>named_setter f &&negb(existsb(fun k=>matches_table k args)query_fields)
|_=>false end.
Definition query_names:=map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition query_family:=Eval vm_compute in grow_preparation 14 query_names.
Definition query_member f:=existsb(fun k=>bool_decide(f=k))query_family.
Definition query_origin_checks f:=
excludes_site foreign_query_set query_member(bodyof f) &&
excludes_site(disallowed_parent setter_header(fun _=>false))(fun _=>true)(bodyof f) &&
negb(setter_header(bodyof f)).
Example query_origin_quote:
forallb(excluded_entry foreign_query_set query_member)(functions guestAst)=true /\ forallb query_origin_checks query_names=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem query_set_field {F} f(en v:state 64 F):
account_query f=true ->code en=guest_table ->reached(bodyof f)en(function_body guestFn_htab_set)v ->
exists field holder tab key,List.In field query_fields /\field_table_entry v field holder tab key.
Proof.
intros Q C At;unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
assert(In:List.In(strlit k)query_names)by(now apply in_map).
pose proof(proj1(forallb_forall _ _)(proj2 query_origin_quote)_ In)as Checks.
unfold query_origin_checks in Checks;repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as((Exclude & NoParents) & Off).
apply Bool.negb_true_iff in Off.
destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header(fun _=>false)named_setter Decl Parents (bodyof(strlit k)) en v (function_body guestFn_htab_set)
C NoParents Off At eq_refl)as(site & x & V & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 query_origin_quote) _ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>matches_table d args)query_fields=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
change(negb(existsb(fun d=>matches_table d args)query_fields)=false)in Good;now apply Bool.negb_false_iff in Good. }
apply existsb_exists in M as(field & I & Arg);rewrite(matched_arguments _ _ Arg)in Enter.
destruct(account_setter_entry x field _ ls rt(path_code _ _ C _ _ V) Enter)as(_ & h & tab & key & Fields & _).
exists field,h,tab,key;auto.
Qed.

Definition query_setter_registration {F}(en:state 64 F) written second:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs tx msg fence first owns,runtime_tables_owning en bs tx msg fence first owns /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b n,owns b n /\w2n b<=w2n c /\w2n c+k<=w2n b+n.
Theorem registered_query_setter {F} f(en v:state 64 F)written second:
account_query f=true ->code en=guest_table ->reached(bodyof f)en(function_body guestFn_htab_set)v ->
query_setter_registration v written second ->query_setter_layout v written second.
Proof.
intros Q C At Reg hp a d Heap Group.
destruct(Reg hp a d Heap Group)as(bs & tx & msg & fence & first & owns & Tables & Cover).
destruct(query_set_field f en v Q C At)as(field & holder & tab & key & Member & Fields).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Slot:runtime_catalog_slot v bs tx msg tab /\has_word v(strlit "t")tab).
{ destruct Member as[<-|[<-|[<-|[]]]];destruct Fields as(G & Dom & Slot & T & _);split;try exact T.
- rewrite Bs in G;injection G as <-;exists bs,(block_rows++[account_index_table]),account_index_table;
split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as <-;exists tx,tx_rows,(Build_record_table 8 20 24 32);
split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as <-;exists tx,tx_rows,(Build_record_table 40 52 56 8);
split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]]. }
destruct Slot as(Slot & T).
destruct(catalog_slot_row v bs tx msg fence first owns tab Tables Slot)as(h0 & dest & H & _ & Addr & Ready & Away).
unfold heap_ptr_at in H,Heap;rewrite Heap in H;injection H as <-.
exists dest;split;[now rewrite Addr|split;[exact Ready|]].
intros row I c k x len Seg Part;destruct(Cover row I c k Seg)as(b & n & O & Low & High).
destruct(Away b n x len O Part);[left|right];lia.
Qed.
End Qaup.

Module Q43.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import QU Qab Qaa Qaf QN.
Import finite_map.
Import QaH Qbh Qac Qam Qdh Qye QaQ Qh1 Qar Qbe QbV QbL Qbd QaJ Qa3 Qad QY QaD Qby QauE QJ QQ QG Qrx Qae QaX QaG.
Open Scope N_scope.

Import QbWW QEt Qaup Quf QZa QxD Qhx QaX Qdh Qa2 QCc Qhz Q9I.

 
Lemma runtime_owns_covered_peers {F}(s:state 64 F) hp bs tx msg fence first region X peers:
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
heap_ptr_at s hp ->(forall peer,List.In peer peers ->instance_ready s hp peer /\apart_from X peer) ->
runtime_tables_owning s bs tx msg fence first(other_segments region peers).
Proof.
intros(h & os & fs & ws & Ptr & A & Cap & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Fresh & Warm & Gr & ND & Bounds)
Cover H Peers.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;pose proof(proj1 Gr row I)as(R & Old).
split;[exact R|];intros c k b n [O|(peer & J & Seg)] Part;[exact(Old c k b n O Part)|].
destruct(Peers peer J)as((Low & _ & Wide & Live) & Away).
destruct R as(L & _ & Stride & Values).
destruct(reusable_table_contents_segments s hp _ _ _ _ Values L Stride b n Part)as(_ & Mn & Fit).
destruct(table_contents_segments s hp _ _ _ _ Live Low Wide c k Seg)as(_ & Mk & _).
assert(Sep:segment_apart b n c k).
{ apply(segment_apart_from_word_cover b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Away p len c k O Seg)].
intros a Cell;eapply(Cover hp os fs ws H Block Fresh Warm Gr);right;right;right;exists row,b,n;auto. }
destruct Sep;unfold segment_apart;auto.
- intros b n [O|(peer & J & Seg)];[exact(Bounds b n O)|].
destruct(proj1(Peers peer J))as(L & _ & W & Contents).
exact(table_contents_segments s hp _ _ _ _ Contents L W b n Seg).
Qed.

Theorem layout_owns_authorization_pair {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->
forall hp a d,heap_ptr_at s hp ->instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
runtime_tables_owning s bs tx msg fence first(other_segments owns [auth_row written a;auth_row second d]).
Proof.
intros(h & a0 & d0 & X & H & A & Cap & Group & Bounds & Below & Cover & Scan & _) hp a d Ptr Pair.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Same:forall p q,instance_ready s hp p ->instance_ready s hp q ->table_address p=table_address q ->p=q).
{ intros p q P Q;exact(reusable_address_unique s hp hp p q(fresh_instance_is_reusable _ _ _ P)(fresh_instance_is_reusable _ _ _ Q)). }
pose proof(Same _ _ (proj1(proj1 Group _ (or_introl eq_refl))) (proj1(proj1 Pair _ (or_introl eq_refl)))eq_refl)as E.
pose proof(Same _ _ (proj1(proj1 Group _ (or_intror(or_introl eq_refl)))) (proj1(proj1 Pair _ (or_intror(or_introl eq_refl))))eq_refl)as D.
rewrite E,D in Group.
apply(runtime_owns_covered_peers s hp bs tx msg fence first owns X _ (proj1 Scan)Cover Ptr).
intros peer I;destruct(proj1 Group peer I)as(R & Apart);split;[exact R|].
intros c k b len O Seg;exact(Apart c k b len(or_introl O)Seg).
Qed.

Lemma layout_query_registration {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->
query_setter_registration s written second.
Proof.
intros Layout hp a d Ptr Pair;exists bs,tx,msg,fence,first,(other_segments owns [auth_row written a;auth_row second d]);split.
- exact(layout_owns_authorization_pair s written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- intros peer I c k Seg;exists c,k;split;[right;exists peer;auto|lia].
Qed.

Lemma runtime_owns_prefix {F}(s:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) buf size len:
runtime_tables_owning s bs tx msg fence first owns ->owns buf size ->24<=len<=size ->
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/(b=buf /\n=len)).
Proof.
intros(h & os & fs & ws & Ptr & A & Cap & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Fresh & Warm & Gr & ND & Bounds) Own Fit.
exists h,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;destruct(proj1 Gr row I)as(R & Away);split;[exact R|].
intros b n c k [O|(-> & ->)] Seg;[exact(Away b n c k O Seg)|].
specialize(Away buf size c k Own Seg);unfold segment_apart in *;lia.
- intros b n [O|(-> & ->)];[exact(Bounds b n O)|specialize(Bounds buf size Own);lia].
Qed.
End Q43.

Module QbeP.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbsT Qa8d QbMr QafA QagX Qoj QaQK QdM Qkq SiteEm Qa7 Qc8 QJ Qan Qaf QG QQ QT QN Qab Qlu Qdy.
Open Scope N_scope.
Local Opaque evaluate.

Import QbnA Qb3J Qa6T Qbgs QbY Qax Qao QjU Qaa.

Import Qaj.
Import QdS QamX QbXb QpR QaQ Qamh QjZ Qab Qad.
Definition account_mark(p:prog 64):=match p with
|panLang.Call _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_) _=>
bool_decide(f=strlit "htab_set")&&((bool_decide(g=strlit "bs")&&bool_decide(off=n2w 72))||
(bool_decide(g=strlit "ts")&&bool_decide(off=n2w 8)))
|_=>false end.
Definition account_mark_names:=map strlit["record_pre_state_read";"get_account_optional";"get_pre_state_account_optional"].
Definition leading_account_mark(p:prog 64):=match p with
|Seq(Call(Some(_,None)) _ _) tail=>forallb(fun x=>negb(account_mark x))(subs tail)
|_=>false end.
Example account_mark_owners:
forallb(fun p=>negb(account_mark p))(subs deleg_body)=true /\
forallb(fun g=>existsb(fun k=>bool_decide(g=k))account_mark_names ||
forallb(fun p=>negb(account_mark p))(subs(bodyof g)))sender_callees=true /\
forallb(fun g=>leading_account_mark(bodyof g))account_mark_names=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem leading_mark_at_entry {F} p(e u:state 64 F)site:
leading_account_mark p=true ->lreach p e site u ->account_mark site=true ->u=e.
Proof.
destruct p;try discriminate;destruct p1;try discriminate.
lazymatch goal with o:option _ |- _=>destruct o as[[dst catch]|];try discriminate;destruct catch;try discriminate end.
intros Check Path Hit;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & ->)|[First|(v & Run & Tail)]];[discriminate| |].
- exact(proj2(lreach_plain2 _ _ _ _ _ _ First)).
- pose proof(proj1(forallb_forall _ _)Check _ (lreach_sub _ _ _ _ Tail))as Bad.
change(negb(account_mark site)=true)in Bad;rewrite Hit in Bad;discriminate.
Qed.

Theorem account_mark_entry {F}(en s:state 64 F)site:
code en=guest_table ->reached deleg_body en site s ->account_mark site=true ->
exists g,In g account_mark_names /\reached deleg_body en(bodyof g)s.
Proof.
intros C Visit Mark;destruct account_mark_owners as(No & Class & Heads);destruct delegation_update_scope as(A & B & _).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply existsb_exists in K as(g' & Ig' & Eq);apply bool_decide_spec in Eq;subst g'.
pose proof(proj1(forallb_forall _ _)Heads g Ig')as Head;subst b.
pose proof(leading_mark_at_entry _ _ _ _ Head L Mark)as ->;exists g;auto.
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QbeP.

Module Qbwv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbr QafA QZa QbeP Qaw7 Qoj QQO QaV Qax Qaf QJ QN QT Qc8 Qa7.

Definition authorization_gate (p:prog 64):=match p with
|Dec a _ _ (Dec n _ _ (Dec i _ _ _))=>bool_decide(a=strlit "auths") && bool_decide(n=strlit "n") && bool_decide(i=strlit "i")
|_=>false end.
Definition reader_entry (p:prog 64):=match p with
|Seq a _=>account_mark a
|DecCall x _ f [Var Local k;Var Global empty;Const _] _=>
bool_decide(x=strlit "eq") && bool_decide(f=strlit "memeq") && bool_decide(k=strlit "code_hash") && bool_decide(empty=strlit "empty_code_hash")
|_=>false end.
Definition prefix_names:=Eval vm_compute in fwd_iter 24 (map strlit ["htab_new";"htab_set";"u256_is_zero"]).
Definition prefix_name f:=existsb(fun k=>bool_decide(f=k))prefix_names.
Example reader_gate_checks:
forallb(cut_entry authorization_gate reader_entry prefix_name)(functions guestAst)=true /\
before_cut authorization_gate reader_entry prefix_name deleg_body=true /\
forallb(fun g=>negb(before_cut authorization_gate reader_entry prefix_name(bodyof g)))account_mark_names=true /\
before_cut authorization_gate reader_entry prefix_name(function_body guestFn_get_code)=false /\
forallb(excluded_entry authorization_gate sender_member)(functions guestAst)=true /\
filter authorization_gate (subs deleg_body)=[after_set_for].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem delegation_reader_after_gate {F}(en s:state 64 F) body:
code en=guest_table ->reached deleg_body en body s ->
((exists g,In g account_mark_names /\body=bodyof g) \/ body=function_body guestFn_get_code) ->
exists gate,lreach deleg_body en after_set_for gate /\reached after_set_for gate body s.
Proof.
intros C Visit Reader;destruct reader_gate_checks as(Closed & Init & Acct & Get & Lex & Unique).
assert(Bad:before_cut authorization_gate reader_entry prefix_name body=false).
{ destruct Reader as[(g & I & ->)| ->];[|exact Get].
apply negb_true_iff;exact(proj1(forallb_forall _ _)Acct g I). }
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q & gate & On & Pre & Post).
pose proof(marked_delegation_lexical authorization_gate en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter authorization_gate (subs deleg_body))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]. }
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End Qbwv.

Module Qb3O.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QtU QTH Qan QU Qdy QdS Qba Qab QPQ Qag Qbl QJ Qaf QN QT Qa7 Qc8 Qlr QFS QcS Qao Qdu Qqo Qaa QQ Qa9 Qad QaB Qat Qbw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Lemma read_caller_path {F} mark allow target (u:state 64 F) p s:
@read_env F allow ->caller_path mark target u p s ->find_read_prefix allow mark p=Some target ->
code s=guest_table ->memory_globals u=memory_globals s.
Proof.
intros Readers Path;induction Path;intros Found C;[reflexivity| | |];
cbn[find_read_prefix]in Found;rewrite H in Found;try discriminate Found.
- destruct(arithmetic_read_only allow a)eqn:Read in Found;[|discriminate Found].
rewrite(IHPath Found(eq_trans(evaluate_code_invariant _ _ _ _ H0)C)).
exact(arithmetic_read_only_sound _ Readers a Read _ _ _ C H0).
- destruct(allow f)eqn:Read in Found;[|discriminate Found].
assert(Cmid:code mid=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Found Cmid);destruct H0 as(vs & Args & Lookup & Tick);rewrite C in Lookup.
exact(Readers f Read _ _ _ _ Lookup (set_locals ls(dec_clock s)) _ _ C H1).
Qed.

Local Abbreviation getcode:=(function_body guestFn_get_code).
Example code_mark_scope:
first_mark_before_call code_key_binding(strlit "htab_set")getcode=Some code_key_prefix /\
allcalls(strlit "htab_set")after_code_insert=[].
Proof. vm_compute;split;reflexivity. Qed.

Theorem code_mark_prefix {F}(s u:state 64 F) q args buf:
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->
lreach getcode s q u ->calls_here q(strlit "htab_set")args ->
q=mark_read_call 40 "k" /\has_word u(strlit "k")buf /\globals u=globals s /\
memaddrs u=memaddrs s /\be u=be s /\unchanged_around_bytes s u(w2n buf)52.
Proof.
intros M Buf Fit At Here.
destruct(first_mark_run _ _ _ _ _ _ _ _ (proj1 code_mark_scope) At Here)as(en & Path & Tail).
pose proof(read_caller_path _ _ _ _ _ _ (arithmetic_reader_sound 8)Path(proj1 get_code_read_prefix)(proj1 M))as Data.
pose proof(lreach_code _ _ _ _ (proj1 M)(caller_path_lexical _ _ _ _ _ Path))as C.
rewrite(proj1 code_insert_suffix)in Tail.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Tail)as[(-> & _)|(b & ls & rt & val & z & En & E & Sh & Rest)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Hit|(mid & _ & Wrong)]];[contradiction| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Wrong Here)as Bad;rewrite(proj2 code_mark_scope)in Bad;contradiction. }
apply lreach_plain2 in Hit as(-> & ->).
destruct En as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->.
set(mk:=set_locals ls(dec_clock en))in *.
assert(Sk:FLOOKUP(globals mk)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite(f_equal snd Data:globals en=globals s);exact Buf).
pose proof(storage_key_result mk z buf val C Sk Fit E)as ->.
destruct(storage_key_range mk z buf _ C Sk Fit E)as(G & W).
split;[reflexivity|split;[apply bind_same|split]].
- change(globals z=globals s);rewrite G;exact(f_equal snd Data).
- split;[exact(eq_trans(proj2(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)))(eq_sym(proj2 M)))|split].
+ exact(Qqo.reached_byte_order _ _ _ _ (lreach_reached _ _ _ _ At)).
+ intros a Away;change(memory z a=memory s a);rewrite(W a Away);change(memory en a=memory s a);now rewrite(f_equal fst Data:memory en=memory s).
Qed.
End Qb3O.

Module Qa5B.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxN Qcb Qbb Qbr QdW QaV Qdc Qah QG Qaf QJ QQ QT QN Qaa Qan Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate.

Example destroy_requires_initialization:
before_cut tail_marker ProofBatch0086.QxN.journal_entry_mark
ProofBatch0086.QxN.before_journal_name (function_body guestFn_destroy_storage)=false.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_destroy_key input ctxt s0 k en bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_destroy_storage)en ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
forall p u,reached(function_body guestFn_destroy_storage)en p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)).
Proof.
intros D start Root G p u Within.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.QxN.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)
as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Path)),BG in G;injection G as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ Path Within)));exact Key.
Qed.
End Qa5B.

Module Q2U.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa5B QxN Qcb Qbb Qbr QdW QaV Qdc Qah QG Qaf QJ QQ QT QN Qaa Qan Qaz Qbv Qck QcK Qa4g Qa4h QaE QfE Qav Qak QaH Qae.
Open Scope N_scope.
Local Opaque evaluate.

Theorem tail_transaction_floor input ctxt s0 k st p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
w2n bs+80<=w2n tx ->exists log,w2n(block_key_address bs)+64<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals st)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Init At B T Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) At)),BG in B;injection B as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:pointer_property(above_floor(w2n log+journal_bytes))st)by(exists stop;exact(conj Pt Size)).
destruct(tx_floor_in_attempt st _ C Floor(initialized_attempt_tx_zero input ctxt s0 k st D Init)_ _ At)as(w & W & Bound).
rewrite T in W;injection W as <-;exists log;split;[exact Pre|split;[|exact J]].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Positive;lia|exact Ok].
Qed.
End Q2U.

Module QaxL.
Import Base.
Import Ast.
Import QaeX Qbr QxN.
Example written_after_initialization:
before_cut tail_marker ProofBatch0086.QxN.journal_entry_mark ProofBatch0086.QxN.before_journal_name written_binding=false.
Proof. vm_compute;reflexivity. Qed.
End QaxL.

Module QaG3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbG Qah Qax QaV Qcd Qbb Qbr QQ Qaf QJ Qaa QG Qbv Qch QdW Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Import QaeX QaaP QMa QEt Q43 Qaup Quf QxD QZa Qhx Q9I Qoj Q2U Qfy QaQ QaE QfE Qck QcK Qav Qak Qaz QbY Qcb Qdc QxN Qa7 Qcd QQ Qa6 Qaw Qam Qar Qas.
Import QaxL QU Qdy Qae Qan.
Local Opaque evaluate guest_table guestAst before_cut constructor_binding.
Theorem written_storage_key {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
exists st key log,reached QG.entry_call start initialized_attempt_tail st /\
reached initialized_attempt_tail st after_set_for gate /\ FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)(strlit "journal")=Some(ValWord log) /\w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n written.
Proof.
intros M Base Root Prefix W;destruct(written_allocation_origin start en gate written M Base Root Prefix W)as(pre & At & H & Rest).
destruct ProofBatch0086.QxN.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M)Good written_after_initialization At)as(q & st & Q & Visit & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_tail_journal start st M Base Visit)as(key & log & stop & (Buf & J & Cap & Top) & Gap & Size).
assert(Floor:pointer_property(above_floor(w2n log+journal_bytes))st)by(exists stop;auto).
destruct constructor_heap_checks as(Writers & _).
destruct(observed_output_floor constructor_binding initialized_attempt_tail st pre written_binding (w2n log+journal_bytes)
Writers (path_code _ _ (proj1 M) _ _ Visit)(proj1(proj2 initialized_tail_checked))Floor Path ltac:(vm_compute;reflexivity))as(hp & Ptr & Bound & _).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
exists st,key,log;exact(conj Visit(conj(reached_trans _ _ _ _ _ _ Path Rest)(conj Buf(conj J(conj Gap Bound))))).
Qed.

Theorem authorization_key_at_lookup input ctxt s0 k en gate written p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\w2n(block_key_address bs)+64<=w2n written /\w2n(block_key_address bs)+64<=w2n tx.
Proof.
intros D start Root Prefix W Here Bs Ts Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
destruct(written_storage_key start en gate written M (Qav.declaration_base _ _ _ D) Root Prefix W)as(st & key & log & Visit & Path & Buf & J & Gap & Fit).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D Visit Full Bs Ts Positive)as(j & Lo & Hi & _).
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(base & BG & Key).
rewrite Key in Buf;injection Buf as <-.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Full));split;[exact Key|lia].
Qed.




Definition registered_code_rows {F}(s:state 64 F) written second a d:=
exists bs tx msg fence first owns,runtime_tables_owning s bs tx msg fence first owns /\
(exists bytes,52<=bytes /\owns(block_key_address bs)bytes) /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b n,owns b n /\w2n b<=w2n c /\w2n c+k<=w2n b+n.

Theorem initialized_code_rows input ctxt s0 k en gate written second p u a d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->registered_code_rows u written second a d ->code_peer_catalog u written second a d.
Proof.
intros D start Root Prefix W Here (bs & tx & msg & fence & first & owns & Tables & (bytes & Len & Buf) & Cover).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & B & T & _).
destruct(authorization_key_at_lookup input ctxt s0 k en gate written p u bs tx D Root Prefix W Here B T Pos)as(Sk & Old & Before).
set(addr:=block_key_address bs).
exists bs,tx,msg,fence,first,(fun b n=>owns b n \/(b=addr /\n=52)),addr.
split;[exact(runtime_owns_prefix u bs tx msg fence first owns addr bytes 52 Tables Buf ltac:(lia))|].
split;[exact Sk|split;[unfold addr;lia|split;[unfold addr;lia|split;[right;auto|]]]].
intros peer I c width Seg;destruct(Cover peer I c width Seg)as(b & n & O & Lo & Hi);exists b,n;auto.
Qed.
End QaG3.

Module Qcma.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QtU Qdy QdS Qba Qab QPQ Qag Qbl QJ Qaf QN QT Qa7 Qc8 Qlr QFS QcS Qao Qdu Qqo Qaa QQ Qa9 Qad QaB Qat Qbw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import QjZ Qb3O Qar Qnm Qbbp Qan QTH QaQ Qjm Qad Qlu QaH QaS Qbe Qtn QbG QkB QZ Qam Qaj QY QaD Qab QaJ QU Qae QbN Qbk Qa2 QMN Qas Qbn.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qh4 QIl Qdh Qaz Qhx QxD Qbj Qcr Quf Qyi Qabe QaG3 Qaup Q9I.

Lemma lookup_key_group_frame {F}(s t:state 64 F)bs tx msg fence first owns bytes:
runtime_tables_owning s bs tx msg fence first owns ->owns(block_key_address bs)bytes ->52<=bytes ->
w2n(block_key_address bs)+52<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t(w2n(block_key_address bs))52 ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Tabs O Len Gap G D B W;pose proof Tabs as(hp & os & fs & ws & H & A & Cap & Bs & Tx & Fence & Msg & Bound & _).
pose proof(block_key_above_record bs ltac:(lia))as KLow.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tabs H)as(old & fresh & warm & _ & _ & _ & Group & Frame).
apply(Frame t hp);try solve[unfold heap_ptr_at;now rewrite G|exact A|lia|now rewrite G|exact D|exact B].
intros a Cell;apply W;destruct Cell as[Old|[New|[Mslot|(r & b & n & I & Seg & Word)]]].
- left;unfold contained_word in Old;lia.
- right;unfold contained_word in New;lia.
- right;unfold contained_word in Mslot;lia.
- pose proof(proj2(proj1 Group r I) _ _ _ _ O Seg)as Apart.
unfold contained_word in Word;unfold segment_apart in Apart;lia.
Qed.

Lemma code_mark_pair_before {F}(s u:state 64 F) ls q xs hp written second a d buf:
mapped s ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n written ->lreach getcode s q u ->calls_here q(strlit "htab_set")xs ->
let e:=set_locals ls(dec_clock u) in heap_ptr_at e hp ->
instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
heap_ptr_at s hp /\instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second d].
Proof.
intros M Order Sk End Lex Call e H Group.
destruct(code_mark_prefix s u q xs buf M Sk ltac:(pose proof(w2n_lt written);lia) Lex Call)as(_ & _ & G & D & B & W).
split;[unfold heap_ptr_at in *;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in H;now rewrite G in H|].
apply(group_data_frame e s hp hp _ _ Group (N.le_refl _) (eq_sym D)(eq_sym B)).
intros row c n cell I Seg Inside;pose proof(proj1(instance_span e hp row c n (proj1(proj1 Group row I)) Seg))as Low.
symmetry;apply W;right;unfold contained_word in Inside;destruct I as[<-|[<-|[]]];cbn[auth_row table_address]in Low;lia.
Qed.
End Qcma.

Module QcRo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbsT Qa8d QbMr QafA QagX Qoj QaQK QdM Qkq SiteEm Qa7 Qc8 QJ Qan Qaf QG QQ QT QN Qab Qlu Qdy.
Open Scope N_scope.
Local Opaque evaluate.

Import QbnA Qb3J Qa6T Qbgs QbY Qax Qao QjU Qaa.

Import Qaj.
Definition code_operand(p:prog 64):=match p with
|panLang.Call _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_) _=>
bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ts")&&bool_decide(off=n2w 40)
|_=>false end.
Example delegated_code_check:
forallb(fun p=>negb(code_operand p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=strlit "get_code") ||
forallb(fun p=>negb(code_operand p))(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegated_code_site {F} mark(en s:state 64 F) site:
forallb(fun p=>negb(mark p))(subs deleg_body)=true ->
forallb(fun g=>bool_decide(g=strlit "get_code") || forallb(fun p=>negb(mark p))(subs(bodyof g)))sender_callees=true ->
code en=guest_table ->reached deleg_body en site s ->mark site=true ->
exists u,reached deleg_body en (function_body guestFn_get_code)u /\ lreach(function_body guestFn_get_code)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A & B & _).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;subst g;
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QcRo.

Module QbXe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QRS Qbt QeR Qag Qab QQ QG Qaf QJ Qan Qaa.
Open Scope N_scope.

Import QHC Qjv Qbl Qce QN QT QaY QbC Qa4 QdM Qbg Qao.
Local Opaque evaluate guest_table guestAst.


Import Qoj QFF QU QY.
Import QuT Qa7.
Import QRp Qc8.
Import QQc Q84 Quf Q9q Qad Qae Qar Qan.
Definition selector_writer(f:funname):=existsb(fun g=>bool_decide(f=g))(map strlit["recover_authority";"warm_address";"validate_authorization_checks"]).
Example selector_end_quote:
invariant_check pure_statement selector_writer selection_test=true.
Proof. vm_compute;reflexivity. Qed.




Theorem selected_key_above_arrays {F}(s chosen:state 64 F) written second tab key:
mapped s ->authorization_tables s written second ->(tab=written \/tab=second) ->
has_word s(strlit "authority")(n2w 0) ->evaluate(selection_test,s)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
authorization_array_end chosen tab=authorization_array_end s tab ->
authorization_array_end chosen tab<=w2n key.
Proof.
intros M(hp & a & b & Ptr & A & Cap & Pair) Table Zero Run K NZ Frame.
destruct(selection_recovers_key s chosen key M Zero Run K NZ)as(ls & z & _ & _ & Recover & _).
assert(Nonzero:ValWord key<>ValWord(n2w 0))by(intros Eq;injection Eq as Eq;contradiction).
destruct(successful_authority_at_entry_heap (set_locals ls(dec_clock s)) z hp _ M Ptr A Cap Recover Nonzero)as(Eq & _);injection Eq as Eq;subst key.
rewrite Frame;destruct Table as[->| ->].
- exact(authorization_array_end_bounded s hp (auth_row written a)(proj1(proj1 Pair _ (or_introl eq_refl)))).
- exact(authorization_array_end_bounded s hp (auth_row second b)(proj1(proj1 Pair _ (or_intror(or_introl eq_refl))))).
Qed.
End QbXe.

Module QaeI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QeR Qbt Qag QuT Qan Qc8 QdS Qa7 QN QJ Qaf QbC Qa4 QlY Qack Q84 Qjv.

Section Prefix.
Variables (mark leaf:prog 64->bool)(callee:funname->bool).
Definition contains_mark(p:prog 64):=existsb mark(subs p).
Fixpoint before_setter(p:prog 64):bool:=
if contains_mark p then match p with
| Dec _ _ _ a=>before_setter a
| DecCall _ _ f _ a=>negb(mark p) &&callee f &&before_setter a
| Seq a b=>before_setter a &&before_setter b &&(negb(contains_mark b)||(negb(contains_mark a) &&invariant_check leaf callee a))
| If _ a b=>before_setter a &&before_setter b
| Call (Some(_,None)) _ _=>true
| _=>false end else true.

Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,memory_globals y=memory_globals x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.QlY.preserves_lexical_phrase root start P p.
Hypothesis calls:forall p f xs,mark p=false ->callee f=true ->calls_here p f xs ->preserves_lexical_invocation root start P p f xs.

Lemma marked_in p s q (u:state 64 F):lreach p s q u ->mark q=true ->contains_mark p=true.
Proof. intros R Hit;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ R)|exact Hit]. Qed.

Theorem before_setter_sound p:before_setter p=true ->forall s q u,lreach root start p s ->P s ->
lreach p s q u ->mark q=true ->P u.
Proof.
induction p;intros Check st q u At Live Path Hit;pose proof(marked_in _ _ _ _ Path Hit)as Seen;
cbn[before_setter]in Check;rewrite Seen in Check;try discriminate Check;
destruct(lreach_first _ _ _ _ Path)as[(_ & ->)|(v & z & Step & Rest)];try exact Live;
pose proof(lrs _ _ _ _ _ _ At Step)as Next.
- inversion Step;subst;eapply IHp;[exact Check|exact Next|exact(same st (set_var m val st) eq_refl Live)|exact Rest|exact Hit].
- repeat rewrite andb_true_iff in Check;destruct Check as((L & R) & Pre);inversion Step;subst.
+ eapply IHp1;eassumption.
+ pose proof(marked_in _ _ _ _ Rest Hit)as InR;rewrite InR in Pre;cbn in Pre.
eapply IHp2;[exact R|exact Next| |exact Rest|exact Hit].
apply andb_true_iff in Pre as(Absent & Full);apply negb_true_iff in Absent.
assert(Left:lreach root start p1 st)by(eapply lrs;[exact At|apply l_seql]).
refine(lexical_phrase_check p1 st P same leaf callee _ _ p1 Full st None _ (lr0 _ _) Live _ Logic.I);[| |assumption].
* intros node Ok x o endp Local;exact(leaves node Ok x o endp(join_lexical_paths _ _ _ _ _ _ Left Local)).
* intros node f xs Ok Here x body ls rt o endp Local.
assert(Off:mark node=false)by(destruct(mark node)eqn:Test;[pose proof(marked_in _ _ _ _ Local Test);congruence|reflexivity]).
exact(calls node f xs Off Ok Here x body ls rt o endp(join_lexical_paths _ _ _ _ _ _ Left Local)).
- apply andb_true_iff in Check as(L & R);inversion Step;subst;
match type of Rest with lreach(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[h|]]|];try discriminate;inversion Step.
- repeat rewrite andb_true_iff in Check;destruct Check as((Off & C) & B);apply negb_true_iff in Off;inversion Step;subst.
eapply IHp;[exact B|exact Next| |exact Rest|exact Hit].
lazymatch type of At with lreach _ _ ?site _ =>
lazymatch goal with E:QJ.entry_call st ?f ?xs ?body ?ls ?rt,
Bdy:evaluate(_,_)=(Some(panSem.Return ?rv),?fin) |- P ?dst =>
exact(same fin dst eq_refl (calls site f xs Off C (conj eq_refl eq_refl) st body ls rt _ fin At Live E Bdy Logic.I)) end end.
Qed.
End Prefix.

Definition inserts_into (name:mlstring)(p:prog 64):=match p with
| Call _ f (Var Local k::_)|DecCall _ _ f (Var Local k::_) _=>bool_decide(f=strlit "htab_set") &&bool_decide(k=name)
| _=>false end.
Definition before_written_writer(f:funname):=existsb(fun n=>bool_decide(f=n))
(map strlit["account_exists";"charge_state_gas";"charge_gas";"htab_has"]).
Definition before_second_writer(f:funname):=before_written_writer f ||existsb(fun n=>bool_decide(f=n))
(map strlit["htab_set";"get_pre_state_account";"get_code";"is_valid_delegation";"memeq"]).
Example authority_setter_prefixes:
before_setter(inserts_into(strlit "written"))pure_statement before_written_writer valid_authority_body=true /\
before_setter(inserts_into(strlit "set_for"))pure_statement before_second_writer valid_authority_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Import QbXe Q9q Quf QY Qbl QQ Qab Qaa Qan Qce QU QFF Qdy.
Open Scope N_scope.
End QaeI.

Module Qcy3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbsT Qa8d QbMr QafA QagX Qoj QaQK QdM Qkq SiteEm Qa7 Qc8 QJ Qan Qaf QG QQ QT QN Qab Qlu Qdy.
Open Scope N_scope.
Local Opaque evaluate.

Import QbnA Qb3J Qa6T Qbgs QbY Qax Qao QjU Qaa.

Import Qaj.
Import QdS QamX QbXb QpR QaQ Qamh QjZ Qab Qad.
Import QbeP QcRo Qaup Qaw7 Qfd Qg9 QbY QaeI.
Definition read_mark(p:prog 64):=account_mark p ||code_operand p.
Definition reader_name g:=existsb(fun k=>bool_decide(g=k))account_mark_names ||bool_decide(g=strlit "get_code").
Example query_mark_declarations:
forallb(declaration_origin (contains_mark read_mark) reader_name)(functions guestAst)=true /\
forallb(fun g=>negb(contains_mark read_mark(bodyof g)))query_names=true /\
forallb(fun g=>forallb(fun p=>negb(code_operand p))(subs(bodyof g)))account_mark_names=true /\
forallb(fun p=>negb(account_mark p))(subs(function_body guestFn_get_code))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem query_mark_owner {F} root(e s:state 64 F)q:
contains_mark read_mark root=false ->code e=guest_table ->reached root e q s ->read_mark q=true ->
(exists g,In g account_mark_names /\reached root e(bodyof g)s) \/
exists getter,reached root e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q s.
Proof.
intros Off C At Mark;destruct query_mark_declarations as(Decl & _ & Readers & Code).
assert(Has:forall p z,lreach p z q s ->contains_mark read_mark p=true).
{ intros p z Path;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]. }
destruct(activation_split _ _ _ _ At)as[L|(node & u & g & xs & b & ls & rt & Prior & Here & Enter & L)].
{ pose proof(Has _ _ L)as On;rewrite Off in On;discriminate On. }
pose proof(path_code _ _ C _ _ Prior)as Cu.
pose proof(marked_call_origin (contains_mark read_mark) reader_name Decl _ _ _ _ _ _ Cu Enter(Has _ _ L))as Name.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Body.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Visit;subst b.
unfold reader_name in Name;apply orb_true_iff in Name as[Acct|Lookup].
- apply existsb_exists in Acct as(k & I & Eq);apply bool_decide_spec in Eq;subst k.
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Readers _ I)_ (lreach_sub _ _ _ _ L))as No.
assert(M:account_mark q=true)by(unfold read_mark in Mark;change(negb(code_operand q)=true)in No;apply negb_true_iff in No;rewrite No,orb_false_r in Mark;exact Mark).
pose proof(proj1(forallb_forall _ _)(proj2(proj2 account_mark_owners)) _ I)as Head.
pose proof(leading_mark_at_entry _ _ _ _ Head L M)as ->;left;exists g;auto.
- apply bool_decide_spec in Lookup;subst g;right;exists(set_locals ls(dec_clock u));auto.
Qed.

Lemma field_read_mark site args: calls_here site(strlit "htab_set")args ->
existsb(fun d=>matches_table d args)query_fields=true ->read_mark site=true.
Proof.
intros Here Fields;apply existsb_exists in Fields as(field & Fld & Match).
rewrite(matched_arguments _ _ Match)in Here;destruct Fld as[<-|[<-|[<-|[]]]];
destruct site;try contradiction;destruct Here as[-> ->];reflexivity.
Qed.

Lemma allowed_set_fields site args: calls_here site(strlit "htab_set")args ->foreign_query_set site=false ->
existsb(fun d=>matches_table d args)query_fields=true.
Proof.
intros Here Good;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
change(negb(existsb(fun d=>matches_table d args)query_fields)=false)in Good;now apply Bool.negb_false_iff in Good.
Qed.

Lemma checked_query_setter_reader {F} (root:prog 64)(e v:state 64 F):
excludes_site foreign_query_set query_member root=true ->
excludes_site(disallowed_parent setter_header(fun _=>false))(fun _=>true)root=true ->
setter_header root=false ->contains_mark read_mark root=false ->code e=guest_table ->reached root e(function_body guestFn_htab_set)v ->
exists q u args ls,(reached root e q u /\calls_here q(strlit "htab_set")args /\v=set_locals ls(dec_clock u)) /\
((exists g,In g account_mark_names /\reached root e(bodyof g)u) \/
exists getter,reached root e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q u).
Proof.
intros Exclude NoParents Off No C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header(fun _=>false)named_setter Decl Parents root e v (function_body guestFn_htab_set) C NoParents Off At eq_refl)
as(site & x & V & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 query_origin_quote) _ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>matches_table d args)query_fields=true).
{ exact(allowed_set_fields site args Here Good). }
exists site,x,args,ls;split;[auto|].
exact(query_mark_owner root e x site No C V(field_read_mark site args Here M)).
Qed.


Lemma query_name_member f:account_query f=true ->List.In f query_names.
Proof.
unfold account_query;intros Q;apply existsb_exists in Q as(k & K & Eq).
apply bool_decide_spec in Eq;subst f;now apply in_map.
Qed.
Definition reader_checks f:=query_origin_checks f && negb(contains_mark read_mark(bodyof f)).
Example quoted_reader_checks:forallb reader_checks query_names=true.
Proof. vm_compute;reflexivity. Qed.

Lemma split_four a b c d:(a && b && negb c && negb d)%bool=true ->
a=true /\b=true /\c=false /\d=false.
Proof. destruct a,b,c,d;simpl;intuition discriminate. Qed.

Local Opaque bodyof excludes_site contains_mark setter_header query_member.
Theorem query_setter_reader {F} f(e v:state 64 F):
account_query f=true ->code e=guest_table ->reached(bodyof f)e(function_body guestFn_htab_set)v ->
exists q u args ls,(reached(bodyof f)e q u /\calls_here q(strlit "htab_set")args /\v=set_locals ls(dec_clock u)) /\
((exists g,In g account_mark_names /\reached(bodyof f)e(bodyof g)u) \/
exists getter,reached(bodyof f)e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q u).
Proof.
intros Q C At.
pose proof(proj1(forallb_forall _ _)quoted_reader_checks f(query_name_member f Q))as Check.
unfold reader_checks,query_origin_checks in Check.
destruct(split_four _ _ _ _ Check)as(A & B & Off & No).
exact(checked_query_setter_reader (bodyof f) e v A B Off No C At).
Qed.
End Qcy3.

Module Qcy4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QtU Qdy QdS Qba Qab QPQ Qag Qbl QJ Qaf QN QT Qa7 Qc8 Qlr QFS QcS Qao Qdu Qqo Qaa QQ Qa9 Qad QaB Qat Qbw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import QjZ Qb3O Qar Qnm Qbbp Qan QTH QaQ Qjm Qad Qlu QaH QaS Qbe Qtn QbG QkB QZ Qam Qaj QY QaD Qab QaJ QU Qae QbN Qbk Qa2 QMN Qas Qbn.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qh4 QIl Qdh Qaz Qhx QxD Qbj Qcr Quf Qyi Qabe QaG3 Qaup Q9I.

Import SourceSemantics Parameters.
Import Qcma Qbb Qbr Qah QG QZa Qav Qak Qoj QahH Qaz Qbv.

Theorem code_query_registration input ctxt s0 k en gate written second s q u xs ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
w2n written<=w2n second ->reached after_set_for gate getcode s ->lreach getcode s q u ->calls_here q(strlit "htab_set")xs ->
(forall hp a d,heap_ptr_at s hp ->instance_group s hp (below_owns prefix_base written)
[auth_row written a;auth_row second d] ->registered_code_rows s written second a d) ->
query_setter_registration(set_locals ls(dec_clock u))written second.
Proof.
intros D start Root Pre W Order Getter Path Here Rows hp a d Ptr Pair.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root)(lreach_reached _ _ _ _ Pre)) Getter)as Mg.
destruct(written_storage_key start en gate written M (Qav.declaration_base _ _ _ D)Root Pre W)
as(st & key & log & At & Tail & Sk & J & Old & Top).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
assert(Key:FLOOKUP(globals s)sk_key=Some(ValWord key)).
{ rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ Tail Getter)));exact Sk. }
destruct(code_mark_pair_before s u ls q xs hp written second a d key Mg Order Key ltac:(lia) Path Here Ptr Pair)as(H & Before).
destruct(Rows hp a d H Before)as(bs & tx & msg & fence & first & owns & Tables & (bytes & Len & Buf) & Cover).
pose proof Tables as(h0 & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & B & T & _).
destruct(authorization_key_at_lookup input ctxt s0 k en gate written _ s bs tx D Root Pre W Getter B T Pos)as(Sk0 & _ & End).
rewrite Key in Sk0;injection Sk0 as ->.
destruct(code_mark_prefix s u q xs (block_key_address bs) Mg Key ltac:(pose proof(w2n_lt tx);lia) Path Here)as(_ & _ & G & Dom & Byte & Words).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
apply(lookup_key_group_frame s (set_locals ls(dec_clock u)) bs tx msg fence first owns bytes Tables Buf Len ltac:(lia) G Dom Byte Words).
Qed.
End Qcy4.

Module QaMC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.
Import Qan5 Qyi Qb2 QGR QY Qcr.
Import QcW QhR QZi Qami Q9I Qal2 Qaig.
Import QazD QarT Qab4 Qrn Qpy QjC QpA Qa4 Qss Qcv QaP.
Import Qaw7.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Lemma query_leaf_pair {F}(s t:state 64 F) f args body ls rt r written second:
mapped s ->base_addr s=n2w sourceBase ->w2n written<=w2n second ->
terminal_query f=true ->
QJ.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->
authorization_tables s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
authorization_tables t written second.
Proof.
intros Ms Base Order Leaf Enter (Setters & Codes & Witness) Pair Run Good.
pose proof(entry_body _ _ _ _ _ _ (proj1 Ms)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in *;assert(Me:mapped e)by exact Ms.
pose proof(pair_same_data s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
unfold terminal_query in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(pair_same_data e t written second Order(arithmetic_reader_sound 8 f Reader _ _ _ _ Look e t r (proj1 Me) Run)D B Pe).
- apply bool_decide_spec in Empty;subst f;rewrite acct_empty_query_body in Id;subst body.
exact(query_empty_pair e t written second r Me Order Pe Run Good).
- unfold query_boundary in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+ apply bool_decide_spec in Setter;subst f;rewrite htab_set_query_body in Id;subst body.
exact(query_setter_pair s t args _ ls rt r written second Ms Order Pair Enter (Setters e (reached_root _ _)) Run Good).
+ apply bool_decide_spec in Code;subst f;rewrite get_code_query_body in Id;subst body.
exact(query_get_code_pair e t written second r Me Order Pe(fun hp a d=>Codes e hp a d(reached_root _ _))Run Good).
+ apply bool_decide_spec in Ws;subst f;rewrite ws_get_account_optional_query_body in Id;subst body.
pose proof Pe as(hp & a & d & H & A & Cap & Gr);
pose proof(proj1(proj1(proj1 Gr _ (or_introl eq_refl))))as BaseW;change(sourceBase<=w2n written)in BaseW;
pose proof(authorization_tables_floor e written second hp Pe H)as Floor;
assert(Res:heap_resumes r)by(clear -Good;destruct r as[[| | | |v|tag err|event]|];cbn in *;tauto);
destruct(witness_heap_frontier e t hp r(proj1 Me)Base H ltac:(lia) A Cap Run Res)as(top & Pt & Al & Size);
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Bt & _);
exact(authorization_tables_frame e t written second hp top Pe H Pt Al Size Dom Bt
(fun cell Low High=>Witness e t hp cell r (reached_root _ _) Pe H Low High Run Good)Order).
Qed.
Definition query_sound {F} root(en:state 64 F)written second(allow:funname->bool):=
forall f site args s body ls rt r t,allow f=true ->reached root en site s ->calls_here site f args ->
QJ.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->authorization_tables s written second ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->authorization_tables t written second.

Lemma query_control {F} root(en:state 64 F)written second (allow:funname->bool):
mapped en ->w2n written<=w2n second ->query_sound root en written second allow ->
forall f site args s body ls rt r t,invariant_check pure_statement allow body=true ->
reached root en site s ->calls_here site f args ->QJ.entry_call s f args body ls rt ->
query_layouts body(set_locals ls(dec_clock s))written second ->authorization_tables s written second ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(e:=set_locals ls(dec_clock s))in *;assert(Me:mapped e)by exact Ms.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Enter _ _ (reached_root _ _))as Full.
pose proof(pair_same_data s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
destruct Layout as(Setters & Codes & Witness).
refine(mapped_lexical_check _ e (fun x=>authorization_tables x written second) pure_statement allow Me
(fun x y _=>pair_same_data x y written second Order) _ _ Desc r t Pe Run _).
+ intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(pair_same_data x z written second Order (arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o
(lreach_code _ _ _ _ (proj1 Me) Lex) Ev) D B Live).
+ intros q g xs Allow Call x b loc sh o z Lex Live Ent Ev Flow.
refine(IH g q xs x b loc sh o z Allow(reached_trans _ _ _ _ _ _ Full(lreach_reached _ _ _ _ Lex))Call Ent _ Live Ev Flow).
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Call Ent _ _ (reached_root _ _)) as Child.
split;[intros v V;exact(Setters _ (reached_trans _ _ _ _ _ _ Child V))|split].
* intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Child V)).
* intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Child V)).
+ destruct r;[exact Good|contradiction].
Qed.

Lemma next_query d f:query_check(S d)f=true ->terminal_query f=true \/invariant_check pure_statement(query_check d)(bodyof f)=true.
Proof. exact(proj1(Bool.orb_true_iff _ _)). Qed.
Theorem checked_query_pair {F} root(en:state 64 F)written second depth:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->
query_sound root en written second (query_check depth).
Proof.
intros M Base Order.
assert(Leaves:query_sound root en written second terminal_query).
{ intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
exact(query_leaf_pair s t f args body ls rt r written second (path_mapped _ _ _ _ M At)
(eq_trans(path_base_address _ _ _ _ At)Base) Order Ch Enter Layout Pair Run Good). }
induction depth as[|depth IH];intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
- exact(Leaves _ _ _ _ _ _ _ _ _ Ch At Here Enter Layout Pair Run Good).
- destruct(next_query depth f Ch)as[Leaf|Desc].
+ exact(Leaves _ _ _ _ _ _ _ _ _ Leaf At Here Enter Layout Pair Run Good).
+ pose proof(entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ At)Enter)as Id.
rewrite <-Id in Desc;exact(query_control root en written second (query_check depth) M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good).
Qed.
End QaMC.

Module QbzR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.
Import Qan5 Qyi Qb2 QGR QY Qcr.
Import QcW QhR QanS QZi Qami Q9I Qal2 Qaig.
Import Qaup Qaw7 QaMC QaEV QaA7 QarT Qss QbS QpL QrU Qay Qck QcK QazD.
Definition registered_query_body {F} b(e:state 64 F)written second:=
(forall v,reached b e(function_body guestFn_htab_set)v ->query_setter_registration v written second) /\
(forall v hp a d,reached b e(function_body guestFn_get_code)v ->heap_ptr_at v hp ->
instance_group v hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->code_peer_catalog v written second a d).

Theorem query_gate_layout {F}(start parent gate e:state 64 F)written second f b:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body parent ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate b e ->account_query f=true ->b=bodyof f ->
registered_query_body b e written second ->query_layouts b e written second.
Proof.
intros M Base Root Constants Arena Prefix W Path Q Id (Sets & Codes).
pose proof(lreach_reached _ _ _ _ Prefix)as Begin.
pose proof(reached_trans _ _ _ _ _ _ Begin Path)as Child.
pose proof(reached_trans _ _ _ _ _ _ Root Child)as Source.
split;[|split;[exact Codes|]].
- intros v Visit;apply(registered_query_setter f e v written second Q (path_code _ _ (proj1 M) _ _ Source));
[rewrite <-Id;exact Visit|exact(Sets _ Visit)].
- intros v z hp cell out Visit Pv H Low High E Flow.
pose proof(reached_trans _ _ _ _ _ _ Path Visit)as ToV.
assert(Floor:pointer_property(above_floor(w2n cell+8))v).
{ destruct Pv as(h & a & d & P & _ & Cap & _);unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exists hp;auto. }
refine(initialized_witness_word start parent gate v z written cell out M Base Root Prefix W ToV Low Floor _ E Flow).
exact(witness_decoder_from_arenas start v cell M Base Constants (reached_trans _ _ _ _ _ _ Source Visit) Floor
(fun x V=>Arena _ (reached_trans _ _ _ _ _ _ Child (reached_trans _ _ _ _ _ _ Visit V)))).
Qed.
End QbzR.

Module QbiK.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QY QT Qzy QU QaE QQ Qa2 Qab Qac QJ Quz QxU QaH QMq QN Qar QaJ Qad QaS Qae.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation journal_set := (function_body guestFn_jset).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Definition committed_account_row:=Build_record_table 16 20 24 32.

Theorem commit_jset_reaches_account_setter {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en journal_set s ->
evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->
exists inside last v hp row key value,
reached commit en table_set inside /\evaluate(table_set,inside)=(Some(panSem.Return v),last) /\
state_frame t=state_frame last /\R inside /\reusable_instance_ready inside hp row /\
heap_ptr_at inside hp /\w2n hp<=w2n heap_limit /\
gas_cell inside tx 16=Word(table_address row) /\
has_word inside(strlit "t")(table_address row) /\has_word inside(strlit "key")key /\
has_word inside(strlit "value")value /\
(forall a,w2n heap_limit<=w2n a ->memory inside a=memory s a).
Proof.
intros R Map Layout Before After Log Cap Visit Run.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(runtime_jset_prepares_table_store commit en s t bs pl rows n bo arr tx log builder msg fence first
tab key value ret Map Layout Before After Log Cap T K V Visit Run)
as(inside & last & v & Seen & Eval & End & Live & Table & Key & Value & Old & High).
pose proof(eq_trans(Old 16 ltac:(lia))Field)as Fld.
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
committed_account_row tab Live ltac:(unfold committed_account_row;cbn[tx_rows List.In];tauto)Fld)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;exists inside,last,v,hp,row,key,value;repeat first[assumption|split].
Qed.

Theorem returning_commit_jset_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en journal_set s ->
evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->
memory t a=memory s a.
Proof.
intros Map Layout Before After Log Cap Visit Run High.
destruct(commit_jset_reaches_account_setter en s t bs pl rows n bo arr tx log builder msg fence first
ret Map Layout Before After Log Cap Visit Run)
as(inside & last & v & hp & row & key & value & Seen & Eval & End & _ & Ready & Heap & Fit & _
& Table & Key & Value & Older).
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(reusable_set_high inside last hp row key value v Ready Heap Fit
(path_mapped _ _ _ _ Map Seen)Table Key Value Eval a High).
exact(Older a High).
Qed.
End QbiK.

Module QEh.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=
commit_writer f||arithmetic_reader 10 f||
match fuel with
| O=>false
| S k=>match FLOOKUP guest_table f with
| Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p
| None=>false
end
end.

Local Example commit_control:
checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.

Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Theorem observed_commit_return {F}(en t:state 64 F)(P:state 64 F->Prop) ret:
mapped en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
(forall s z,state_frame z=state_frame s ->P s ->P z) ->
(forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->
P en ->P t.
Proof.
intros Map Run Lift Same Step Start;pose proof(proj1 Map)as Code.
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
apply(Lift v (state_frame v)eq_refl).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step jset u v value(or_introl eq_refl) Visit Eval(Lift (state_frame u)u eq_refl Inv)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step clear_storage u v value(or_intror eq_refl) Visit Eval(Lift (state_frame u)u eq_refl Inv)). }
assert(Callees:forall fuel,returning_frame_calls commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;
cbn[indexed_commit_callee]in Check;
repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[
pose proof(path_code _ _ Code _ _ Visit)as C;
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);
apply(Lift v (state_frame v)eq_refl);exact(Same u v (path_mapped _ _ _ _ Map Visit)
(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B (Lift (state_frame u)u eq_refl Inv))].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP guest_table f)as[[ps [p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee fuel)
IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _
(reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl Start)).
Qed.

Import QbiK Qhq.
Theorem registered_regular_commit_cells {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
commit_rows t tx fence /\reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg Map Key Q Base Room Cover Away Before After IxLo FloorLo J Cap Init Rows Run.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence /\reg s /\forall a,watch a ->memory s a=memory en a).
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (C & R & W);split;[change(commit_rows(state_frame z)tx fence);now rewrite E|split].
- exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte ((S & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(carried_storage_before s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem].
- refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- intros a Wa;rewrite Mem;exact(W a Wa). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval (C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code Visit)as Bind.
destruct(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])
ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]) C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|intros a Wa]];transitivity(memory u a);[|exact(W a Wa)].
destruct(Cover a Wa)as[High|(b & len & O & Fit)];[|exact(Kept b len a O Fit (Away a Wa))].
refine(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value a
Map _ Before After _ _ Visit Eval High).
+ exact(runtime_table_restriction u bs tx msg fence first owns _ (fun b len B=>Base b len(or_introl B))(proj1 R)).
+ rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto].
+ rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
- pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B (conj C(conj R W))). }
exact(observed_commit_return en t P ret Map Run Lift Same Writers (conj Rows(conj Init(fun _ _=>eq_refl)))).
Qed.

Theorem registered_regular_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
commit_rows t tx fence /\reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg M Key Query Included Room Cover.
exact(registered_regular_commit_cells en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Key Query Included Room (fun a W=>or_intror(Cover a W))).
Qed.
End QEh.

Module QaLd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Quf Qyi Qcr Qar Qbj QaX Qam Qhx QU QaA Qae Qad QxD QY QQ QJ QGR Qgf Qb2 Qbw Qa4 Qpy QOD Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QkB Qg4 QaH Qtk Qag Qac QjZ QN QJ Qjm Qeh Qaf.
Import lemmas.
Import QakZ QaQ Qbe Qa2 QaD QaJ QaS Qaw Qajs Qpy Qnb Qqr Qc8.

Import QRp QbR QcC QhN QaO Qcv Qan Qsb Qf2 QgR QaP Qc2 Qax Qbc QgY QlY Qa7 Qab Qaa QJ.

Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Example commit_frontier_checks:check_marks [] commit_body=true /\writes_other_heap commit_body=true /\
excludes_site mem_init_mark after_memory_init commit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QEh Qdw Qcs Qfx QaE QMN Qas QZ Qd5 QPY Qaw QY Qbl Qbn QcT QaQ.
Definition commit_registration {F}(en:state 64 F)written second:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key,
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
QPY.commit_rows en tx fence /\has_word en(strlit "addr")key /\owned_query 20 owns key /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
w2n msg+176<=w2n packet /\creation_journal_names en log /\creation_journal_bounds bs tx log bo arr floor /\
w2n log+journal_bytes<=w2n written /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.

Theorem commit_preserves_pair {F}(en t:state 64 F)written second rv:
mapped en ->w2n written<=w2n second ->
authorization_tables en written second ->commit_registration en written second ->
evaluate(commit_body,en)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros M Order Pair Reg Run;destruct Pair as(hp & a & d & H & A & Cap & Group).
destruct(Reg hp a d H Group)as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & msg & fence & first
& packet & stop & owns & key & R & Rows & Key & Owned & Included & Room & (J & JC) & Bounds & Before & Cover).
destruct Bounds as(BL & LB & BA & AT & AF).
set(watch:=fun cell=>exists row c k,List.In row [auth_row written a;auth_row second d] /\
instance_segments row c k /\contained_word c k cell).
assert(Protected:forall cell,watch cell ->exists b len,owns b len /\contained_word b len cell).
{ intros cell(row & c & k & I & Seg & (Lo & Hi));destruct(Cover row I c k Seg)as(b & len & O & L & U).
exists b,len;split;[exact O|unfold contained_word;lia]. }
assert(Away:forall cell,watch cell ->~(w2n log<=w2n cell<w2n log+journal_bytes)).
{ intros cell(row & c & k & I & Seg & (Lo & Hi)).
pose proof(proj1(instance_span en hp row c k (proj1(proj1 Group row I)) Seg))as Low.
destruct I as[<-|[<-|[]]];cbn [auth_row table_address]in Low;lia. }
destruct(registered_regular_commit en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key rv
M Key Owned Included Room Protected Away BL ltac:(lia) ltac:(lia) ltac:(lia) J JC R Rows Run)as(_ & (Final & _) & Keep).
destruct commit_frontier_checks as(Mark & Pure & No).
destruct Final as(top & os & fs & ws0 & Ptr & Al & Max & _).
assert(Init:allocated_through(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(resuming_marked_heap_floor _ _ _ _ _ (proj1 M) Mark Pure No Init Run Logic.I)as(h & P & Size).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);apply(group_data_frame en t hp top _ _ Group(proj1 Size) D B).
intros row c k cell I Seg In;apply Keep;exists row,c,k;auto.
Qed.
End QaLd.

Module QaSB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.
Import Qan5 Qyi Qb2 QGR QY Qcr.
Import QcW QhR QZi Qami Q9I Qal2 Qaig.
Import QazD QarT Qab4 Qrn Qpy QjC QpA Qa4 Qss Qcv QaP.
Import Qaw7.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Import QaG1 Qbk QaMC QaLd Qid QOD.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Example authorization_getter_check:invariant_check pure_statement(query_check 5)getter=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returned_getter_pair {F}(en t:state 64 F)written second rv:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->authorization_tables en written second ->
query_layouts getter en written second ->evaluate(getter,en)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros M Base Order Pair (Sets & Codes & Witness) Run.
refine(mapped_lexical_check getter en (fun v=>authorization_tables v written second) pure_statement(query_check 5) M
(fun x y _=>pair_same_data x y written second Order) _ _ authorization_getter_check _ t Pair Run Logic.I).
- intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(pair_same_data x z written second Order(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o
(lreach_code _ _ _ _ (proj1 M)Lex)Ev) D B Live).
- intros q f xs Ch Here x b ls rt o z Path Live Ent E Flow;pose proof(lreach_reached _ _ _ _ Path)as Visit.
refine(checked_query_pair getter en written second 5 M Base Order f q xs x b ls rt o z Ch Visit Here Ent _ Live E Flow).
pose proof(call_lift _ _ _ _ _ _ _ _ _ Visit Here Ent _ _ (reached_root _ _))as Enter.
split;[intros v V;exact(Sets _ (reached_trans _ _ _ _ _ _ Enter V))|split].
+ intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Enter V)).
+ intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Enter V)).
Qed.

Definition nonce_family:=Eval vm_compute in grow_preparation 14 [strlit "increment_nonce"].
Definition nonce_member f:=existsb(fun k=>bool_decide(f=k))nonce_family.
Example nonce_avoids_evm:forallb(excluded_entry raises_evm nonce_member)(functions guestAst)=true /\excludes_site raises_evm nonce_member nonce=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem nonce_preserves_pair {F}(en t:state 64 F)written second r:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->authorization_tables en written second ->
(forall x,reached nonce en getter x ->query_layouts getter x written second) ->
(forall x,reached nonce en commit x ->commit_registration x written second) ->
evaluate(nonce,en)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros M Base Order Pair Get Commit Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(returning_increment_nonce_frame en t rv (fun v=>authorization_tables v written second) M Pair _ _ _ _ _ Run).
+ intros x z E;change(authorization_tables (state_frame x) written second ->authorization_tables (state_frame z) written second);now rewrite E.
+ intros x z v At Live E;exact(returned_getter_pair x z written second v (path_mapped _ _ _ _ M At)
(eq_trans(path_base_address _ _ _ _ At)Base) Order Live (Get x At) E).
+ intros x At(h & a & d & H & A & Cap & _);eauto.
+ intros x z h top At Live Fr.
refine(authorization_tables_frame x z written second h top Live (table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr)
(table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr)
(table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi) Order).
+ intros x z v At Live E;exact(commit_preserves_pair x z written second v (path_mapped _ _ _ _ M At)Order Live (Commit x At)E).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (nonce,en)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach _ _ (proj1 nonce_avoids_evm) nonce en _ _ (proj1 M)(proj2 nonce_avoids_evm) At)as Bad;discriminate Bad.
Qed.
End QaSB.

Module Qcmb.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qd5 Qhq.
End Qcmb.

Module Q1H.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qd5 Qhq.
Import QavS Qd4 Qb2 QAU.
Lemma linked_journal_target {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s h ->heap_ptr_at t top ->
w2n h<=w2n top ->owns log journal_bytes ->List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word dst ->linked_transaction_target s dst ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t h log ->
linked_transaction_target t dst.
Proof.
intros(hp & os & fs & ws & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) H T Span Own Member Field Strong Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as <-.
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(Addr:table_address q=dst)by(congruence).
pose proof(Strong hp q Hp Addr Rq)as Ready.
assert(After:truncate_row t top q).
{ eapply raise_row_bound;[|exact Span].
apply(truncate_row_segments s t hp q (conj Rq Ready) Dom Byte).
intros b len a Seg [Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold segment_apart in Far;lia. }
intros p row Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as <-.
assert(row=q)by(apply(reusable_address_unique t top top row q Item (proj1 After));congruence).
subst row;exact(proj2 After).
Qed.
End Q1H.

Module QaO2.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qcmb Qd5.
Import Q1H QavS QaET.
Theorem registered_mutable_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
~List.In(record_offset spec)[8;24;40;56] ->linked_transaction_target s dst ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->reg s ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg Ms Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Member Off Slot Mut Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(returning_jset_writer jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value (reached_root _ _) Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Jown Nm Dom Byte Write)as Ren.
assert(Strong:linked_transaction_target en dst).
{ exact(linked_journal_target s en bs tx msg fence first owns h top spec dst log (proj1 R) Ptr Top (proj1 Span)
Jown Member Slot Ready Dom Byte Write). }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(registered_transaction_linked_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base (path_mapped _ _ _ _ Ms Visit) Ren Member Mut Strong Field (proj1 Query)(proj2 Query) T K V Exec)as(_ & RF & Cells).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(state_frame t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End QaO2.

Module QcRp.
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
Import Qajr QagT Qbw Qa2 Qbj QaX Qar QaH Qbh Qeh Qbx QaD Qae QT QU QQ QN Qga Q7l Qac QaJ Qan QaS QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qanh QVt Qvq Qdj Qg9.
Import Qat6 Qaj6 QaeD.
Import QUH QOl QuV.
Import QqW Qq5 Qa7 QgO QarH.
Import Permutation.
Import QarI QakT Qdt QdA.
Import Qac8 Qal0 Qeh QcF.
Import lemmas.
Import Qeb QZt Qpd Qdt Qcg.
Import Qhr Qfx QaE Qagz Qb4 QY QaG.

Import QwR.
Import QAY Qb2 QYP Qj4 QkQ.
Import QoW Qoy QlT Q0p QRF Qjz QwG Q14.
Import QakU Qhw Qd4 QAU Qg4 Qab.
Import QsM Qjm.
Import QA8 QyX QaOb.
Import QbQ QaA QxA.
Import QaGs QayY.

Import QaOc.
Import Qau8 Q8l Q09 QMy Qcf QbR QcC Qax QgR QaP QG.
Import QtD QaGu.
Import Qrt Qke QfE.
Import QAZ QcS QzP.
Import QauS Qcbh Qani QaFs Qbl QdL Qag QaQ Qbb Qbv Qah.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f || bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true /\
FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst arithmetic_reader.
Import QaAG QAj QaBX QbQ7 QL9 Qa0i Qb3f Qxp QaRx QanA Qy5 QwI Qwe.
End QcRp.

Module Qa0r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qad Qae QbE Qaq QZ Qgh QcS Qa9 Qar Qam Qb2 Qd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_key_child_rows {F}(s t:state 64 F) floor child a b buf ret :
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=scratchStart ->
(forall r, r=a \/ r=b ->forall base len,instance_segments r base len ->segment_apart buf 64 base len) ->
frame_record child ->child_access_rows s floor child a b ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->child_access_rows t floor child a b.
Proof.
intros C Buf High ApartBuf (Low & End & _) (Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
destruct(storage_key_range s t buf ret C Buf ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia) Run)as(_ & W).
assert(P:forall r,(r=a \/ r=b) ->truncate_row s floor r ->truncate_row t floor r).
{ intros r Bound R;apply(truncate_row_segments s t floor r R D Bt).
intros base len addr Seg (Lo & Hi);specialize(ApartBuf r Bound base len Seg);unfold segment_apart in ApartBuf;apply W;lia. }
assert(H:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply W;right;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold child_access_rows;rewrite !H by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a (or_introl eq_refl) Ra)(conj(P b (or_intror eq_refl) Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qa0r.

Module QaA8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qad Qae QbE Qaq QZ Qgh QcS Qa9 Qar Qam Qb2 Qd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaJ QbL QY QaQ QqM Qbw QaD Qa2 Qaf.
Lemma owned_segments_apart_child_rows {F}(s:state 64 F)bs tx msg fence first owns child floor a b:
runtime_tables_owning s bs tx msg fence first owns ->child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
forall r, r=a \/ r=b ->forall buf count base len, owns buf count ->instance_segments r base len ->segment_apart buf count base len.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) C Ac St.

inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(reusable_address_unique s floor h a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor h b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

intros r [->| ->] buf n base len Own Seg.
- rewrite Aeq in Seg;exact(proj2(proj1 Group account Ia) buf n base len Own Seg).
- rewrite Beq in Seg;exact(proj2(proj1 Group storage Ib) buf n base len Own Seg).
Qed.
Import Qa0r.
Theorem owned_storage_key_child_rows {F}(s t:state 64 F) bs tx msg fence first owns child floor a b buf ret :
runtime_tables_owning s bs tx msg fence first owns ->owns buf 64 ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
frame_record child ->child_access_rows s floor child a b ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->child_access_rows t floor child a b.
Proof.
intros Group Own Ac St C B Fr Rows Run.
pose proof Group as(h & os & fs & ws & Hp & Al & Limit & Bs & Tx & Fence & Top & First & Gb & Gt & Or & Tr & Wr & Gr & Unique & Bounds).
pose proof(Bounds buf 64 Own)as(_ & _ & End).
apply(storage_key_child_rows s t floor child a b buf ret C B);[change(w2n heap_limit)with scratchStart in Limit;lia| |exact Fr|exact Rows|exact Run].
intros r One base len Seg;exact(owned_segments_apart_child_rows s bs tx msg fence first owns child floor a b Group Rows Ac St r One buf 64 base len Own Seg).
Qed.
End QaA8.

Module QaCu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qad Qae QbE Qaq QZ Qgh QcS Qa9 Qar Qam Qb2 Qd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qbh QaQ QaA8 QzQ Qfx QaE QaX QqB.
Theorem journal_prefix_child_rows {F}(s t:state 64 F)bs tx msg fence first owns child floor a b hp top log:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->owns log journal_bytes ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
frame_record child ->child_access_rows s floor child a b ->w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp top log ->child_access_rows t hp child a b.
Proof.
intros Group Ptr Own Ac St (Low & End & Al) Rows Limit Dom Byte Frame.
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
pose proof Group as(h & os & fs & ws & H & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds log journal_bytes Own)as(_ & _ & LogEnd).
destruct At as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(P:forall r,(r=a \/ r=b) ->truncate_row s hp r ->truncate_row t hp r).
{ intros r One R;apply(truncate_row_segments s t hp r R Dom Byte).
pose proof R as((Base & Width & Wide & Rep) & _);intros base len addr Seg (Lo & EndWord).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
pose proof(owned_segments_apart_child_rows s bs tx msg fence first owns child floor a b Group Rows Ac St r One log journal_bytes base len Own Seg)as Sep.
unfold segment_apart in Sep;apply Frame;[left;lia|lia]. }
assert(C:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Frame;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Hi,Limit;[right;lia|lia]. }
unfold child_access_rows;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a (or_introl eq_refl) Ra)(conj(P b (or_intror eq_refl) Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QaCu.

Module QaGz.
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
Import QQ Qaj QaD Qcg QQ9 Qaf QaU Qat QZ Qag Qbl Qf8 QT QN QCE Qba QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJ QG Qaa Qsh QcM Qbt Qac QaM Qau QaY.
Import Qauj Qbx Qcu QFa QaL Qao QaA QaU Qa0.
Import Qoi QaE QaG QZ Qae QaI.
Import Qjj Quy.
Import QoG QaB.
Import Qey Qfo QlJ Qaoj Qad Qhl QcS Qa9 QaEN.

Import Qfx Q06 Qbp.
Import Qass QcA.
Import alignment.
Import Qhr Qbbc QBQ.
Definition journal_delete_call:=Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]:prog 64.
Theorem returning_jdel_writer_frame {F} root(start s t:state 64 F)hp log tab key n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
reached root start (function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en fin rv next,reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros M H Fit Bound J Cap T K N At Run.
destruct(jdel_publication_layout root start s t hp log ret M H Fit Bound J Cap At Run)
as[Same|(z & last & next & Site & Pub & Frame & Al & Size & G & D & B & Mem & L)];[left;exact Same|right].
destruct(returning_sequence journal_increment (Seq journal_delete_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_delete_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_delete_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),T,K in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached root start(function_body guestFn_htab_del)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next;refine(conj SiteEn(conj Ev(conj Frame(conj eq_refl(conj eq_refl(conj Al(conj Size(conj _(conj D(conj B Mem)))))))))).
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End QaGz.

Module QaXH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qad Qae QbE Qaq QZ Qgh QcS Qa9 Qar Qam Qb2 Qd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qbh QaQ QaA8 QzQ Qfx QaE QaX QqB.
Import QaCu QQ QJ Qaf Qab Qaa Qac QAs Qhr QaGz QazW QaRy QwI Qrt.
Import QaH QN2 Qeh.
Section Journal.
Context {F}(s t:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(child tab hp log:word 64)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:frame_record child.
Hypothesis Group:runtime_tables_owning s bs tx msg fence first owns.
Hypothesis Ptr:heap_ptr_at s hp.
Hypothesis Own:owns log journal_bytes.
Hypothesis Ac:load_table(memory s)child 168=load_table(memory s)msg 152.
Hypothesis St:load_table(memory s)child 176=load_table(memory s)msg 160.
Hypothesis J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Hypothesis Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Hypothesis T:has_word s(strlit "t")tab.
Context (floor:word 64)(a b row:table_instance).
Hypothesis Seed:child_access_rows s floor child a b.
Hypothesis Target:table_address row=tab.
Hypothesis Ready:reusable_instance_ready s hp row.
Hypothesis ApartA:apart_from(instance_segments a)row.
Hypothesis ApartB:apart_from(instance_segments b)row.
Hypothesis ApartLog:apart_from(fun p size=>p=log /\size=journal_bytes)row.
Local Lemma journal_live_limits:w2n hp<=w2n heap_limit /\w2n log+journal_bytes<=dimword 64.
Proof.
destruct Group as(h & os & fs & ws & H & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;pose proof(Bounds log journal_bytes Own)as(_ & _ & Bound);pose proof(w2n_lt hp);lia.
Qed.
Local Lemma write_prepared_rows en last rv top count:
mapped en ->has_word en(strlit "t")tab ->w2n hp<=w2n top<=w2n heap_limit ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord count) ->
memaddrs en=memaddrs s ->be en=be s ->journal_write_frame s en hp top log ->
((exists k v,has_word en(strlit "key")k /\has_word en(strlit "value")v /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),last)) \/
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),last)) ->child_access_rows last hp child a b.
Proof.
intros Mapped Tab (Grow & Hi) G D B W E.
pose proof(journal_prefix_child_rows s en bs tx msg fence first owns child floor a b hp top log Group Ptr Own Ac St Fr Seed Hi D B W)as R.
pose proof(journal_prefix_reusable_row s en hp top log row Ready ApartLog Grow D B W)as Live.
assert(H:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
rewrite <-Target in Tab;exact(rollback_table_child_rows en last hp top child a b row rv R Fr Grow Live ApartA ApartB H Hi Mapped Tab E).
Qed.
Theorem prepared_jset_child_rows key value:has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->child_access_rows t hp child a b.
Proof.
intros Key Value Run;destruct journal_live_limits as(Fit & Bound).
destruct(returning_jset_writer_frame _ s s t hp log tab key value ret M Ptr Fit Bound J Cap T Key Value(reached_root _ _)Run)as(en & last & rv & top & n & At & E & Frame & _ & Tab & K & V & _ & Size & _ & G & D & B & W).
apply(rollback_rows_same_heap last t hp child a b(f_equal (@memory _ _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)).
apply(write_prepared_rows en last rv top _ (path_mapped _ _ _ _ M At)Tab Size G D B W);left;exists key,value;auto.
Qed.


End Journal.
End QaXH.

Module Qcmc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qad Qae QbE Qaq QZ Qgh QcS Qa9 Qar Qam Qb2 Qd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qbh QaQ QaA8 QzQ Qfx QaE QaX QqB.
Import QaCu QQ QJ Qaf Qab Qaa Qac QAs Qhr QaGz QazW QaRy QwI Qrt.
Import QaH QN2 Qeh.
Import QaXH QaIH QBg QoW QbL QtD.


Section JournalEntry.
Context {F}(s t:state 64 F)(bs tx hp log buf msg fence first child tab kind:word 64)(outer:table_instance)(rows:list table_instance)(owns:word 64->N->Prop)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:frame_record child.
Hypothesis Group:runtime_tables_owning s bs tx msg fence first owns.
Hypothesis Tx:owns tx 72.
Hypothesis Log:owns log journal_bytes.
Hypothesis Reg:forall r,List.In r rows ->forall b n,instance_segments r b n ->owns b n.
Hypothesis Dir:transaction_storage_directory s tx hp log buf outer rows.
Hypothesis Ac:load_table(memory s)child 168=load_table(memory s)msg 152.
Hypothesis St:load_table(memory s)child 176=load_table(memory s)msg 160.
Hypothesis Known:known_journal_table s tx(table_address outer)rows tab kind.
Hypothesis T:has_word s(strlit "t")tab.


End JournalEntry.
End Qcmc.

Module QaY4.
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
Import Qrj.
Import Qaw Qbn.
Import Qco.
Import QkN Qjm QuG Qia QaH Qbh Qeh Qb5 Qg0 Qn8 ProtectedGlobal Qah.
Import QL5 QwG QJc Qcg Qlz Qb2.
Import Qaq QbL Qgh QaAc QbE.
Import QaQ QzQ Qani Qab QqB.
Import QaYU.
Theorem destroy_mark_child_rows {F}(start s t:state 64 F)bs tx msg fence first owns child ret:
mapped start ->reached(function_body guestFn_destroy_storage) start(function_body guestFn_htab_set)s ->
runtime_tables_owning s bs tx msg fence first owns ->frame_record child ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
nested_child_rows s child -> evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->nested_child_rows t child.
Proof.
intros M Visit Group Fr Ac St (floor & a & b & Bound & Rows) Run.
pose proof Group as(hp & os & fs & ws & Ptr & Al & Lim & Bs & Tx & Fence & Top & First & Gb & Ts & O & T & W & Gr & Unique & Bounds).
destruct(clear_storage_set_operands start s tx(proj1 M)Visit Ts)as(tab & addr & _ & Field & Tab & Key & Val).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
exists hp,a,b;split;[exact Bound|].
apply(owned_nonwarm_set_child_rows s t bs tx msg fence first owns child hp a b transaction_fields (Build_record_table 24 52 56 32) tab addr (n2w 1) ret Group Ptr At Fr Ac St);[discriminate|unfold owner_rows,tx_rows;cbn;tauto|exact Field|exact(path_mapped _ _ _ _ M Visit)|exact Tab|exact Key|exact Val|exact Run].
Qed.
End QaY4.

Module QcRq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdL QJ Qac Qag Qbl Qaf QN QT.

Open Scope N_scope.

Local Definition set_body:=function_body guestFn_set_account.
Local Definition delete_storage_body:=function_body guestFn_destroy_storage.
Local Definition destroy_body:=function_body guestFn_destroy_account.
Local Definition commit_body:=function_body guestFn_modify_state_commit.

Local Definition account_writes f:bool:=
bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=
account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.

Local Example commit_control_checked:
checked_frame_control (fun _=>false)account_writes destroy_body=true /\
checked_frame_control (fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_leaf_declarations:
FLOOKUP guest_table(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP guest_table(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.

Import QqB QeX.
Section Rows.
Context {F}(s t:state 64 F)(child:word 64)(ret:panSem.v 64).
Local Abbreviation P:=(fun u:state 64 F=>nested_child_rows u child).
Hypothesis C:code s=guest_table.
Hypothesis Leaves:forall b en last rv,
(b=set_body \/ b=delete_storage_body) ->reached commit_body s b en ->evaluate(b,en)=(Some(panSem.Return rv),last) ->
P en ->P last.


End Rows.
End QcRq.

Module Qcy5.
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
Import QY Qaj QU QN QT QJ QoG Quy QanA QoW Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ QakU QRF Qb2 Qj4 QkQ Qjz Qcg Qae QZ QaG Qac8 Qab Qad Qhw Qac QlT Qbj Qa2.
Import Qbh QaBt QAZ QtD Qah Qrt Qjm Qke QPj Qi4 QfE Qbb QAU Qd4.
Import QaIG QAt Qy5 QaE QiL QaFs.
Import QCt QaMy QatP QBx QaZ ProtectedGlobal Qhl.
Import QCA QcM Qaf QaA.
Import QCl QBg QawW Qam Qaa.

Import QCQ Qxp.
Import QAw.

Import QaJ QaD.

Import QAj Qbs.

Import Qazx.

Import QaRx Qa0j.

Import QaUE QaWo Qa2S Qa1I QaTG.


Import Qwe QwI Qajs QaQ QaS QaX.
Import Qa73 Qa0i QaAG Qa5t.
Import Parameters.
Import Qa6U QCz QyX QwR Qrt QtD Qa9q QaH Qbx QiM Qah.
Import Qa6V Qass.
Import Qbbd.
Import Qau8 Qbnu QbkK QbkL QbkM QbkN QaGu Qbnv.
Import Qql QfE.
Import QpR QbzC Qbiy QxA QayY QaGs.
Import QaP Q8l QMy QEx QaQH Qcf QG.
Import Qfx QAZ QauS Qhr QBg.
Import QbL6 QaBX Qclx Qcly QN2 QsM.
Import QaGz Qia Qag.
Theorem external_jdel_directory {F}(s t:state 64 F)tx hp log buf outer rows n tab addr ret:
mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_storage_directory s tx hp log buf outer rows ->rollback_history_at s tx hp log outer rows n ->
has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
known_journal_table s tx(table_address outer)rows tab hp ->external_rollback_target s tx hp log outer rows ->
ordered_journal_updates(function_body guestFn_jdel)s log ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top c,w2n hp<=w2n top /\(c=n \/w2n c=w2n n+1) /\transaction_storage_directory t tx top log buf outer rows /\rollback_history_at t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K Good(r & Target & Ready & Apart)U Run.
unfold has_word in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_ & _ & _ & _ & H & Fit & Log & Limit & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & BE & _).
destruct(returning_jdel_writer_frame _ s s t hp log (table_address r) addr n ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit T K (proj1 Hist)(reached_root _ _)Run)
as[Same|(en & fin & rv & next & At & Ev & Exit & Te & Ke & Al & Size & G & Dom & Byte & Mem)].
- pose proof(f_equal snd Same:globals t=globals s)as Names;pose proof(f_equal fst Same:memory t=memory s)as Memory.
assert(Final:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Names;exact H).
assert(Dt:transaction_storage_directory t tx hp log buf outer rows).
{ apply(transaction_storage_directory_frame s t tx hp hp log buf outer rows D End Final(proj1(proj2(proj2(proj2 D)))) ltac:(lia));[intros;rewrite Names;reflexivity|exact Domain|exact BE|intros;rewrite Memory;reflexivity]. }
destruct(external_journal_history true s t tx hp hp log buf outer rows n (table_address r) addr ret M End Low D Hist T K Good U Run Final ltac:(intros;rewrite Memory;reflexivity))as(c & Choice & Last).
exists hp,c;exact(conj(N.le_refl _) (conj Choice(conj Dt Last))).
- destruct(journal_prefix_directory s en tx hp next log buf outer rows (n+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir & Words).
assert(Re:reusable_instance_ready en next r).
{ refine(journal_prefix_reusable_row s en hp next log r Ready _ (proj1 Size) Dom Byte Mem).
intros b len d k Own Seg;exact(Apart b len d k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(external_rollback_table en fin tx next log buf outer rows rv Dir Tx ltac:(lia) Low ltac:(lia) Me (ex_intro _ r(conj Te(conj Re Apart)))(or_intror Ev))as(top & Grow & Done & _).
pose proof(transaction_directory_same_frame fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_ & _ & _ & _ & Ht & _).
assert(Word:forall a,contained_word tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal (@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(runtime_delete_writes en fin r next rv Re (proj1 Me)Te Ev).
intros(b & len & Seg & L & R);pose proof(Apart tx 72 b len (or_introl(or_introl(conj eq_refl eq_refl)))Seg)as Gap;unfold segment_apart in Gap;unfold contained_word in Cell;lia. }
destruct(external_journal_history true s t tx hp top log buf outer rows n (table_address r) addr ret M End Low D Hist T K Good U Run Ht Word)as(c & Choice & Last).
exists top,c;split;[lia|exact(conj Choice(conj Dt Last))].
Qed.
End Qcy5.

Module Qbp4.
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
Import QY Qaj QU QN QT QJ QoG Quy QanA QoW Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ QakU QRF Qb2 Qj4 QkQ Qjz Qcg Qae QZ QaG Qac8 Qab Qad Qhw Qac QlT Qbj Qa2.
Import Qbh QaBt QAZ QtD Qah Qrt Qjm Qke QPj Qi4 QfE Qbb QAU Qd4.
Import QaIG QAt Qy5 QaE QiL QaFs.
Import QCt QaMy QatP QBx QaZ ProtectedGlobal Qhl.
Import QCA QcM Qaf QaA.
Import QCl QBg QawW Qam Qaa.

Import QCQ Qxp.
Import QAw.

Import QaJ QaD.

Import QAj Qbs.

Import Qazx.

Import QaRx Qa0j.

Import QaUE QaWo Qa2S Qa1I QaTG.


Import Qwe QwI Qajs QaQ QaS QaX.
Import Qa73 Qa0i QaAG Qa5t.
Import Parameters.
Import Qa6U QCz QyX QwR Qrt QtD Qa9q QaH Qbx QiM Qah.
Import Qa6V Qass.
Import Qbbd.
Import Qau8 Qbnu QbkK QbkL QbkM QbkN QaGu Qbnv.
Import Qql QfE.
Import QpR QbzC Qbiy QxA QayY QaGs.
Import QaP Q8l QMy QEx QaQH Qcf QG.
Import Qfx QAZ QauS Qhr QBg.
Import QbL6 QaBX Qclx Qcly QN2 QsM.
Import QaGz Qia Qag.
Import Qcbi Qcy5 QaIH Qbgs Qa6T.
Import Qbp.
Import list.

Lemma reached_journal_argument_words {F}(deleting:bool)(start s:state 64 F):
let body:=if deleting then function_body guestFn_jdel else function_body guestFn_jset in
code start=guest_table ->reached QG.entry_call start body s ->
exists tab key,has_word s(strlit "t")tab /\has_word s(strlit "key")key /\
(deleting=false ->exists val,has_word s(strlit "value")val).
Proof.
intros body C At.
assert(Kind:body=function_body guestFn_jset \/body=function_body guestFn_jdel)by(destruct deleting;auto).
destruct(reached_journal_target_origin start s body C Kind At)
as(k & f & x & xs & caller & ls & rt & Path & N & _ & (vs & Args & Lookup & Tick) & ->).
unfold journal_name in N;apply Bool.orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Path)in Lookup.
- assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as Ebody Els Ert;subst ls|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? V Rest3];subst.
inversion Rest3;subst.
destruct(shaped_one a(eq_sym A))as(tab & ->).
destruct(shaped_one b(eq_sym B))as(key & ->).
destruct(shaped_one c(eq_sym V))as(value & ->).
exists tab,key;split;[reflexivity|split;[reflexivity|intro;exists value;reflexivity]].
- assert(D:FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as BodyEq Els Ert;subst ls|discriminate Lookup].
assert(Del:deleting=true)by(destruct deleting;[reflexivity|discriminate BodyEq]).
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2;subst.
destruct(shaped_one a(eq_sym A))as(tab & ->).
destruct(shaped_one b(eq_sym B))as(key & ->).
exists tab,key;split;[reflexivity|split;[reflexivity|discriminate]].
Qed.
End Qbp4.

Module Qcmd.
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
Import Qajr QagT Qbw Qa2 Qbj QaX Qar QaH Qbh Qeh Qbx QaD Qae QT QU QQ QN Qga Q7l Qac QaJ Qan QaS QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qanh QVt Qvq Qdj Qg9.
Import Qat6 Qaj6 QaeD.
Import QUH QOl QuV.
Import QqW Qq5 Qa7 QgO QarH.
Import Permutation.
Import QarI QakT Qdt QdA.
Import Qac8 Qal0 Qeh QcF.
Import lemmas.
Import Qeb QZt Qpd Qdt Qcg.
Import Qhr Qagz Qb4 QY QaG.

Import QwR.
Import QAY Qb2 QYP Qj4 QkQ.
Import QoW Qoy QlT Q0p QRF Qjz QwG Q14.
Import QakU Qhw Qd4 QAU Qg4 Qab.
Import QsM Qjm.
Import QA8 QyX QaOb.
Import QbQ QaA QxA.
Import QaGs QayY.

Import QaOc.
Import Qau8 Q8l Q09 QMy Qcf QbR QcC Qax QgR QaP QG.
Import QtD QaGu.
Import Qrt Qke QfE Qah Qbb.
Import QAZ Qyc QtO Qau.
Import QaQ QaSx QbN Qbe Qa3.

Import QBg QaJ Q80 Qaw QaE QaD QaS.

Import Qa6T Qajs Qan.

Import QwI Qbgs QjU QL9 QaV Qbp.
Import Qa0i Qxp QaAG Qfx QiL QoG.
Lemma journal_set_table_argument {F}(s:state 64 F)f x xs ls rt:
code s=guest_table ->journal_name f=true ->QJ.entry_call s f(x::xs)(function_body guestFn_jset)ls rt ->
f=strlit "jset" /\exists tab,has_word(set_locals ls(dec_clock s))(strlit "t")tab /\eval s x=Some(ValWord tab).
Proof.
intros C Name(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval s)(x::xs)=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s x)as[v|]eqn:E in Args;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)xs)as[tail|]in Args;[|discriminate Args];injection Args as <-.
unfold journal_name in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f;unfold lookup_code in Lookup;rewrite C in Lookup.
- assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool eqn:G in Lookup;[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in G as(_ & Types);apply bool_decide_spec in Types;inversion Types as[|a b aa bb Sh Rest];subst.
destruct(shaped_one v(eq_sym Sh))as(tab & ->);split;[reflexivity|exists tab;destruct tail as[|a [|b rest]];split;congruence || reflexivity].
- assert(D:FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;discriminate Lookup.
Qed.
End Qcmd.

Module QcRr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panLang.
Import Ast.
Import QN QT QU Qad Qae QbE Qaq QZ Qgh QcS Qa9 Qar Qam Qb2 Qd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qbh QaQ QaA8 QzQ Qfx QaE QaX QqB.
Import QaCu QQ QJ Qaf Qab Qac QAs Qhr QaGz QazW QaRy QwI Qrt.
Import QaH QN2 Qeh.
Import QaXH QaIH QBg QoW QbL QtD.
Import Qcmc QG Qbp4.
Import Qa6T Qbx Qaa Qbgs Qcmd QEx QaFs.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[journal_table_field off;key;value]).
End QcRr.

Module Qay2.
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
Import Qajr QagT Qbw Qa2 Qbj QaX Qar QaH Qbh Qeh Qbx QaD Qae QT QU QQ QN Qga Q7l Qac QaJ Qan QaS QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qanh QVt Qvq Qdj Qg9.
Import Qat6 Qaj6 QaeD.
Import QUH QOl QuV.
Import QqW Qq5 Qa7 QgO QarH.
Import Permutation.
Import QarI QakT Qdt QdA.
Import Qac8 Qal0 Qeh QcF.
Import lemmas.
Import Qeb QZt Qpd Qdt Qcg.
Import Qhr Qfx QaE Qagz Qb4 QY QaG.

Import QwR.
Import QAY Qb2 QYP Qj4 QkQ.
Import QoW Qoy QlT Q0p QRF Qjz QwG Q14.
Import QakU Qhw Qd4 QAU Qg4 Qab.
Import QsM Qjm.
Import QA8 QyX QaOb.
Import QbQ QaA QxA.
Import QaGs QayY.

Import QaOc.
Import Qau8 Q8l Q09 QMy Qcf QbR QcC Qax QgR QaP QG.
Import QtD QaGu.
Import Qrt Qke QfE.
Import QAZ QcS QzP.
Import QauS Qcbh Qani QaFs Qbl QdL Qag QaQ Qbb Qbv Qah.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Import QaAG QAj QaBX QbQ7 QL9 Qa0i Qb3f Qxp QaRx QanA Qy5 QwI Qwe.
Import QcRp Qcmc QaY4 QaA8 QqB Qgh QbE Qaq.
Import QcRq Qaa QG.
Import alignment.
Import QpR Qhw QAZ QPp QzQ.
Import QaZ Qbs Qbg QcRr Qa6T Qhj QaB Qmd QkS Qat.
Import lemmas.
Definition code_slice_set:prog 64:=panLang.Call(Some(None,None))(strlit "jset")[journal_table_field 48;Var Local(strlit "h");Var Local(strlit "sl")].
Definition code_slice_stores:prog 64:=Seq(Store(Var Local(strlit "sl"))(Var Local(strlit "code")))
(Seq(Store(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")))code_slice_set).
Definition code_slice_install:prog 64:=DecCall(strlit "sl")One(strlit "alloc")[Const(n2w 16)]code_slice_stores.
Local Lemma scalar_descriptor_store {F}(s t:state 64 F) de ve addr word:
eval s de=Some(ValWord addr) ->eval s ve=Some(ValWord word) ->evaluate(Store de ve,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall p,p<>addr ->memory t p=memory s p.
Proof.
intros D V E;pose proof(store_scalar_other s t de ve addr (panSem.Word word) D V E)as W.
destruct(store_step de ve s t None E)as[(X & _)|(_ & d & v & m & _ & _ & _ & ->)];[discriminate X|exact(conj eq_refl(conj eq_refl W))].
Qed.
End Qay2.

Module QDT.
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
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qvk.
Import QgU QeN QcY.
Import QqB QdL QeX Qdj QxG Qah Qcm.
Import QJj QxC QjD QMg Qbg Qbs.
Import Qb5 QJf Qbo ProtectedGlobal QaW Qaj.
Import Qad QI7 QsQ Qbx Qau QZ Qae Qgh QPp QlJ Qa9 QAs QaD QJ QaI.
Import lemmas.
Import extra.
Import Qa1 QeJ QdG Qaee QbT QsU QoO QaG QauS Qar QaX Qbh Qb2 Qd4 QbE.
Import Qmc.
Definition set_code_updates:=match function_body guestFn_set_code with
|DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ updates))=>updates|_=>panLang.Skip end.
End QDT.

Module QYb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ Qaf Qaa QQ QZ Qaq QqB Qay2 QDT Qcj Ql5 QbQ QU Qau QsQ QdL.
Import asm.
Import Q2d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition code_cache_guard:exp 64:=Cmp Equal (Var Local(strlit "eq")) (panLang.Const(n2w 0)).
Definition code_account_updates:=match set_code_updates with Seq _ (DecCall _ _ _ _ body)=>body|_=>panLang.Skip end.
End QYb.

Module QaEq.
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
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qvk.
Import QgU QeN QcY.
Import QqB QdL QeX Qdj QxG Qah Qcm.
Import QJj QxC QjD QMg Qbg Qbs.
Import Qb5 QJf Qbo ProtectedGlobal QaW Qaj.
Import Qad QI7 QsQ Qbx Qau QZ Qae Qgh QPp QlJ Qa9 QAs QaD QJ QaI.
Import lemmas.
Import extra.
Import Qba3 Qhj.

Definition set_code_account_tail:prog 64:=Seq
(Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")])
(Seq(Store(increment(strlit "a")(n2w 48))(Var Local(strlit "h")))
(Seq(Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])(panLang.Return(Const(n2w 0))))).
End QaEq.

Module QZj.
Import Base Classical.
Import words alignment.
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
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qvk.
Import QgU QeN QcY.
Import QqB QdL QeX Qdj QxG Qah Qcm.
Import QJj QxC QjD QMg Qbg Qbs.
Import Qb5 QJf Qbo ProtectedGlobal QaW Qaj.
Import Qad QI7 QsQ Qbx Qau QZ Qae Qgh QPp QlJ Qa9 QAs QaD QJ QaI.
Import lemmas.
Import extra.
Import Qba3 Qhj.

Import QaEq Qata Qbk Qay2 Qac Ql5.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key (preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem placed_code_account_high {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold set_code_account_tail in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest s _ _ (frame_statement_exit q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child set_code_account_tail s _ _ _ _ (reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(local_account_copy_globals s u (strlit "a")hp M H Al Fit Copy)as(Au & End & _ & Fm & HighCopy).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound (strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest u _ _ (frame_statement_exit q eq_refl) Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(increment_eval u _ _ _ Au)).
destruct(Qay2.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(heap_next hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold heap_ptr_at;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt heap_limit);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest v _ _ (frame_statement_exit q eq_refl) Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(returning_local_call v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:has_word v(strlit "a")hp)by(unfold has_word;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(return_zero_state _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _ (conj Body (conj Last _))))))).
- intros key Key;unfold has_word in Key;rewrite Loc,(frame_slot_sound (strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(table_heap_frame_exit s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(full_globals_sound key _ (preserves_key_sound key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(heap_next hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem placed_code_account {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin.
Proof.
intros M HP Al Fit Hash Run;destruct(placed_code_account_high s t hp hash ret M HP Al Fit Hash Run)
as(en & fin & v & At & Key & A & Heap & Names & E & Last & _).
exists en,fin,v;auto 12.
Qed.

Import QqV QhN Qax QgY.
End QZj.

Module QaFx.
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
Import Qajr QagT Qbw Qa2 Qbj QaX Qar QaH Qbh Qeh Qbx QaD Qae QT QU QQ QN Qga Q7l Qac QaJ Qan QaS QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qanh QVt Qvq Qdj Qg9.
Import Qat6 Qaj6 QaeD.
Import QUH QOl QuV.
Import QqW Qq5 Qa7 QgO QarH.
Import Permutation.
Import QarI QakT Qdt QdA.
Import Qac8 Qal0 Qeh QcF.
Import lemmas.
Import Qeb QZt Qpd Qdt Qcg.
Import Qhr Qfx QaE Qagz Qb4 QY QaG.

Import QwR.
Import QAY Qb2 QYP Qj4 QkQ.
Import QoW Qoy QlT Q0p QRF Qjz QwG Q14.
Import QakU Qhw Qd4 QAU Qg4 Qab.
Import QsM Qjm.
Import QA8 QyX QaOb.
Import QbQ QaA QxA.
Import QaGs QayY.

Import QaOc.
Import Qau8 Q8l Q09 QMy Qcf QbR QcC Qax QgR QaP QG.
Import QtD QaGu.
Import Qrt Qke QfE.
Import QAZ QcS QzP.
Import QauS Qcbh Qani QaFs Qbl QdL Qag QaQ Qbb Qbv Qah.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Import QaAG QAj QaBX QbQ7 QL9 Qa0i Qb3f Qxp QaRx QanA Qy5 QwI Qwe.
Import QcRp Qcmc QaY4 QaA8 QqB Qgh QbE Qaq.
Import QcRq Qaa QG.
Import alignment.
Import QpR Qhw QAZ QPp QzQ.
Import QaZ Qbs Qbg QcRr Qa6T Qhj QaB Qmd QkS Qat.
Import lemmas.
Import Qay2 Qao Qcmd Qbgs Qbx Qbk Qhx Qac.
Theorem placed_code_slice_high {F}(s t:state 64 F)hp tx hash codeptr n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")codeptr ->has_word s(strlit "code_len")n ->
evaluate(code_slice_install,s)=(None,t) ->
exists en fin val tab,reached code_slice_install s(function_body guestFn_jset)en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")hash /\has_word en(strlit "value")hp /\
gas_cell en tx 48=Word tab /\table_heap_frame s en hp (heap_next hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return val),fin) /\state_frame t=state_frame fin /\forall a,w2n heap_limit<=w2n a ->memory en a=memory s a.
Proof.
intros Ms H Fit Ts Hs Code Len Run;pose proof(reached_root code_slice_install s)as At.
destruct(normal_bind _ _ _ _ _ s t Run)as(args & p & ls & sh & val & z & last & Args & Look & Al & Stores & ->).
change(Some[ValWord(n2w 16)]=Some args)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by(exact(normal_bind_clock _ _ _ _ _ s _ Run)).
assert(Ent:QJ.entry_call s(strlit "alloc")[Const(n2w 16)]p ls sh)by(exists[ValWord(n2w 16)];auto).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 16) val (proj1 Ms) eq_refl Al)as(base & P & Size & Hi & -> & Mem & G)end.
change(heap_ptr_at s base)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;specialize(Size Fit);change(w2n hp+16<=w2n(heap_next hp(n2w 16)))in Size.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Al eq_refl eq_refl))as Start.
lazymatch type of Stores with evaluate(_,?entry)=_=>set(b:=entry)in * end.
assert(Sl:has_word b(strlit "sl")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:has_word b(strlit "code")codeptr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Code).
assert(Nb:has_word b(strlit "code_len")n)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(seq_done _ _ _ _ Stores)as(u & S0 & Tail);destruct(seq_done _ _ _ _ Tail)as(v & S8 & Put).
destruct(Qay2.scalar_descriptor_store b u (Var Local(strlit "sl"))(Var Local(strlit "code")) hp codeptr Sl Cb S0)as(Lu & Gu & W0).
assert(Su:has_word u(strlit "sl")hp)by(unfold has_word;rewrite Lu;exact Sl).
assert(Nu:has_word u(strlit "code_len")n)by(unfold has_word;rewrite Lu;exact Nb).
destruct(Qay2.scalar_descriptor_store u v (increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")) (hp+n2w 8)%w n(increment_eval _ _ _ _ Su) Nu S8)as(Lv & Gv & W8).
pose proof(reached_child _ _ _ _ _ _ Start(seq_right_run _ _ _ _ S0))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ S8))as Visit.
assert(Global:globals v=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 16))))by(rewrite Gv,Gu;exact G).
assert(Ptr:heap_ptr_at v(heap_next hp(n2w 16)))by(unfold heap_ptr_at;rewrite Global,FLOOKUP_UPDATE;reflexivity).
pose proof(Qbs.reached_domain _ _ _ _ Visit)as D.
pose proof(Qbg.reached_byte_order _ _ _ _ Visit)as B.
assert(Keep:forall addr,w2n addr+8<=w2n hp \/scratchStart<=w2n addr ->memory v addr=memory s addr).
{ intros addr Bound;rewrite W8,W0;[exact(f_equal(fun m=>m addr)Mem)|intro Eq;subst addr;change(w2n heap_limit)with scratchStart in Hi;lia|intro Eq;subst addr;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in Hi;lia);change(w2n heap_limit)with scratchStart in Hi;lia]. }
destruct(returning_local_call v last None _ _ Put)as(pc & env & rt & value & fin & EntJ & Body & Last & _).
pose proof(reached_child _ _ _ _ _ _ Visit(called_run _ _ _ _ _ _ _ EntJ))as Enter.
pose proof(path_code _ _ (proj1 Ms)_ _ Visit)as Cv.
assert(Fs:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
pose proof EntJ as(vs & Av & Lk & _);pose proof(mapped_body v _ _ _ _ _ _ _ _ Cv Fs Lk)as ->.
destruct(journal_set_table_argument v (strlit "jset")(journal_table_field 48)[Var Local(strlit "h");Var Local(strlit "sl")]env rt Cv eq_refl EntJ)as(_ & tab & Tab & Tv).
assert(Hv:has_word v(strlit "h")hash).
{ unfold has_word;rewrite Lv,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hs. }
assert(Sv:has_word v(strlit "sl")hp)by(unfold has_word;rewrite Lv;exact Su).
change(extra.OPT_MMAP(eval v)[journal_table_field 48;Var Local(strlit "h");Var Local(strlit "sl")]=Some vs)in Av.
cbn[extra.OPT_MMAP]in Av;rewrite Tv in Av;cbn[eval]in Av;rewrite Hv,Sv in Av;injection Av as <-.
unfold lookup_code in Lk;rewrite Cv,Fs in Lk;destruct(_&&_)%bool in Lk;[injection Lk as <- <-|discriminate Lk].
assert(TvName:FLOOKUP(globals v)(strlit "ts")=Some(ValWord tx))by(rewrite Global,FLOOKUP_UPDATE;exact Ts).
pose proof(loaded_journal_slot v tx 48 tab TvName Tv)as Slot.
eexists;exists fin,value,tab;refine(conj Enter(conj Tab(conj eq_refl(conj eq_refl(conj (proj2 Slot)(conj _(conj _ (conj Body (conj Last _))))))))).
- constructor;[exact H|exact Ptr|apply aligned_heap_next|lia| | |exact D|exact B|intros;apply Keep;auto];lazymatch goal with |- _=FLOOKUP(globals s)?k=>change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;reflexivity end.
- intros k Ne;change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;apply Keep;right;exact High.
Qed.

Theorem placed_code_slice {F}(s t:state 64 F)hp tx hash codeptr n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")codeptr ->has_word s(strlit "code_len")n ->
evaluate(code_slice_install,s)=(None,t) ->
exists en fin val tab,reached code_slice_install s(function_body guestFn_jset)en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")hash /\has_word en(strlit "value")hp /\
gas_cell en tx 48=Word tab /\table_heap_frame s en hp (heap_next hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return val),fin) /\state_frame t=state_frame fin.
Proof.
intros M HP Max Ts Hash Code Len Run;destruct(placed_code_slice_high s t hp tx hash codeptr n M HP Max Ts Hash Code Len Run)
as(en & fin & v & tab & V & T & K & N & Slot & Heap & Names & E & Last & _).
exists en,fin,v,tab;auto 12.
Qed.
End QaFx.

Module QaIL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ Qaf Qaa QQ QZ Qaq QqB Qay2 QDT Qcj Ql5 QbQ QU Qau QsQ QdL.
Import asm.
Import Q2d.
Import extra.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QYb QZj QaFx Qbk Qac QY Ql5 QU Qab Qae Qad QZ QaEq.
Open Scope N_scope.
Section Updates.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,List.In k [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem placed_code_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")ptr ->has_word s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If code_cache_guard code_slice_install panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]code_account_updates).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall (u v:state 64 F) w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(seq_return_after g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root set_code_updates s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s code_slice_install s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run code_cache_guard code_slice_install panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(placed_code_slice s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back).
apply(Same fin u Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm ltac:(intros k [<-|[<-|[]]];apply G;discriminate) Ps) Ev). }
assert(Address:forall key,has_word s(strlit "addr")key ->has_word u(strlit "addr")key)
by(intros key K;unfold has_word;rewrite(frame_slot_sound(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound(strlit "h") g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val (or_introl eq_refl) Site Key (Same u en eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c eq_refl Pz)).
assert(Hc:has_word c(strlit "h")hash)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,has_word s(strlit "addr")key ->has_word c(strlit "addr")key)
by(intros key K;unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(placed_code_account c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back).
eapply(Same fin);[exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame Keys Pc) Exec).
Qed.
End Updates.
End QaIL.

Module QaMD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Quf Qyi Qcr Qar Qbj QaX Qam Qhx QU QaA Qae Qad QxD QY QQ QJ QGR Qgf Qb2 Qbw Qa4 Qpy QOD Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QkB Qg4 QaH Qtk Qag Qac QjZ QN QJ Qjm Qeh Qaf.
Import lemmas.
Import QakZ Qbe Qa2 QaD QaJ QaS Qajs Qpy Qnb Qqr Qc8.

Import QRp QbR QcC QhN QaO Qcv Qan Qsb Qf2 QgR QaP Qc2 Qax Qbc QgY QlY Qa7 Qab Qaa QJ.

Import QEh Qdw Qcs Qfx QaE QMN Qas QZ Qd5 QPY Qaw QY Qbl Qbn QcT QaQ.

Import QaO2 Q1H QavS QaIL QDT Qbk QaSB QaMC.
Local Abbreviation publish:=(function_body guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Example publish_frontier_checks:check_marks [] publish=true /\writes_other_heap publish=true /\
excludes_site mem_init_mark after_memory_init publish=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition publication_registration {F}(en:state 64 F)written second tx dst key:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
linked_transaction_target en dst /\owned_query 32 owns key /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
creation_journal_names en log /\creation_journal_bounds bs tx log bo arr floor /\w2n log+journal_bytes<=w2n written /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.




Import QaLd QZa Qac Qaw7.
End QaMD.

Module QZr.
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
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qvk.
Import QgU QeN QcY.
Import QqB QdL QeX Qdj QxG Qah Qcm.
Import QJj QxC QjD QMg Qbg Qbs.
Import Qb5 QJf Qbo ProtectedGlobal QaW Qaj.
Import Qad QI7 QsQ Qbx Qau QZ Qae Qgh QPp QlJ Qa9 QAs QaD QJ QaI.
Import lemmas.
Import extra.
Import Qa1 QeJ QdG Qaee QbT QsU QoO QaG QauS Qar QaX Qbh Qb2 Qd4 QbE.
Import Qmc.
Import QDT Qac Qby.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key (preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Lemma keccak_preserves_separate_cell {F} (s t:state 64 F) src len dst st pad out n a:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
pose proof(w2n_lt a)as Room.
apply(word_keccak_call_frame s t src len dst st pad out n C St Pad D L As Ap ltac:(lia) ltac:(lia) Fit E (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];destruct Ro;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.

Theorem placed_code_hash_separate {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qac.state_frame t=Qac.state_frame fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(seq_return_after q rest c last ret (frame_statement_exit q eq_refl) Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:has_word c(strlit "h")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "code_len")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:keccak_scratch_layout c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold keccak_scratch_layout;unfold c;cbn [set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(returning_local_call c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls sh L (set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->has_word c k w ->has_word en k w).
{ intros k w Ne H;unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (@preserves_key_sound F k 6)deposit_hash_statement (All k K) c u None (path_code _ _ (proj1 M)_ _ At) Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V (strlit "h")hp ltac:(discriminate) D)|split;[exact(V (strlit "code_len")n ltac:(discriminate) Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold heap_ptr_at;rewrite Ge,(Keys _ (or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(keccak_preserves_separate_cell c u (Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h")) st pad hp n a (path_code _ _ (proj1 M)_ _ At) St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt heap_limit);lia.
Qed.

Theorem placed_code_hash {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qac.state_frame t=Qac.state_frame fin.
Proof.
intros M HP Max Narg Layout Run.
destruct(placed_code_hash_separate s t hp n st pad frontier ret M HP Max Narg Layout Run)
as(en & fin & Hit & Hash & Len & Names & Ptr & Room & Keys & Dom & Byte & Mem & Updates & Last).
exists en,fin;refine(conj Hit(conj Hash(conj Len(conj Names(conj Ptr(conj Room(conj Keys(conj Dom(conj Byte(conj _ (conj Updates Last))))))))))).
intros addr Low Bound;exact(Mem addr Low(or_introl Bound)).
Qed.
End QZr.

Module QVY.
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
Import QT QN QJ Qax Qae QbT Qap QG Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbc Qij QbT Qav Qje QmT Qis.
Import QiE Qdv Qai Qay QbJ Qcd QgY.
Local Definition code_mark(p:prog 64):=match p with
|DecCall k _ f _ (Seq (panLang.Call _ name _) _)=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256")
|_=>false end.
Example early_set_code_exclusion:forallb(excluded_entry code_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_set_code {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site code_mark early_calls a=true ->code_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_set_code_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_set_code_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
code_mark p=true ->reached QG.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_set_code first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_set_code sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_set_code sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.


Corollary reached_set_code_workspace {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s(function_body guestFn_set_code)u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof. intros M B Site;exact(source_set_code_workspace s u (function_body guestFn_set_code) M B eq_refl Site). Qed.
End QVY.

Module QaRC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.
Import Qan5 Qyi Qb2 QGR QY Qcr.
Import QcW QhR QZi Qami Q9I Qal2 Qaig.
Import QazD QarT Qab4 Qrn Qpy QjC QpA Qa4 Qss Qcv QaP.
Import Qaw7.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Import QaG1 Qbk QaMC QaLd Qid QOD.

Import QaMD QDT QZr QVY QbT Qap Qij QmT Qis.
Local Abbreviation code_body:=(function_body guestFn_set_code).
Definition code_family:=Eval vm_compute in grow_preparation 14 [strlit "set_code"].
Definition code_member f:=existsb(fun k=>bool_decide(f=k))code_family.
Example code_avoids_evm:forallb(excluded_entry raises_evm code_member)(functions guestAst)=true /\excludes_site raises_evm code_member code_body=true.
Proof. vm_compute;split;reflexivity. Qed.
End QaRC.

Module QbH0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw7 QaMC Qss Qab QQ QJ Qaf Qaa Qan QeR QlY QuT Qag Qac Qbl Qce Qjv Qa4 Qc8 QU QN QT Qbo Qa7.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only invariant_check bodyof.

Section Query.
Context {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Definition query_call_invariant (allow:funname->bool):=
forall site f xs u b ls rt o t,allow f=true ->reached root en site u ->calls_here site f xs ->
QJ.entry_call u f xs b ls rt ->P u ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->
finish_or_error o ->P t.
Theorem reflected_query_invariant depth:
mapped en ->(forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
query_call_invariant terminal_query ->query_call_invariant(query_check depth).
Proof.
intros M Same Leaves;induction depth as[|depth IH];[exact Leaves|].
intros q f xs u b ls rt o t Ch At Here Ent Inv Ev Good.
destruct(next_query depth f Ch)as[Leaf|Desc];[exact(Leaves q f xs u b ls rt o t Leaf At Here Ent Inv Ev Good)|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Ent)as Id;rewrite <-Id in Desc.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as Full.
set(e:=set_locals ls(dec_clock u))in *;assert(Me:mapped e)by exact Mu.
refine(mapped_lexical_check b e P pure_statement(query_check depth)Me (fun x y _=>Same x y) _ _ Desc o t
(Same u e eq_refl eq_refl eq_refl Inv) Ev ltac:(destruct o;[exact Good|contradiction])).
- intros site Check x r z Path Live Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound site Check x z r(lreach_code _ _ _ _ (proj1 Me)Path)Run)D B Live).
- intros site g args Allow Call x body loc sh r z Path Live Enter Run Flow.
exact(IH site g args x body loc sh r z Allow (reached_trans _ _ _ _ _ _ Full(lreach_reached _ _ _ _ Path))
Call Enter Live Run Flow).
Qed.
End Query.
End QbH0.

Module QbzS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q9q QanS Quf QxD Qbj Qam QaX QZ QU QaA Qae QY Qar QJ Qaf QG QQ Qoj Qan4 QlY Qa7 QcW QhR Qaif Qa4 QN QT.
Import Qad Qan QZa Qjm Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma framed_pair_array_end {F}(s t:state 64 F) written second hp tab:
authorization_tables s written second ->heap_ptr_at s hp ->w2n written<=w2n second ->
(tab=written \/tab=second) ->
(forall c,w2n written<=w2n c ->w2n c+8<=w2n hp ->memory t c=memory s c) ->
authorization_array_end t tab=authorization_array_end s tab.
Proof.
intros(h & a & d & H & A & Cap & G) P Order Which Keep.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(Span:forall r,List.In r[auth_row written a;auth_row second d] ->w2n(table_address r)+88<=w2n h).
{ intros r I;exact(proj2(instance_span s h r (table_address r)88(proj1(proj1 G r I))(or_introl(conj eq_refl eq_refl)))). }
assert(Range:w2n written<=w2n tab /\w2n tab+88<=w2n h).
{ destruct Which as[->| ->];split;try lia;[exact(Span _ (or_introl eq_refl))|exact(Span _ (or_intror(or_introl eq_refl)))]. }
apply authorization_array_end_frame;unfold gas_cell;apply Keep;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.

Theorem recovery_preserves_array_end {F}(start parent gate:state 64 F)site xs written second tab:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->calls_here site(strlit "recover_authority")xs ->
w2n written<=w2n second ->(tab=written \/tab=second) ->
forall u b ls rt o t,lreach after_set_for gate site u ->authorization_tables u written second ->
QJ.entry_call u(strlit "recover_authority")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Base Root Pre W Zero Here Order Which u b ls rt o t At Pair Ent E Good.
pose proof Pair as(hp & a & d & Ptr & _).
exact(framed_pair_array_end u t written second hp tab Pair Ptr Order Which
(recovery_cells_at_gate start parent gate site xs written second M Base Root Pre W Zero Here
u b ls rt o t hp At Ent Pair Ptr E Good)).
Qed.

Import QbXe QanR QZi Q84 QuT QeR QlY Qbl Qag Qac Qce QQc QRp Qjv.

Theorem selected_key_after_recovery {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site f xs u b ls rt o t,(f=strlit "warm_address" \/f=strlit "validate_authorization_checks") ->
lreach selection_test before site u ->calls_here site f xs ->authorization_tables u written second ->
QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos Other.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose proof(path_mapped _ _ _ _ Mg(lreach_reached _ _ _ _ Select))as Mb.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x tab=authorization_array_end before tab).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Eq Dom Byte Rows)|].
rewrite <-End;apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Final:P chosen).
{ refine(mapped_lexical_check selection_test before P pure_statement selector_writer Mb (fun x y _=>Same x y) _ _ selector_end_quote
None chosen(conj Pair eq_refl)Run Logic.I).
- intros q Leaf x o z Here Live Ev Good;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 Mb) Here)Ev)D B Live).
- intros q f xs Write Here x b ls rt o z Path (Rows & End) Ent E Good.
unfold selector_writer in Write;apply existsb_exists in Write as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|In].
+ pose proof(join_lexical_paths _ _ _ _ _ _ Select Path)as Full.
split;[|rewrite <-End;exact(recovery_preserves_array_end start parent gate q xs written second tab M Base Root Pre W Zero Here
Order Which x b ls rt o z Full Rows Ent E Good)].
exact(recovery_pair_invocation _ gate q xs written second Mg (eq_trans(path_base_address _ _ _ _ Gate)Base)Order
(recovery_cells_at_gate start parent gate q xs written second M Base Root Pre W Zero Here) x b ls rt o z Full Rows Ent E Good).
+ assert(Kind:g=strlit "warm_address" \/g=strlit "validate_authorization_checks")by(destruct In as[<-|[<-|[]]];auto).
destruct(Other q g xs x b ls rt o z Kind Path Here Rows Ent E Good)as(Rows' & Keep);exact(conj Rows'(eq_trans Keep End)). }
destruct Final as(Final & End);exact(conj Final(selected_key_above_arrays before chosen written second tab key Mb Pair Which K0 Run K Pos End)).
Qed.
End QbzS.

Module QbH1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q9q Quf QxD Qbj Qad Qan QJ Qaf QT QN QZa QQ QlY Qa7 Qaig Qal2 Qc8 Qab QbL QbV Qar Qcr Qjm QaX Qam QcU Qa4 Qhx QuT Qoj QU Qaa Qeh.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma fixed_row_end {F}(s t:state 64 F) hp top r:
instance_ready s hp r ->instance_ready t top r ->
authorization_array_end t(table_address r)=authorization_array_end s(table_address r).
Proof.
intros R T;unfold authorization_array_end;rewrite(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ R)),
(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ T));reflexivity.
Qed.

Theorem warm_keeps_array_end {F}(parent gate:state 64 F)written second site xs tab:
mapped parent ->lreach deleg_body parent after_set_for gate ->warm_registration parent ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->(tab=written \/tab=second) ->
calls_here site(strlit "warm_address")xs ->
forall u b ls rt o t,lreach after_set_for gate site u ->authorization_tables u written second ->
QJ.entry_call u(strlit "warm_address")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->
finish_or_error o ->authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Prefix Reg W S Which Here u b ls rt o t Path(hp & a & d & H & A & Cap & G)Ent E Good.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Ent)as Id.
change(b=function_body guestFn_warm_address)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
destruct(Reg site u xs _ ls rt At Here Ent)as(h & child & warm & Ptr & Max & Ev & Slot & Ready & Peers).
change(heap_ptr_at u h)in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ge:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame u e hp hp _ _ G ltac:(lia) eq_refl eq_refl);reflexivity. }
destruct(warm_fixed_peers e t child warm hp written second a d o Mu Ev Slot Ready H A Cap Ge
(Peers gate written second a d Prefix Path W S G) E Good)as(top & Pt & Al & Size & New).
split;[exists top,a,d;auto|].
destruct Which as[->| ->].
- exact(fixed_row_end u t hp top _ (proj1(proj1 G _ (or_introl eq_refl)))(proj1(proj1 New _ (or_introl eq_refl)))).
- exact(fixed_row_end u t hp top _ (proj1(proj1 G _ (or_intror(or_introl eq_refl))))(proj1(proj1 New _ (or_intror(or_introl eq_refl))))).
Qed.

Import SourceSemantics Parameters.
Import QG QbzS QQc Q84 QcW QhR.
Theorem selected_key_after_warming {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->warm_registration parent ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site xs u b ls rt o t,
lreach selection_test before site u ->calls_here site(strlit "validate_authorization_checks")xs ->authorization_tables u written second ->
QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Validate.
refine(selected_key_after_recovery start parent gate before chosen written second tab key M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos _).
intros site f xs u b ls rt o t [->| ->] At Here Rows Ent E Good.
- exact(warm_keeps_array_end parent gate written second site xs tab (path_mapped _ _ _ _ M Root) Pre Reg W S Which Here
u b ls rt o t (join_lexical_paths _ _ _ _ _ _ Select At) Rows Ent E Good).
- exact(Validate site xs u b ls rt o t At Here Rows Ent E Good).
Qed.
End QbH1.

Module QbMu.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QeR Qbt QcM Qg8 QJ Qaf Qan QbC Qag QN Qa7 QfP Qa4 QyL.


Open Scope N_scope.
Import QlY QQ Qab Qaa Qbg.
Local Opaque evaluate guest_table.


Import QaeI.
Theorem mapped_setter_prefix {F} root(start:state 64 F)(P:state 64 F->Prop) mark leaf allow:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->ProofBatch0063.QlY.preserves_lexical_phrase root start P q) ->
(forall q f xs,mark q=false ->allow f=true ->calls_here q f xs ->preserves_lexical_invocation root start P q f xs) ->
before_setter mark leaf allow root=true ->forall q t,P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u /\be u=be start /\P u /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y Eq(u & Mu & B & Pu & E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u & Mu & B & Pu & E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
intros q t Init Path Hit;pose proof(lreach_reached _ _ _ _ Path)as Re.
apply(Get t (path_mapped _ _ _ _ M Re)(reached_byte_order _ _ _ _ Re)).
refine(before_setter_sound mark leaf allow root start Lift Same _ _ root Check start q t (lr0 _ _) (Pack start M eq_refl Init) Path Hit).
- intros node Ok x r z At Live E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z (mapped_preserved _ _ _ _ E Mx)(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves node Ok x r z At (Get x Mx B Live) E Flow).
- intros node f xs Off Ok Here x body ls rt r z At Live En E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z (mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))
(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls node f xs Off Ok Here x body ls rt r z At (Get x Mx B Live) En E Flow).
Qed.
End QbMu.

Module QbMv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.
Import Qan5 Qyi Qb2 QGR QY Qcr.
Import QcW QhR QZi Qami Q9I Qal2 Qaig.
Import QazD QarT Qab4 Qrn Qpy QjC QpA Qa4 Qss Qcv QaP.
Import Qaw7.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import QOD QbH0 Q9q QbzS QbH1.
Lemma query_leaf_array_end {F}(s t:state 64 F) f args body ls rt r written second tab:
mapped s ->w2n written<=w2n second ->(tab=written \/tab=second) ->terminal_query f=true ->
QJ.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->
authorization_tables s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
authorization_array_end t tab=authorization_array_end s tab.
Proof.
intros M Order Which Leaf Enter (Sets & Codes & Witness) Pair Run Good.
pose proof(entry_body _ _ _ _ _ _ (proj1 M)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in *.
pose proof Pair as(hp & a & d & H & A & Cap & G).
assert(Ge:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame s e hp hp _ _ G ltac:(lia) eq_refl eq_refl);reflexivity. }
assert(Fixed:forall top,instance_group t top (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
authorization_array_end t tab=authorization_array_end s tab).
{ intros top New;destruct Which as[->| ->].
- exact(fixed_row_end s t hp top _ (proj1(proj1 G _ (or_introl eq_refl)))(proj1(proj1 New _ (or_introl eq_refl)))).
- exact(fixed_row_end s t hp top _ (proj1(proj1 G _ (or_intror(or_introl eq_refl))))(proj1(proj1 New _ (or_intror(or_introl eq_refl))))). }
unfold terminal_query in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(arithmetic_reader_sound 8 f Reader _ _ _ _ Look e t r (proj1 M)Run)as Data.
apply authorization_array_end_frame;unfold gas_cell;rewrite(f_equal fst Data:memory t=memory e);reflexivity.
- apply bool_decide_spec in Empty;subst f;rewrite acct_empty_query_body in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
+ refine(framed_pair_array_end s t written second hp tab Pair H Order Which _).
intros c L U;exact(empty_account_preserves_older e t hp rv M H Cap Run c ltac:(lia)).
+ change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err _ _ Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_acct_empty) e (Raise(strlit "EvmErr")ex)v (proj1 M) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
- unfold query_boundary in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+ apply bool_decide_spec in Setter;subst f;rewrite htab_set_query_body in Id;subst body.
destruct(setter_fixed_peers s t args _ ls rt r written second hp a d M Order H A Cap G Enter (Sets e (reached_root _ _)) Run Good)
as(top & _ & _ & _ & New);exact(Fixed top New).
+ apply bool_decide_spec in Code;subst f;rewrite get_code_query_body in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
* destruct(code_fixed_peers e t hp written second a d rv M Order H A Cap Ge(Codes e hp a d(reached_root _ _)H Ge)Run)
as(top & _ & _ & _ & New);exact(Fixed top New).
* change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err _ _ Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_get_code) e (Raise(strlit "EvmErr")ex)v (proj1 M) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
+ apply bool_decide_spec in Ws;subst f;rewrite ws_get_account_optional_query_body in Id;subst body.
refine(framed_pair_array_end s t written second hp tab Pair H Order Which _).
intros c L U;exact(Witness e t hp c r (reached_root _ _)(ex_intro _ hp(ex_intro _ a(ex_intro _ d(conj H(conj A(conj Cap Ge))))))H L U Run Good).
Qed.

Import QaMC.
Theorem query_body_array_end {F} root(en t:state 64 F) written second tab depth r:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->(tab=written \/tab=second) ->
invariant_check pure_statement(query_check depth)root=true ->query_layouts root en written second ->
authorization_tables en written second ->evaluate(root,en)=(r,t) ->finish_or_error r ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end en tab.
Proof.
intros M Base Order Which Check Layout Pair Run Good.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x tab=authorization_array_end en tab).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Data Dom Byte Rows)|].
rewrite <-End;apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory y=memory x). }
assert(Leaves:query_call_invariant root en P terminal_query).
{ intros q f xs u b ls rt o z Leaf At Here Ent (Rows & End) E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as V.
assert(Sub:query_layouts b(set_locals ls(dec_clock u))written second).
{ destruct Layout as(Sets & Codes & Witness);split;[|split].
- intros x X;exact(Sets _ (reached_trans _ _ _ _ _ _ V X)).
- intros x h a d X;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ V X)).
- intros x y h c o' X;exact(Witness _ y h c o'(reached_trans _ _ _ _ _ _ V X)). }
split;[exact(query_leaf_pair u z f xs b ls rt o written second Mu (eq_trans(path_base_address _ _ _ _ At)Base)
Order Leaf Ent Sub Rows E Flow)|].
exact(eq_trans(query_leaf_array_end u z f xs b ls rt o written second tab Mu Order Which Leaf Ent Sub Rows E Flow)End). }
refine(mapped_lexical_check root en P pure_statement(query_check depth) M (fun x y _=>Same x y) _ _ Check r t
(conj Pair eq_refl)Run ltac:(destruct r;[exact Good|contradiction])).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 M)Path) E)D B Live).
- intros q f xs Allow Here x b ls rt o z Path Live Ent E Flow.
exact(reflected_query_invariant root en P depth M Same Leaves q f xs x b ls rt o z Allow
(lreach_reached _ _ _ _ Path) Here Ent Live E Flow).
Qed.

Example validate_end_quote:invariant_check pure_statement(query_check 5)(function_body guestFn_validate_authorization_checks)=true.
Proof. vm_compute;reflexivity. Qed.

Import Q84 QbzR QpL QbS QrU Qay.
Theorem registered_selected_key_bound {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->warm_registration parent ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
(forall site xs u b ls rt,lreach selection_test before site u ->calls_here site(strlit "validate_authorization_checks")xs ->
QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
registered_query_body b(set_locals ls(dec_clock u))written second) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Constants Arena Validate.
refine(selected_key_after_warming start parent gate before chosen written second tab key M Base Root Pre Reg W S Zero Select
Order Which Pair K0 Run K Pos _).
intros site xs u b ls rt o t Path Here Rows Ent E Good.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Select Path))as At.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as V.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)At))as U.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ U)Ent)as Id.
pose proof(query_gate_layout start parent gate _ written second (strlit "validate_authorization_checks") b M Base Root Constants Arena Pre W V
ltac:(change(account_query(strlit "validate_authorization_checks")=true);vm_compute;reflexivity) Id
(Validate site xs u b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "validate_authorization_checks")=function_body guestFn_validate_authorization_checks)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
exact(query_body_array_end _ (set_locals ls(dec_clock u)) t written second tab 5 o (path_mapped _ _ _ _ M U)
(eq_trans(path_base_address _ _ _ _ U)Base) Order Which validate_end_quote Layout
(pair_same_data u _ written second Order eq_refl eq_refl eq_refl Rows) E Good).
Qed.
End QbMv.

Module QbMw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.

Import Qan5 QbzS Q9q.
Theorem fee_preserves_array_end {F}(en gate:state 64 F) ev written second tab site f xs:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach deleg_body en after_set_for gate ->
w2n written<=w2n second ->(tab=written \/tab=second) ->fee_entry f=true ->
forall u b ls rt r t,lreach after_set_for gate site u ->authorization_tables u written second ->
QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Ev Low Room Prefix Order Which Fee u b ls rt r t Path Pair Enter Run.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 M) delegation_keeps_active At))as G.
assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(allowed_callee _ _ charge_heap_check _ _ _ _ _ _ C Enter Member)as Stable.
pose proof(run_keeps_key _ _ charge_heap_check (_,set_locals ls(dec_clock u)) C Stable _ _ Run)as HPtr.
pose proof Pair as(hp & a & d & Ptr & Al & Max & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite HPtr;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Keep:forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell).
{ intros cell _ Below.
assert(Away:forall i,List.In i [64;72;184;192] ->cell<>(ev+n2w i)%w).
{ intros i In Eq;assert(Small:i<280)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
subst cell;rewrite frame_slot_offset in Below by lia;change(w2n hp<=scratchStart)in Max;lia. }
pose proof(separated_fee_writes u f xs b ls rt ev cell C (eq_trans G Ev) Away Fee Enter)as Safe.
exact(run_memory_cell b (set_locals ls(dec_clock u)) cell C Safe (_,set_locals ls(dec_clock u))(reached_root _ _)(checked_callee u f xs b ls rt C Enter) _ _ Run). }
split;[exact(authorization_tables_frame u t written second hp hp Pair Ptr Top Al ltac:(lia) D B Keep Order)|
exact(framed_pair_array_end u t written second hp tab Pair Ptr Order Which Keep)].
Qed.
End QbMw.

Module QcbS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.
Import Qan5 Qyi Qb2 QGR QY Qcr.
Import QcW QhR QZi Qami Q9I Qal2 Qaig.
Import QazD QarT Qab4 Qrn Qpy QjC QpA Qa4 Qss Qcv QaP.
Import Qaw7.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import QOD QbH0 Q9q QbzS QbH1.

Import QbMu QbMv Q84 QaeI QbMw QbzR QpL QbS QrU Qay.
Example account_exists_end_quote:invariant_check pure_statement(query_check 5)(function_body guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem written_prefix_array_end {F}(start parent gate chosen u:state 64 F) ev written second site (key:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
lreach after_set_for gate valid_authority_body chosen ->w2n written<=w2n second ->
authorization_tables chosen written second ->authorization_array_end chosen written<=w2n key ->
lreach valid_authority_body chosen site u ->inserts_into(strlit "written")site=true ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
(forall q xs x b ls rt,lreach valid_authority_body chosen q x ->calls_here q(strlit "account_exists")xs ->
QJ.entry_call x(strlit "account_exists")xs b ls rt ->registered_query_body b(set_locals ls(dec_clock x))written second) ->
authorization_tables u written second /\authorization_array_end u written<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W Suffix Order Pair Bound Site Hit Constants Arena Reg.
pose proof(reached_trans _ _ _ _ _ _ Root (lreach_reached _ _ _ _ Prefix))as Gate.
pose proof(reached_trans _ _ _ _ _ _ Gate (lreach_reached _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x written<=w2n key).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Data Dom Byte Rows)|].
assert(Keep:authorization_array_end y written=authorization_array_end x written).
{ apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(mapped_setter_prefix valid_authority_body chosen P (inserts_into(strlit "written")) pure_statement before_written_writer
Mc (fun x y _=>Same x y) _ _ (proj1 authority_setter_prefixes) site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 Mc)Path) E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path (Rows & End) Ent E Good.
pose proof(join_lexical_paths _ _ _ _ _ _ Suffix Path)as Full.
pose proof(reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Full))as ToX.
pose proof(path_mapped _ _ _ _ M ToX)as Mx.
destruct(fee_entry f)eqn:Fee.
+ destruct(fee_preserves_array_end parent gate ev written second written q f xs (path_mapped _ _ _ _ M Root)Ev EvLo EvHi
Prefix Order(or_introl eq_refl)Fee x b ls rt o z Full Rows Ent E)as(Pz & Keep);split;[exact Pz|now rewrite Keep].
+ destruct(arithmetic_reader 8 f)eqn:Read.
* destruct Ent as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_reader_sound 8 f Read _ _ _ _ Look (set_locals ls(dec_clock x)) z o (proj1 Mx)E)D B(conj Rows End)).
* assert(Name:f=strlit "account_exists").
{ unfold before_written_writer in Ok;apply existsb_exists in Ok as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];try reflexivity;vm_compute in Fee,Read;congruence. }
subst f;pose proof(entry_body _ _ _ _ _ _ (proj1 Mx)Ent)as Id.
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Full) Here Ent _ _ (reached_root _ _))as V.
pose proof(query_gate_layout start parent gate _ written second (strlit "account_exists") b M Base Root Constants Arena Prefix W V
ltac:(vm_compute;reflexivity) Id (Reg q xs x b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "account_exists")=function_body guestFn_account_exists)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
destruct(query_body_array_end _ (set_locals ls(dec_clock x)) z written second written 5 o Mx (eq_trans(path_base_address _ _ _ _ ToX)Base)
Order (or_introl eq_refl) account_exists_end_quote Layout (pair_same_data x _ written second Order eq_refl eq_refl eq_refl Rows) E Good)
as(Pz & Keep);split;[exact Pz|rewrite Keep;exact End].
Qed.
End QcbS.

Module QbXf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.
Import Qan5 Qyi Qb2 QGR QY Qcr.
Import QcW QhR QZi Qami Q9I Qal2 Qaig.
Import QazD QarT Qab4 Qrn Qpy QjC QpA Qa4 Qss Qcv QaP.
Import Qaw7.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import QOD QbH0 Q9q QbzS QbH1.

Import QbMu QbMv Q84 QaeI QbMw QbzR QpL QbS QrU Qay.

Import QQc QFF QcbS.
Lemma valid_authority_paths {F} root(gate before chosen:state 64 F) key:
lreach root gate selection_site before ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
lreach root gate selection_test before /\lreach root gate valid_authority_body chosen.
Proof.
intros P Run K NZ;destruct selection_shapes as(_ & _ & _ & _ & Shape & _);rewrite Shape in P.
split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|].
pose proof(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(Guard:eval chosen valid_authority_guard=Some(ValWord(n2w 1))).
{ cbn[valid_authority_guard eval];rewrite K;change(Some(ValWord(if negb(bool_decide(key=n2w 0)) then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
Qed.

Definition loop_query_registration {F}(gate:state 64 F) written second:=
forall q f xs u b ls rt,lreach after_set_for gate q u ->account_query f=true ->calls_here q f xs ->
QJ.entry_call u f xs b ls rt ->registered_query_body b(set_locals ls(dec_clock u))written second.
End QbXf.

Module QbzT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.
Import Qan5 Qyi Qb2 QGR QY Qcr.
Import QcW QhR QanS QZi Qami Q9I Qal2 Qaig.
Import Qaup Qaw7 QaMC QaEV QaA7 QarT Qss QbS QpL QrU Qay Qck QcK QazD.
Import QbzR QaSB QaLd QaRC QaMD QDT QaAg QbXf Qack Qg9.
Definition query_evidence F:=prog 64 ->state 64 F ->word 64 ->word 64 ->Prop.
Definition lookup_evidence F:=prog 64 ->state 64 F ->prog 64 ->list(exp 64) ->word 64 ->word 64 ->Prop.
Definition account_query_with {F}(query:query_evidence F) root(gate:state 64 F)site f xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u f xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
query b e written second.

Definition reached_account_query_layouts {F}:=account_query_with (@registered_query_body F).

Local Opaque arithmetic_reader arithmetic_read_only invariant_check guestAst guest_table.
Lemma checked_account_query f:account_query f=true ->query_check 5 f=true.
Proof.
intros Q;unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq).
apply bool_decide_spec in Eq;subst f.
pose proof query_checks as C;rewrite forallb_forall in C.
apply C;now apply in_map.
Qed.

Definition mutation_guard F:=state 64 F ->word 64 ->Prop ->Prop.
Definition direct_mutation {F}:mutation_guard F:=fun _ _ claim=>claim.
Definition nonce_with {F}(guard:mutation_guard F)(query:query_evidence F) root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "increment_nonce")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
(forall x,reached b e(function_body guestFn_get_account)x ->query(function_body guestFn_get_account)x written second) /\
(forall x,reached b e(function_body guestFn_modify_state_commit)x ->guard x written(commit_registration x written second)).

Definition publication_with {F}(guard:mutation_guard F)(query:query_evidence F) root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall v x tab hash,reached b e set_code_updates v ->has_word v(strlit "h")hash ->
reached set_code_updates v(function_body guestFn_jset)x ->has_word x(strlit "key")hash ->
gas_cell x tx 48=Word tab ->guard x written(publication_registration x written second tx tab hash)) /\
(forall x,reached b e(function_body guestFn_get_account)x ->query(function_body guestFn_get_account)x written second) /\
(forall x,reached b e(function_body guestFn_modify_state_commit)x ->guard x written(commit_registration x written second)).





Lemma remaining_writer_name f:authorization_writer f=true ->fee_entry f=false ->account_query f=false ->
f<>strlit "warm_address" ->bool_decide(f=strlit "get_code")=false ->bool_decide(f=strlit "htab_set")=false ->
bool_decide(f=strlit "recover_authority")=false ->bool_decide(f=strlit "increment_nonce")=false ->f=strlit "set_code".
Proof.
intros W;unfold authorization_writer in W;apply existsb_exists in W as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
repeat destruct K as[<-|K];try contradiction;vm_compute;intuition congruence.
Qed.

Definition writer_inputs_with {F}(guard:mutation_guard F)(lookup:lookup_evidence F)(query:query_evidence F)(en:state 64 F):=forall gate written second,
lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
forall site f xs,authorization_writer f=true ->fee_entry f=false ->calls_here site f xs ->
f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code") then lookup after_set_for gate site xs written second
else if bool_decide(f=strlit "htab_set") then True
else if bool_decide(f=strlit "recover_authority") then True
else if account_query f then account_query_with query after_set_for gate site f xs written second
else if bool_decide(f=strlit "increment_nonce") then nonce_with guard query after_set_for gate site xs written second
else publication_with guard query after_set_for gate site xs written second.




Example no_loop_get_account:allcalls(strlit "get_account")after_set_for=[].
Proof. vm_compute;reflexivity. Qed.
End QbzT.

Module Qbww.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbG Qah Qax QaV Qcd Qbb Qbr QQ Qaf QJ Qaa QG Qbv Qch QdW Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Import QaeX QaaP QMa QEt Q43 Qaup Quf QxD QZa Qhx Q9I Qoj Q2U Qfy QaQ QaE QfE Qck QcK Qav Qak Qaz QbY Qcb Qdc QxN Qa7 Qcd QQ Qa6 Qaw Qam Qar Qas.
Import QaxL QU Qdy Qae Qan.
Local Opaque evaluate guest_table guestAst before_cut constructor_binding.
Import QaG3 Qd5 Qdw QaMD QaLd Qbn QPY Qhz QCc QgZ QavS QcT QaH QaG.
Lemma initialized_mutation_journal {F}(start en gate u:state 64 F)written p log:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->
creation_journal_names u log /\w2n log+journal_bytes<=w2n written.
Proof.
intros M Base Root Prefix W Here J.
destruct(written_storage_key start en gate written M Base Root Prefix W)as(st & key & j & Visit & Path & _ & Initial & _ & Old).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
assert(Keep:forall k,fixed_journal_global k ->FLOOKUP(globals u)k=FLOOKUP(globals st)k).
{ intros k [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ (path_code _ _ (proj1 M) _ _ Visit) Stable Full)). }
destruct journal_globals_fixed as(Journal & Capacity).
rewrite(Keep _ Journal),Initial in J;injection J as <-.
destruct(initialized_tail_journal start st M Base Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
split;[unfold creation_journal_names;rewrite(Keep _ Journal),(Keep _ Capacity);auto|exact Old].
Qed.

Lemma layout_registered_heap {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first(other_segments owns [auth_row written a;auth_row second d])
packet(w2n stop-w2n packet).
Proof.
intros Layout hp a d Ptr Pair;split.
- exact(layout_owns_authorization_pair u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- destruct Layout as(h & aa & dd & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
destruct Scan as(T & h0 & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & ((Packet & _) & _) & IX).
exists h0,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.

Lemma extended_query size (owns:word 64->N->Prop) peers key:
owned_query size owns key ->owned_query size(other_segments owns peers)key.
Proof.
intros(Fit & Words);split;[exact Fit|intros c At].
destruct(Words c At)as(b & n & O & Cell);exists b,n;split;[left;exact O|exact Cell].
Qed.

Theorem layout_commit_registration {F}(start en gate u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate(function_body guestFn_modify_state_commit)u ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
QPY.commit_rows u tx fence ->has_word u(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
commit_registration u written second.
Proof.
intros M Base Root Prefix W At Layout Rows Key Owned Regions Room J Geometry hp a d Ptr Pair.
destruct(initialized_mutation_journal start en gate u written _ log M Base Root Prefix W At J)as(Names & Old).
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,msg,fence,first,packet,stop,(other_segments owns [auth_row written a;auth_row second d]),key.
split;[exact(layout_registered_heap u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exact Rows|split;[exact Key|split;[apply extended_query;exact Owned|]]].
split;[intros b len R;left;exact(Regions b len R)|split;[exact Room|split;[exact Names|split;[exact Geometry|split;[exact Old|]]]]].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.




Theorem layout_registered_code_rows {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
registered_code_rows u written second a d.
Proof.
intros Layout Regions hp a d Ptr Pair.
exists bs,tx,msg,fence,first,(other_segments owns [auth_row written a;auth_row second d]).
split;[exact(layout_owns_authorization_pair u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exists 64;split;[lia|left;apply Regions;left;apply Qfy.active_key_region]|].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
End Qbww.

Module QbzU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.
Import Qan5 Qyi Qb2 QGR QY Qcr.
Import QcW QhR QanS QZi Qami Q9I Qal2 Qaig.
Import Qaup Qaw7 QaMC QaEV QaA7 QarT Qss QbS QpL QrU Qay Qck QcK QazD.
Import QbzR QaSB QaLd QaRC QaMD QDT QaAg QbXf Qack Qg9.
Import QbzT QaG3 Qpy.
Definition lookup_row_inputs {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "get_code")xs b ls rt ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)
[auth_row written a;auth_row second d] ->registered_code_rows(set_locals ls(dec_clock u))written second a d.
Definition query_row_inputs {F} b(e:state 64 F)written second:=
(forall v,reached b e(function_body guestFn_htab_set)v ->query_setter_registration v written second) /\
(forall v hp a d,reached b e(function_body guestFn_get_code)v ->heap_ptr_at v hp ->
instance_group v hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->registered_code_rows v written second a d).
Import Qbww Qd5 QaE.
Definition initialized_journal_at {F}(s:state 64 F)(written:word 64):=
forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
creation_journal_names s log /\ w2n log+journal_bytes<=w2n written.
Definition mutation_from_journal {F}:mutation_guard F:=fun s written claim=>initialized_journal_at s written ->claim.
Definition physical_writer_inputs {F}:=writer_inputs_with (@mutation_from_journal F) (@lookup_row_inputs F)(@query_row_inputs F).
Local Opaque evaluate arithmetic_reader bodyof guestAst guest_table.
End QbzU.

Module QbRy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QtU Qdy QdS Qba Qab QPQ Qag Qbl QJ Qaf QN QT Qa7 Qc8 Qlr QFS QcS Qao Qdu Qqo Qaa QQ Qa9 Qad QaB Qat Qbw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import QjZ Qb3O Qar Qnm Qbbp Qan QTH QaQ Qjm Qad Qlu QaH QaS Qbe Qtn QbG QkB QZ Qam Qaj QY QaD Qab QaJ QU Qae QbN Qbk Qa2 QMN Qas Qbn.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qh4 QIl Qdh Qaz Qhx QxD Qbj Qcr Quf Qyi Qabe QaG3 Qaup Q9I.

Import SourceSemantics Parameters.
Import Qcma Qbb Qbr Qah QG QZa Qav Qak Qoj QahH Qaz Qbv.

Import Qcy3 Qcy4 Qaw7 Qc8 QbeP QbzU QpR.

Definition query_reader_inputs {F} root(e:state 64 F)written second:=
(forall g u,In g account_mark_names ->reached root e(bodyof g)u ->query_setter_registration u written second) /\
(forall u hp a d,reached root e getcode u ->heap_ptr_at u hp ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->registered_code_rows u written second a d).

Lemma query_local_frame {F}(s:state 64 F)ls written second:
query_setter_registration s written second ->query_setter_registration(set_locals ls(dec_clock s))written second.
Proof.
intros Rows hp a d H Group;set(e:=set_locals ls(dec_clock s))in *.
assert(G0:instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame e s hp hp _ _ Group (N.le_refl _) eq_refl eq_refl);reflexivity. }
destruct(Rows hp a d H G0)as(bs & tx & msg & fence & first & owns & Tables & Cover).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
pose proof Tables as(top & os & fs & ws & P & Al & Cap & _).
apply(reserved_tables_across_older_frame s e bs tx msg fence first top top owns Tables P P Al ltac:(lia));reflexivity.
Qed.

Theorem reader_inputs_supply_query input ctxt s0 k en gate written second f e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
w2n written<=w2n second ->reached after_set_for gate(bodyof f)e ->account_query f=true ->
query_reader_inputs(bodyof f)e written second ->query_row_inputs(bodyof f)e written second.
Proof.
intros D start Root Pre W Order Visit Q (Accounts & Codes);split;[|exact Codes].
assert(C:code e=guest_table)by exact(path_code QG.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)Visit))).
intros v Hit;destruct(query_setter_reader f e v Q C Hit)as(q & u & xs & ls & (At & Here & ->) & [Acct|Code]).
- destruct Acct as(g & Name & Entry);exact(query_local_frame u ls written second (Accounts g u Name Entry)).
- destruct Code as(getter & Enter & Path).
refine(code_query_registration input ctxt s0 k en gate written second getter q u xs ls D Root Pre W Order
(reached_trans _ _ _ _ _ _ Visit Enter) Path Here _).
intros hp a d H G;exact(Codes getter hp a d Enter H G).
Qed.
End QbRy.

Module QbH2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QtU Qdy QdS Qba Qab QPQ Qag Qbl QJ Qaf QN QT Qa7 Qc8 Qlr QFS QcS Qao Qdu Qqo Qaa QQ Qa9 Qad QaB Qat Qbw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import QjZ Qb3O Qar Qnm Qbbp Qan QTH QaQ Qjm Qad Qlu QaH QaS Qbe Qtn QbG QkB QZ Qam Qaj QY QaD Qab QaJ QU Qae QbN Qbk Qa2 QMN Qas Qbn.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qh4 QIl Qdh Qaz Qhx QxD Qbj Qcr Quf Qyi Qabe QaG3 Qaup Q9I.

Import SourceSemantics Parameters.
Import Qcma Qbb Qbr Qah QG QZa Qav Qak Qoj QahH Qaz Qbv.

Import Qcy3 Qcy4 Qaw7 Qc8 QbeP QbzU QpR.

Import QbRy Qss QbzT Qan5 QYH Qaig Qbww QdI Qas Qaw QaH.
Definition gate_reader_inputs {F}(en:state 64 F):=forall gate written second,
lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->query_reader_inputs after_set_for gate written second.
End QbH2.

Module Qcme.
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
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QlJ QdG Qa9.
Import QbWl Q0x Qci QhC Qrh Qa1 QaB.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,
has_word s(strlit "out_size")size /\(size=n2w 0 \/exists base off,
eval s(gas_load(strlit "ev")24)=Some(ValWord base) /\has_word s(strlit "out_start")off /\
w2n(base+off)%w+w2n size<=w2n rec).
Lemma copied_message_output {F}(s t:state 64 F) ev rec tail:
code s=guest_table ->separated_records ev rec tail ->output_window s rec ->
evaluate(cleanup_copy,s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo (size & Size & Window) Run.
destruct(normal_bind _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & u & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");child_gas_load 128]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args.
destruct(eval s(child_gas_load 128)) as[loaded|] eqn:Read;[|discriminate Args].
destruct(scalar_load_word _ _ _ Read) as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min") with (select_name true) in Look.
pose proof(guest_select true size len _ _ _ (dec_clock s) z val Look Call) as ->.
unfold lookup_code in Look;rewrite select_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls(dec_clock s)) z _ C Call) as Same.
set(actual:=select_word true size len) in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z)) in *.
assert(Mem:memory st=memory s) by exact(f_equal (@memory 64 F) Same).
assert(Fr:state_frame st=state_frame s) by exact Same.
assert(A:has_word st(strlit "actual")actual) by(unfold has_word,st;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual<=w2n size) by(unfold actual;rewrite selected_nat;apply N.le_min_l).
rewrite evaluate_eqn in Body;cbn [evaluate_body eval] in Body;rewrite A in Body;cbn [ValWord word_cmp] in Body.
destruct(decide(actual=n2w 0)) as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;injection Body as <-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false) by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base & off & Base & Off & W)].
+ rewrite Z in Bound;change(w2n actual<=0) in Bound;exfalso;apply NZ;rewrite <-(n2w_w2n actual);f_equal;lia.
+ assert(Here:has_word st(strlit "out_start")off) by(unfold st,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(gas_load(strlit "ev")24)=Some(ValWord base)) by(change(eval(state_frame st)(gas_load(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=guest_table) by(change(code(state_frame st)=guest_table);rewrite Fr;exact C).
pose proof(sum_of_loads st (gas_load(strlit "ev")24)(Var Local(strlit "out_start")) base off Bs Here) as Dst.
intros a I;change(memory u a=memory s a);rewrite <-Mem.
apply(return_copy_preserves_meter st u ev rec tail _ (gas_load(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w (w2n actual) Cs Geo Dst);[rewrite n2w_w2n;exact A|lia|exact Body|exact I].
Qed.
End Qcme.

Module QJl.
Import QxW.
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
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QlJ QdG Qa9.
Import QbWl Qa1 QaB.
Import Qcme Qrh Q3A Q0x Qci QhC Qac.
Import QdS Qdy QAl Qa7.
 
Definition copy_call:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")
[Op asm.Add[gas_load(strlit "ev")24;Var Local(strlit "out_start")];gas_load(strlit "ev")144;Var Local(strlit "actual")].
Lemma cc_eq:cleanup_copy=DecCall(strlit "actual")One(strlit "min")[Var Local(strlit "out_size");child_gas_load 128]
(If(Cmp NotEqual(Var Local(strlit "actual"))(panLang.Const(n2w 0)))copy_call panLang.Skip).
Proof. reflexivity. Qed.

Lemma cleanup_memcpy_operands {F}(s u:state 64 F) q args size:
code s=guest_table ->has_word s(strlit "out_size")size ->
lreach cleanup_copy s q u ->calls_here q(strlit "memcpy")args ->
forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->
exists len,eval s(child_gas_load 128)=Some(ValWord len) /\
w2n n=N.min(w2n size)(w2n len) /\0<w2n n /\
forall base off,eval s(gas_load(strlit "ev")24)=Some(ValWord base) ->
has_word s(strlit "out_start")off ->d=(base+off)%w.
Proof.
intros C Size R Here.
rewrite cc_eq in R.
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & val & z & En & Call & Sh & R1)];[notsite Here|].
pose proof En as(vs & Args & Look & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args.
destruct(eval s(child_gas_load 128)) as[loaded|] eqn:Read;[|discriminate Args].
destruct(scalar_load_word _ _ _ Read) as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min") with (select_name true) in Look.
pose proof(guest_select true size len _ _ _ (dec_clock s) z val Look Call) as ->.
unfold lookup_code in Look;rewrite select_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls(dec_clock s)) z _ C Call) as Same.
set(actual:=select_word true size len) in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z)) in *.
assert(Fr:state_frame st=state_frame s) by exact Same.
assert(A:FLOOKUP(locals st)(strlit "actual")=Some(ValWord actual))by(unfold st;exact(setv_here _ _ _)).
assert(Bound:w2n actual=N.min(w2n size)(w2n len))by(unfold actual;rewrite selected_nat;reflexivity).
destruct(lreach_if _ _ _ _ _ _ R1)as[(-> & _)|(gw & Gw & Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply lreach_leaf in Rb;[subst q;notsite Here|intros rr ww LL;inversion LL]. }
change(lreach copy_call st q u)in Rb;unfold copy_call in Rb;apply lreach_plain2 in Rb;destruct Rb as(-> & ->).
cbn[calls_here]in Here;destruct Here as[_ <-].
intros d src n Av;destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1 & _ & A3).
cbn[eval]in A3;rewrite A in A3;injection A3 as <-.
exists len;split;[reflexivity|split;[exact Bound|split]].
- destruct(N.eq_dec(w2n actual)0)as[Zero|Pos];[|lia].
assert(A0:actual=n2w 0)by(rewrite <-(n2w_w2n actual),Zero;reflexivity).
cbn[eval]in Gw;rewrite A,A0 in Gw;vm_compute in Gw;injection Gw as <-;vm_compute in Nz;discriminate Nz.
- intros base off Base Off.
assert(Ho:has_word st(strlit "out_start")off)by(unfold st,has_word;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(gas_load(strlit "ev")24)=Some(ValWord base))by(change(eval(state_frame st)(gas_load(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
pose proof(sum_of_loads st(gas_load(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Ho)as Dst;rewrite Dst in A1;now injection A1.
Qed.

Theorem cleanup_bulk {F}(s u:state 64 F) q f args rec:code s=guest_table ->output_window s rec ->
lreach cleanup_copy s q u ->calls_here q f args ->bulk_f f=true ->bulk_below u f args rec.
Proof.
intros C(size & Size & Window) R Here Bf.
destruct(bulk_cases f Bf)as[->| ->];[exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(cleanup_memcpy_operands s u q args size C Size R Here d src n Av)as(len & _ & Min & Pos & Dst).
destruct Window as[->|(base & off & Base & Off & Bound)].
- change(w2n(n2w 0:word 64))with 0 in Min;lia.
- rewrite(Dst base off Base Off);lia.
Qed.
Ltac skipseq P R Here:=let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[?Rl|(?w & ?Ew & P' & R')]];
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _ |- _=>pose proof(allcalls_reach _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];
clear P R;rename P' into P;rename R' into R.
Import QnI QsO Qnz.
Local Opaque evaluate guest_table guestAst.
Lemma cleanup_message_arm {F} (ds s:state 64 F):
evaluate(If(Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0))) failed_message_arm returned_message_arm,ds)=(None,s) ->
exists arm,(arm=failed_message_arm \/ arm=returned_message_arm) /\evaluate(arm,ds)=(None,s).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval ds _)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))in Run;eauto.
Qed.

Lemma global_assign_view {F} key e(s t:state 64 F):
evaluate(Assign Global key e,s)=(None,t) -> memory t=memory s /\ locals t=locals s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run;[|discriminate];destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-;split;reflexivity|discriminate].
Qed.
Lemma skipped_creation_identity {F} (s mid:state 64 F) w:
eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=false ->evaluate(creation_finish_prefix,s)=(None,mid) ->mid=s.
Proof.
intros Test Message Run;apply Bool.negb_false_iff in Message;apply bool_decide_spec in Message;subst w.
set(yes:=match creation_finish_prefix with If _ a _=>a|_=>panLang.Skip end).
pose proof(if_zero_enter _ yes panLang.Skip s mid None Test Run)as Skip.
rewrite evaluate_eqn in Skip;injection Skip as <-;reflexivity.
Qed.
Lemma switched_parent_binding {F}(en:state 64 F) actual ch value rec parent:
eval en(Var Global(strlit "cur_cont"))=Some actual ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell en rec 0=panSem.Word parent ->
eval(set_var(strlit "child")ch(set_var(strlit "rec")actual en))(read_record 0)=Some value ->value=ValWord parent.
Proof.
intros R Cur Cell Read;change(FLOOKUP(globals en)(strlit "cur_cont")=Some actual)in R;rewrite Cur in R;injection R as <-.
lazymatch type of Read with eval ?st _ = _ => apply(record_value st rec 0 parent value);[|exact Cell|exact Read] end.
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma switch_sets_parent {F}(sn mid ds:state 64 F) e parent:
has_word sn(strlit "parent")parent ->
evaluate(Assign Global(strlit "ev")(Var Local(strlit "parent")),sn)=(None,mid) ->
evaluate(Assign Global(strlit "cur_cont")e,mid)=(None,ds) ->
FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent).
Proof.
intros Par A B;rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;rewrite Par in A.
destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval _ e)as[v|]in B;[|discriminate].
destruct(is_valid_value _ _ _ _)in B;[injection B as <-|discriminate].
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Ltac keepseq P R Here E:=let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[?Rl|(?w & E & P' & R')]];
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _ |- _=>pose proof(allcalls_reach _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];
clear P R;rename P' into P;rename R' into R.
Lemma finish_copy_arm_parent {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists ds arm s,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
memory ds=memory e /\(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\(arm=failed_message_arm \/arm=returned_message_arm) /\ evaluate(arm,ds)=(None,s) /\
lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros R Here.
pose proof(Qa7.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rl2 Here)as I;vm_compute in I;exact I. }
lazymatch type of Arm with evaluate(_,?ds)=_ =>
destruct(cleanup_message_arm ds w3z Arm)as(arm & Which & Run);
exists ds,arm,w3z;split;[exact P|split;[|split;[|exact(conj Which(conj Run(conj P3 R3)))]]] end.
all:destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
all:destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).

all:pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
all:cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
all:lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
- now rewrite Mrec,Mev,Same.
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.

Lemma finish_copy_arm_memory {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists ds arm s,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
memory ds=memory e /\ (arm=failed_message_arm \/arm=returned_message_arm) /\ evaluate(arm,ds)=(None,s) /\
lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros Site Here;destruct(finish_copy_arm_parent e u q args Site Here)
as(ds & arm & s & D & Mem & _ & Which & Run & Scope & Copy);exists ds,arm,s;auto 8.
Qed.

Lemma finish_to_cleanup {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists s,lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros Site Here;destruct(finish_copy_arm_memory e u q args Site Here)
as(ds & arm & s & _ & _ & _ & _ & Scope & Copy);now exists s.
Qed.
 



Import Parameters.
Import QLM QKj.
End QJl.

Module QLU.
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
Import QJl QzB Qa7 QxW QdS QAl Qdy Ql8 QjD QnI QsO Qnz Qt9 Qwu QY QmE Qaq QaK Qan QdP QdZ QQ Qct QbM Qad QN QT QJ Ql5 QU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma call_leaf {F} o f xs(s u:state 64 F) q:lreach(panLang.Call o f xs)s q u ->
match o with Some(_,Some _)=>False|_=>True end ->q=panLang.Call o f xs /\u=s.
Proof.
intros R H;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & _)];[exact E|exfalso].
inversion L;subst;exact H.
Qed.
Lemma global_assign_keys {F} key ex(s t:state 64 F):evaluate(Assign Global key ex,s)=(None,t) ->
(exists v,eval s ex=Some v /\FLOOKUP(globals t)key=Some v) /\(forall k,k<>key ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s ex)as[v|]eqn:V in Run;[|discriminate].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate].
split;[exists v;split;[exact V|cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]]|].
intros k N;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst;contradiction|reflexivity].
Qed.

Definition message_push_prefix {F}(ds u:state 64 F):=
(exists a b c,evaluate(rollback_child_call,ds)=(None,a) /\evaluate(child_merge_call,a)=(None,b) /\
evaluate(refund_if_charged,b)=(None,c) /\evaluate(message_set_retdata,c)=(None,u)) \/
(exists a,evaluate(incorporate_success_call,ds)=(None,a) /\evaluate(message_set_retdata,a)=(None,u)).

Lemma finish_push_message {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
message_push_prefix ds u.
Proof.
intros R Here.
pose proof(Qa7.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
destruct(global_assign_keys _ _ _ _ SetRec)as(_ & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold message_push_prefix.
+ left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(b & Eb & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|[Rx|(c & Ec & Pa3 & Ra3)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> & _)|[Rx|(x & Ex & Pa4 & Ra4)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_ & ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
+ right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(x & Ex & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra2 Logic.I)as(_ & ->).
exists a;split;[exact Ea|exact Ex].
Qed.

Import Qab Qaa.
Lemma placed_stack_frame {F}(s t:state 64 F) ev:memory t=memory s ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->placed_stack s ev ->placed_stack t ev.
Proof.
intros Mem Fp Sp(base & sp & cap & fp & top & C8 & C16 & C232 & Rest).
exists base,sp,cap,fp,top;unfold gas_cell in *;rewrite Mem,Fp,Sp;auto.
Qed.

 





Theorem message_push_writable_room {F}(e u:state 64 F) q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
return_room e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\placed_stack u parent /\writable_stack u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent prev)by exact(room_memory e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_room ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea) Acc Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_room ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
Qed.

Theorem message_push_writable_keys {F}(e u:state 64 F) q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
return_room e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\placed_stack u parent /\writable_stack u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent prev)by exact(room_memory e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_room ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Evds Kf Ea) Acc Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Evds Kf Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_room ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
Qed.
End QLU.

Module QKL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qr7 QMo QKJ QB3 QGY QSB QJP QQf Qbt QbC Qa4 QaK QbM QU QN QT QJ Qaf Qab QQ Qlp QeH Qah QaE QiL QY QaT ProtectedGlobal QIV Qqk QdM Qan Qaw Qas Qb5 Qgc QkI QkS QbS Qbl Qad Qae QaD Qac Qaq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QKj Q4d Q3n QHw QaG Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0 Qaj.
Import Qci QaL Qag Q4x QeT Qax Qah QcO Qc8 QjH QdM QSB QJ.
 
Import Qa7 QYz Qaa Q1F Ql8 QjD QaM QYy Qut.
Import lemmas.
 
Import QH6 Qan.
 
Fixpoint lsub(p:prog 64):list(prog 64):=p::match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>lsub b
| Seq a b|If _ a b=>lsub a++lsub b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>lsub h
| _=>[] end.
Lemma lsub_closed:forall root p,List.In p(lsub root) ->forall r,List.In r(lsub p) ->List.In r(lsub root).
Proof.
fix IH 1;intros root p I r J.
destruct root as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[lsub]in I|-*;destruct I as[<-|I];try exact J;right;try contradiction.
- exact(IH b p I r J).
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- exact(IH b p I r J).
- destruct o as[[d[[t[k h]]|]]|];try contradiction;exact(IH h p I r J).
- exact(IH b p I r J).
Qed.
Lemma head_in p:List.In p(lsub p).
Proof. destruct p;left;reflexivity. Qed.
Lemma lchild_sub {F} p(s:state 64 F) q u:lchild p s q u ->List.In q(lsub p).
Proof.
intros L;destruct L;cbn[lsub];first[left;reflexivity|right;
first[exact(head_in _)|apply in_or_app;left;exact(head_in _)|apply in_or_app;right;exact(head_in _)
|destruct(negb _);apply in_or_app;[left|right];exact(head_in _)]].
Qed.
Lemma lreach_sub {F} root(start u:state 64 F) q:lreach root start q u ->List.In q(lsub root).
Proof.
intros R;induction R as[|p s q u R IH L];[destruct root;left;reflexivity|].
exact(lsub_closed root p IH q(lchild_sub p s q u L)).
Qed.
Definition calls_exception(p:prog 64):bool:=match p with
| panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "frame_exception") |_=>false end.
Example finish_no_exception_call:forallb(fun p=>negb(calls_exception p))(lsub(function_body guestFn_finish_child))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finish_exception_unreached {F}(fin u:state 64 F) q args:
lreach(function_body guestFn_finish_child)fin q u ->calls_here q(strlit "frame_exception")args ->False.
Proof.
intros R H;pose proof(lreach_sub _ _ _ _ R)as I.
pose proof finish_no_exception_call as All;rewrite forallb_forall in All;specialize(All q I).
destruct q;cbn[calls_here]in H;try contradiction;destruct H as[-> _];cbn[calls_exception]in All;
rewrite(proj2(bool_decide_spec _)eq_refl)in All;discriminate All.
Qed.
End QKL.

Module QNo.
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
Import QJl QzB QLU QKL Qa7 QxW QdS QAl Qdy Ql8 QjD Qrh QnI QsO Qnz Qt9 Qwu QY QmE Qaq QaK Qan QdP QdZ QQ Qct QbM Qad QN QT QJ Ql5 QU Qab Qaa Qci QbE QgD.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Fixpoint psize(p:prog 64):N:=match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>1+psize b
| Seq a b|If _ a b=>1+psize a+psize b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>1+psize h
| _=>1 end.
Lemma lsub_size:forall p r,List.In r(lsub p) ->psize r<=psize p.
Proof.
fix IH 1;intros p r I.
destruct p as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[lsub]in I;destruct I as[<-|I];try lia;try contradiction.
- pose proof(IH b r I);cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
- destruct o as[[d[[t[k h]]|]]|];try contradiction;pose proof(IH h r I);cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
Qed.
Lemma no_reach {F} X(s u:state 64 F) q:N.ltb(psize X)(psize q)=true ->~lreach X s q u.
Proof. intros L R;apply N.ltb_lt in L;pose proof(lsub_size X q(lreach_sub X s u q R));lia. Qed.
Ltac szdiff E:=apply(f_equal psize)in E;vm_compute in E;discriminate E.
Ltac dstep P R1 R2:=
let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let v:=fresh "v" in let v':=fresh "v" in
let E:=fresh "E" in let E':=fresh "E" in let Hv:=fresh "Hv" in
destruct(tdecl _ _ _ _ _ _ _ _ _ P R1)as[(E & _)|(v & E & P1 & Ra)];[exfalso;szdiff E|];
destruct(tdecl _ _ _ _ _ _ _ _ _ P R2)as[(E' & _)|(v' & E' & _ & Rb)];[exfalso;szdiff E'|];
rewrite E in E';injection E' as Hv;subst v';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.
Ltac sstep P R1 R2:=
let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let w:=fresh "w" in let w':=fresh "w" in
let E:=fresh "E" in let E':=fresh "E" in let Rl:=fresh "Rl" in let Hw:=fresh "Hw" in
destruct(tseq _ _ _ _ _ _ _ P R1)as[(E & _)|[Rl|(w & E & P1 & Ra)]];
[exfalso;szdiff E|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];
destruct(tseq _ _ _ _ _ _ _ P R2)as[(E' & _)|[Rl|(w' & E' & _ & Rb)]];
[exfalso;szdiff E'|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];
rewrite E in E';injection E' as Hw;subst w';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.

Theorem dispatch_unique {F}(e d1 d2:state 64 F):
lreach(function_body guestFn_finish_child)e finish_dispatch d1 ->lreach(function_body guestFn_finish_child)e finish_dispatch d2 ->d1=d2.
Proof.
intros R1 R2.
pose proof(Qa7.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R1,R2;cbn[guestFn_finish_child body]in R1,R2.
match type of R1 with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 dstep P R1 R2.
do 3 sstep P R1 R2.
destruct(tseq _ _ _ _ _ _ _ P R1)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(tseq _ _ _ _ _ _ _ P R2)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
Qed.

 
Lemma finish_min_message {F}(e s:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q s ->calls_here q(strlit "min")args ->
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof.
intros R Here.
pose proof(Qa7.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
destruct(global_assign_keys _ _ _ _ SetRec)as((cv & Cv & Cc) & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- destruct(scalar_load_word _ _ _ Cv)as(cw & ->);exists cw;exact Cc.
Qed.
Corollary finish_cleanup_message {F}(e s:state 64 F):
lreach(function_body guestFn_finish_child)e cleanup_copy s ->
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof. intros R;refine(finish_min_message e s _ _ R _);rewrite cc_eq;split;reflexivity. Qed.

 





Theorem saved_keep_room {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->gas_cell fin rec0 0=panSem.Word parent0 ->
frame_record parent0 ->placed_stack fin parent0 ->
return_room fin parent0 prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent0 /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
forall ds arm s len parent rec,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(finish_cleanup_message fin s Scope)as(d & Pd & _ & EvF & Kf & cw & Cw).
pose proof(dispatch_unique fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold active_child in A;rewrite Ev0 in A;injection A as <-.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Dispatch))as Ms.
assert(Pds:placed_stack ds parent0)
by(apply(placed_stack_frame fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent0 prev)by exact(room_memory fin ds parent0 prev Mem Room).
assert(St:startup_stack ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd) Pds))).
destruct Which as[->| ->].
- exact(failed_arm_buffer_room ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap
(fun a Ra=>Roll ds a Dispatch Mem Ra) Run 24 ltac:(unfold buffer_offset;auto)).
- exact(returned_arm_buffer_room ds s parent0 cw prev Ms Fr St Roomd Low Gap
(fun a Ra=>Merge ds a Dispatch Mem Ra) Run 24 ltac:(unfold buffer_offset;auto)).
Qed.

Theorem saved_keep_keys {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->gas_cell fin rec0 0=panSem.Word parent0 ->
frame_record parent0 ->placed_stack fin parent0 ->
return_room fin parent0 prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent0 /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
forall ds arm s len parent rec,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(finish_cleanup_message fin s Scope)as(d & Pd & _ & EvF & Kf & cw & Cw).
pose proof(dispatch_unique fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold active_child in A;rewrite Ev0 in A;injection A as <-.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Dispatch))as Ms.
assert(Pds:placed_stack ds parent0)
by(apply(placed_stack_frame fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent0 prev)by exact(room_memory fin ds parent0 prev Mem Room).
assert(St:startup_stack ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd) Pds))).
destruct Which as[->| ->].
- exact(failed_arm_buffer_room ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap
(fun a Ra=>Roll ds a Dispatch Mem Ev0 Kf Ra) Run 24 ltac:(unfold buffer_offset;auto)).
- exact(returned_arm_buffer_room ds s parent0 cw prev Ms Fr St Roomd Low Gap
(fun a Ra=>Merge ds a Dispatch Mem Ev0 Kf Ra) Run 24 ltac:(unfold buffer_offset;auto)).
Qed.
End QNo.

Module QyB.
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
Import QJl QzB QLU QKL Qa7 QxW QdS QAl Qdy Ql8 QjD Qrh QnI QsO Qnz Qt9 Qwu QY QmE Qaq QaK Qan QdP QdZ QQ Qct QbM Qad QN QT QJ Ql5 QU Qab Qaa Qci QbE QgD.
Open Scope N_scope.
Import QNo Qgh Qvx Q23 QAs QNO QFe Qau QaF QaN Qb2 Qar Qia.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Ltac d1 P R:=let P1:=fresh "P" in let R1:=fresh "R" in let v:=fresh "v" in let E:=fresh "Ev" in let E0:=fresh "E" in
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(E0 & _)|(v & E & P1 & R1)];[exfalso;szdiff E0|];clear P R;rename P1 into P;rename R1 into R.
Ltac s1 P R E:=let P1:=fresh "P" in let R1:=fresh "R" in let w:=fresh "w" in let E0:=fresh "E" in let Rl:=fresh "Rl" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(E0 & _)|[Rl|(w & E & P1 & R1)]];
[exfalso;szdiff E0|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];clear P R;rename P1 into P;rename R1 into R.
Lemma dispatch_child {F}(e ds:state 64 F):lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
FLOOKUP(locals ds)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(Qa7.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(global_assign_view _ _ _ _ SetRec)as(_ & Lrec);destruct(global_assign_view _ _ _ _ SetEv)as(_ & Lev).
rewrite Lrec,Lev,(frame_slot_sound(strlit "child") creation_finish_prefix eq_refl _ _ None Create Logic.I).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.

 
Definition rollback_ready {F}(s:state 64 F)(child:word 64):=
(snapshot_covers(memory s)child 168 264 /\snapshot_covers(memory s)child 176 272) \/
exists hp a b,child_access_rows s hp child a b /\w2n hp<=w2n child.
Lemma rollback_ready_fields {F}(s t:state 64 F)(child parent:word 64):
mapped s ->has_word s(strlit "child")child ->frame_record child ->frame_record parent ->w2n child<=w2n parent ->
rollback_ready s child ->evaluate(rollback_child_call,s)=(None,t) ->parent_fields s t parent.
Proof.
intros M Ch Fc Fp Le[(A & B)|(hp & a & b & (Ac & St & A20 & S52 & AR & SR & Away & _) & Floor)] E.
- destruct(source_work_total statement_steps rollback_child_call s)as(k & W).
destruct(unchanged_child_rollback_call s t child k M Ch A B E W)as(_ & Mem & _).
intros i _;unfold gas_cell;apply Mem.
- exact(rollback_parent_fields s t child hp a b parent M Ch Floor Fc Fp Le Ac St A20 S52 AR SR Away E).
Qed.
Lemma rollback_ready_frame {F}(s t:state 64 F) child:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
rollback_ready s child ->rollback_ready t child.
Proof.
intros Mem Dom Byte[(A & B)|(hp & a & b & R & Floor)];[left;rewrite Mem;exact(conj A B)|right].
exists hp,a,b;exact(conj(rollback_rows_same_heap s t hp child a b Mem Dom Byte R) Floor).
Qed.

 



Import SourceSemantics.
Import Qqo Qac QrG.
 
Lemma dispatch_roll_frame {F}(fin:state 64 F)(ev parent:word 64):
mapped fin ->active_child fin ev ->frame_record ev ->frame_record parent ->w2n ev<=w2n parent ->rollback_ready fin ev ->
forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent.
Proof.
intros M Ev Fc Fp Le Ready ds a D Mem _ _ Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ D))as Md.
assert(Ch:has_word ds(strlit "child")ev)by(unfold has_word;rewrite(dispatch_child fin ds D);exact Ev).
assert(Rd:rollback_ready ds ev).
{ apply(rollback_ready_frame fin ds ev Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ D))|exact Ready]. }
exact(rollback_ready_fields ds a ev parent Md Ch Fc Fp Le Rd Run).
Qed.



 
Definition creation_rest:=match drop_declarations 11(function_body guestFn_finish_child)with Seq _ r=>r|_=>panLang.Skip end.
Lemma no_reach_sz {F} X(s u:state 64 F) q:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=false ->~lreach X s q u.
Proof.
intros H R;pose proof(lreach_sub X s u q R)as I.
assert(T:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=true)by(apply existsb_exists;exists q;split;[exact I|apply N.eqb_refl]).
congruence.
Qed.
Lemma lchild_size {F} p(s:state 64 F) r w:lchild p s r w ->(exists g b,p=While g b) \/psize r<psize p.
Proof. intros L;destruct L;first[left;do 2 eexists;reflexivity|right;cbn[psize];try destruct(negb _);lia]. Qed.
Lemma lreach_self {F} p(s u:state 64 F):(forall g b,p<>While g b) ->lreach p s p u ->u=s.
Proof.
intros NW R;destruct(lreach_first _ _ _ _ R)as[(_ & ->)|(r & w & L & R')];[reflexivity|exfalso].
destruct(lchild_size _ _ _ _ L)as[(g & b & E)|Lt];[exact(NW g b E)|].
pose proof(lsub_size r p(lreach_sub r w u p R'));lia.
Qed.
Lemma creation_rest_reach {F}(e sn mid:state 64 F):
lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
lreach(function_body guestFn_finish_child)e creation_rest mid.
Proof.
intros R Run.
pose proof(Qa7.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,creation_finish_prefix<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(lreach_self _ _ _ NW Rl)as ->.
exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run)).
- exfalso;refine(no_reach_sz _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.

 
Lemma dispatch_run {F}(e ds:state 64 F):lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
exists sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
memory ds=memory mid /\locals ds=locals mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)).
Proof.
intros R.
pose proof(Qa7.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec);destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "parent") creation_finish_prefix eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid)=>exists sn,mid end.
split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[now rewrite Mrec,Mev|split;[now rewrite Lrec,Lev|]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.

 
Lemma creation_roll_frame {F}(fin:state 64 F)(rec ev parent:word 64):
mapped fin ->active_child fin ev ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell fin rec 0=panSem.Word parent ->
frame_record ev ->frame_record parent ->w2n ev<=w2n parent ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid ev) ->
forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent.
Proof.
intros M Ev Cur Word Fc Fp Le Ready ds v a D Run.
destruct(dispatch_run fin ds D)as(sn & mid & Lsn & Frame & Ch & Cr & Mem & Loc & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ D))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:has_word(set_var(strlit "empty")v ds)(strlit "child")ev).
{ unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child fin ds D);exact Ev. }
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Frame;exact(proj1 M)).
assert(Rx:rollback_ready(set_var(strlit "empty")v ds)ev).
{ apply(rollback_ready_frame mid _ ev).
- exact Mem.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(state_frame sn)=ordinaryDomain);rewrite Frame;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(mapped_preserved _ _ _ _ Cr Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ D)),(evaluated_byte_order _ _ _ _ Cr).
change(be fin=be(state_frame sn));rewrite Frame;reflexivity.
- exact(Ready sn mid Lsn Frame Cr). }
exact(rollback_ready_fields _ a ev parent Mx Chx Fc Fp Le Rx Run).
Qed.
End QyB.

Module Qa5C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import QahH Q7l QyB QY QZ Qac QFW QcC Qc2 QhN QcG.
Definition authorization_recipient_seed {F}(en:state 64 F):=exists msg key hp,
eval en authorization_msg=Some(ValWord msg) /\heap_ptr_at en hp /\w2n msg+176<=w2n hp /\
sourceBase<=w2n key /\w2n key+27<=w2n hp /\gas_cell en msg 32=Word key.

Lemma recipient_value_at {F}(s:state 64 F)msg key value:
has_word s(strlit "msg")msg ->gas_cell s msg 32=Word key ->eval s recipient_read=Some value ->value=ValWord key.
Proof.
intros M Cell E.
change(match eval s(increment(strlit "msg")(n2w 32))with
|Some(Val(Word a))=>mem_load One a(memaddrs s)(memory s)(structs s)|_=>None end=Some value)in E.
rewrite(increment_eval _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _)in E;try discriminate E.
change(memory s(msg+n2w 32)%w=Word key)in Cell;rewrite Cell in E;injection E as <-;reflexivity.
Qed.

Theorem initialized_recipient_key input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->authorization_recipient_seed en ->recipient_key_below en.
Proof.
intros D start Root(msg & key & hp & Read & Hp & Room & Low & High & Slot) u tab value R Named Actual.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(lr0 deleg_body en)as P.
rewrite written_prefix_shape in R.
change(lreach deleg_body en (Dec (strlit "msg") One authorization_msg
(Dec(strlit "te")One(authorization_read 8)(Dec(strlit "benv")One(authorization_read 0)
(DecCall(strlit "written")One(strlit "htab_new")authorization_table_args written_tail)))) en)in P.
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(Bad & _)|(v & V & P1 & R1)];[discriminate Bad|rewrite Read in V;injection V as <-].
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[(Bad & _)|(te & T & P2 & R2)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad & _)|(ben & Bn & P3 & R3)];[discriminate Bad|].
set(caller:=set_var(strlit "benv")ben(set_var(strlit "te")te(set_var(strlit "msg")(ValWord msg)en)))in *.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(Bad & _)|(body & ls & rt & rv & fin & Enter & Run & _ & P4 & R4)];[discriminate Bad|].
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ P3))as At.
destruct constructor_heap_checks as(W & I & F).
destruct(source_heap_region start caller constructor_binding (DecCall(strlit "written")One(strlit "htab_new")authorization_table_args written_tail)
M(declaration_base _ _ _ D) W I eq_refl eq_refl F eq_refl At)as(h & Ptr & Base & Limit & Align).
change(heap_ptr_at en h)in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(authorization_table_entry caller body ls rt (proj1 Me)Enter)as(-> & KL & Cap).
destruct(returned_record_constructor (set_locals ls(dec_clock caller))fin hp 20 24 4 rv Me Hp Base Limit Align
ltac:(vm_compute;reflexivity) KL Cap Run)as(-> & stop & New).
set(gate:=set_var(strlit "written")(ValWord hp)(set_locals(locals caller)fin))in *.
assert(Cell:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
pose proof(constructor_heap_prefix (set_locals ls(dec_clock caller))fin hp _ Me Hp Limit Run _ Cell)as Kept.
assert(Written:has_word gate(strlit "written")hp)by apply cont_here.
rewrite written_first_site in P4,R4.
destruct(tseq _ _ _ _ _ _ _ P4 R4)as[(Bad & _)|[Inside|(z & Insert & P5 & R5)]].
- discriminate Bad.
- destruct(lreach_first _ _ _ _ Inside)as[(Bad & _)|(? & ? & L & _)];[discriminate Bad|inversion L].
- destruct(first_written_effect _ _ _ _ _ (path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P4)) Written New Insert)
as(_ & Loc & _ & _ & Old).
rewrite recipient_prefix_shape in P5,R5.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P5 R5)as[(Bad & _)|(rd & rl & rr & val & mid & Call & Zero & _ & P6 & R6)];[discriminate Bad|].
pose proof(lreach_self (Seq optional_recipient before_set_for) _ _ ltac:(intros;discriminate) R6)as ->.
destruct Call as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ (proj1 Me)P5)in Look.
pose proof(arithmetic_reader_sound 2 (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) vs rd rl rr Look
(set_locals rl(dec_clock z))mid _ (lreach_code _ _ _ _ (proj1 Me)P5) Zero)as Data.
set(cond:=set_var(strlit "vz")val(set_locals(locals z)mid))in *.
assert(Names:forall n,n<>strlit "vz" ->FLOOKUP(locals cond)n=FLOOKUP(locals gate)n).
{ intros n Ne;unfold cond;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
unfold has_word in Named;rewrite Names in Named by discriminate;rewrite Written in Named;injection Named as <-.
assert(Msg:has_word cond(strlit "msg")msg).
{ unfold has_word;rewrite Names by discriminate;unfold gate,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mem:gas_cell cond msg 32=gas_cell z msg 32)by exact(f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Data)).
assert(GateCell:gas_cell gate msg 32=gas_cell en msg 32)by exact Kept.
assert(Final:gas_cell cond msg 32=Word key)by(exact(eq_trans Mem(eq_trans (Old _ (or_introl Cell))(eq_trans GateCell Slot)))).
exists key;exact(conj(recipient_value_at cond msg key value Msg Final Actual)(conj Low High)).
Qed.

Import Qt8 QaQ.
End Qa5C.

Module QbH3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbsT Qa8d QbMr QafA QagX Qoj QaQK QdM Qkq SiteEm Qa7 Qc8 QJ Qan Qaf QG QQ QT QN Qab Qlu Qdy.
Open Scope N_scope.
Local Opaque evaluate.

Import QbnA Qb3J Qa6T Qbgs QbY Qax Qao QjU Qaa.
Definition delete_call (p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "jdel")
|_=>false end.
Example delegated_destroy_check:
forallb(fun p=>negb(delete_call p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||
forallb(fun p=>negb(delete_call p))(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegated_destroy_site {F} mark(en s:state 64 F) site:
forallb(fun p=>negb(mark p))(subs deleg_body)=true ->
forallb(fun g=>bool_decide(g=strlit "destroy_storage") || forallb(fun p=>negb(mark p))(subs(bodyof g)))sender_callees=true ->
code en=guest_table ->reached deleg_body en site s ->mark site=true ->
exists u,reached deleg_body en (function_body guestFn_destroy_storage)u /\ lreach(function_body guestFn_destroy_storage)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A & B & _).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;subst g;
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.

Theorem delegated_destroy_caller {F}(en s:state 64 F) site:
code en=guest_table ->reached deleg_body en site s ->delete_call site=true ->
exists u,reached deleg_body en (function_body guestFn_destroy_storage)u /\ lreach(function_body guestFn_destroy_storage)u site s.
Proof. exact(delegated_destroy_site delete_call en s site (proj1 delegated_destroy_check)(proj2 delegated_destroy_check)). Qed.

Theorem delegated_destroy_origin {F}(en z:state 64 F):
code en=guest_table ->reached deleg_body en(journal_root true)z ->
exists writer,reached deleg_body en(function_body guestFn_destroy_storage)writer /\
reached(function_body guestFn_destroy_storage)writer(journal_root true)z.
Proof.
intros C At;destruct journal_origin_checks as(Names & Parents & _).
destruct(reached_incoming journal_function_start(fun _=>false)Qa6T.journal_name Names Parents
deleg_body en z (journal_root true) C eq_refl eq_refl At eq_refl)
as(p & s & Prior & _ & [Bad|(f & xs & ls & rt & N & Here & Enter & ->)]);[discriminate Bad|].
assert(Name:f=strlit "jdel").
{ unfold Qa6T.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[|reflexivity].
pose proof Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ Prior)(jname_declaration false)Look)as Bad;discriminate Bad. }
subst f;assert(D:delete_call p=true)by(destruct p;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(delegated_destroy_caller en s p C Prior D)as(w & W & L).
exists w;split;[exact W|exact(enter_observed_call _ w p s _ xs _ ls rt(lreach_reached _ _ _ _ L)Here Enter)].
Qed.
End QbH3.

Module Qdjm.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT Quz QU QaG QQ Qat Qab QJ Qia Qbh QaH QN Qar QG Qad QaX Qae.

Open Scope N_scope.
Local Opaque evaluate.

Theorem returning_delete_cell_above_heap {F}(s t:state 64 F)hp row ret a:
reusable_instance_ready s hp row ->w2n hp<=w2n heap_limit ->code s=guest_table ->
has_word s(strlit "t")(table_address row) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Ready Hi Code Tab Run Above.
apply(runtime_delete_writes s t row hp ret Ready Code Tab Run a).
destruct Ready as(Base & Width & Stride & Arrays).
intros(b & n & Segment & Cell & CellEnd).
destruct(reusable_table_contents_segments s hp _ _ _ _ Arrays Base Stride b n Segment)
as(_ & _ & End).
change scratchStart with (w2n heap_limit) in Above;lia.
Qed.
End Qdjm.

Module Qbp5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QY QT QL9 Qani QU QaE QQ Qab Qac QJ Quz QaCr QaH Qdjm QMq QN Qar QaJ QaS Qae.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation table_del := (function_body guestFn_htab_del).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem returning_clear_storage_mark_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run High.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & _).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;exact(reusable_set_high s t hp row key(n2w 1)ret Ready Hp Hi
(path_mapped _ _ _ _ Map Visit)T K V Run a High).
Qed.

Theorem returning_clear_storage_delete_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run High.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep)].
- exact(f_equal(fun data=>fst data a)Early).
- assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(returning_delete_cell_above_heap inside last hp row v a Ready Hi
(proj1(path_mapped _ _ _ _ Map Seen))Table Eval High).
exact(Keep a High).
Qed.
End Qbp5.

Module Qcy6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qaw QY QT QL9 Qani QU QaE QQ Qab Qac QJ Qia QkB QaCr QaH QuG QMq Qam Qar QaJ Qad QaS.

Open Scope N_scope.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma message_word_in_interval(msg fence first a:word 64):
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
contained_word msg 176 a ->contained_word fence (w2n first-w2n fence)a.
Proof. unfold contained_word;lia. Qed.

Theorem returning_clear_storage_mark_keeps_message_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Low:88<=w2n fence)
by(exact(proj1(Bounds _ _ Own))).
exact(reusable_set_segment s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run fence(w2n first-w2n fence)a
Low ltac:(lia)ltac:(lia)((proj1(apart_as_segments _ _))Apart _ _ Own)
(message_word_in_interval msg fence first a Fence Msg Cell)).
Qed.

Theorem returning_clear_storage_delete_keeps_message_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _).
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & Domain & Byte & Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Disjoint:apart_from(fun b len=>b=fence /\len=w2n first-w2n fence)row).
{ intros b len b' len' [-> ->] Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(runtime_delete_writes inside last row next v Ready (proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(apart_cell row fence (w2n first-w2n fence)a Disjoint(message_word_in_interval msg fence first a Fence Msg Cell))).
unfold contained_word in Cell;apply Writes;[left;lia|lia].
Qed.
End Qcy6.

Module Qcy7.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU QZ QaD QQ Qg0 QhL Qac QkB Qbh QaH QCh Qam Qar QaJ Qpt Qad QaX Qb2 Qae.

Open Scope N_scope.

Theorem runtime_key_set_keeps_read_indexes {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
gas_cell s(owner_record owner bs tx msg)(record_offset spec)=Word(table_address selected) ->
truncate_row s hp selected ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp selected key ->
read_indexes s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from owns row ->apart_from(instance_segments row)selected) ->
mapped s ->has_word s(strlit "t")(table_address selected) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)
as(stop & target & Next & Span & Addr & Width & Done & Tables & Keep).
split;[exact Tables|].
pose proof R as(h & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop
R Indexes Heap Next (proj1 Span) Domain Byte _ _ _).
- unfold gas_cell;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents B Wide b len Seg)
as(Low & Len & Top).
exact(reusable_set_segment s t hp selected key value ret (proj1 Selected)Heap Limit Map Tab K V Run
b len cell Low Len Top
((proj1(apart_as_segments _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.

Theorem runtime_set_keeps_read_indexes {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
gas_cell s(owner_record owner bs tx msg)(record_offset spec)=Word(table_address selected) ->
truncate_row s hp selected ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address selected)(array_order(table_arrays_at selected))
(array_capacity(table_arrays_at selected))key hp(table_bytes selected) ->
read_indexes s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from owns row ->apart_from(instance_segments row)selected) ->
mapped s ->has_word s(strlit "t")(table_address selected) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
exact(runtime_key_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit (or_introl Key)Indexes Apart Map Tab K V Run).
Qed.
End Qcy7.

Module QbH4.
Import Base.
Import words.
Import finite_map.
Import list.
Import panSem pan_commonProps.
Import Qaw Qa3 QY QaD Qa2 QbL QaH Qar QaJ Qad QaS Qb2.

Open Scope N_scope.

Local Lemma row_at_index {A B:Type}(P:A->B->Prop)xs ys x:
List.Forall2 P xs ys ->List.In x xs ->
exists i y,List.nth_error xs i=Some x /\List.nth_error ys i=Some y /\P x y.
Proof.
intros Bound;induction Bound as[|a b xs ys Rel More IH];[contradiction|].
intros [<-|Member].
- exists O,b;auto.
- destruct(IH Member)as(i & y & Left & Right & Good);exists(S i),y;auto.
Qed.

Theorem runtime_transaction_read_apart {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec changed:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->List.In spec tx_rows ->record_offset spec<>8 ->
gas_cell s tx(record_offset spec)=Word(table_address changed) ->reusable_instance_ready s hp changed ->
forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from(instance_segments row)changed.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Heap Member Different Field Ready base off row Read Slot Live.
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
set(members:=(old++fresh)++warm)in *.
assert(Chosen:forall base spec row,represents_block_row s base spec row ->List.In row members ->
forall expected,reusable_instance_ready s hp expected ->
gas_cell s base(record_offset spec)=Word(table_address expected) ->row=expected).
{ intros base0 spec0 item Bind In Expected Rdy Cell.
destruct Bind as((_ & Value) & _ & _).
apply(reusable_address_unique s hp hp item Expected (proj1(proj1 Group item In))Rdy).
congruence. }
destruct(row_at_index _ _ _ _ Tx Member)as(i & selected & AtSpec & AtSel & Binding).
assert(InSel:List.In selected members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtSel. }
pose proof(Chosen tx spec selected Binding InSel changed Ready Field)as ->.
assert(TxAddr:List.In(table_address changed)(map table_address fresh)).
{ apply in_map;eapply List.nth_error_In;exact AtSel. }
unfold members in Unique;rewrite !map_app in Unique.
apply NoDup_app_remove_r in Unique as Outer.
assert(TxND:List.NoDup(map table_address fresh))by(now apply NoDup_app_remove_l in Outer).
pose proof(NoDup_app_disj (map table_address old) (map table_address fresh) Outer)as Between.
destruct Read as[(-> & ->)|(-> & ->)].
- assert(MemberBlock:List.In account_index_table (block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_at_index _ _ _ account_index_table Block MemberBlock)
as(j & peer & _ & AtPeer & Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen bs account_index_table peer Bind InPeer row (proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
apply(Between (table_address row));[apply in_map;eapply List.nth_error_In;exact AtPeer|now rewrite <-Eq].
- destruct(row_at_index _ _ _ (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))
as(j & peer & AtRead & AtPeer & Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen tx (Build_record_table 8 20 24 32) peer Bind InPeer row
(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
assert(AtAddress:List.nth_error(map table_address fresh)i=Some(table_address changed)).
{ rewrite List.nth_error_map,AtSel;reflexivity. }
assert(AtReadAddress:List.nth_error(map table_address fresh)j=Some(table_address row)).
{ rewrite List.nth_error_map,AtPeer;reflexivity. }
assert(InRange:(i<length(map table_address fresh))%nat).
{ apply List.nth_error_Some;rewrite AtAddress;discriminate. }
assert(Same:i=j)by(apply(proj1(List.NoDup_nth_error _)TxND i j InRange);congruence).
subst j;rewrite AtSpec in AtRead;injection AtRead as ->;apply Different;reflexivity.
Qed.
End QbH4.

Module Qbwx.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Qfy QY QT Qani QU QcS QZ QaD QQ Qa6 Qg0 Qab QhL QJ QaH Qcy7 QX7 QMq QbH4 QN Qam Qar Qaz Qbv QaJ Qpt Qad QaX QaS Qb2 Qae.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem returning_indexed_clear_storage_mark {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->reached clear_storage en table_set s ->
(forall hp row key,heap_ptr_at s hp ->gas_cell s tx 24=Word(table_address row) ->
reusable_instance_ready s hp row ->has_word s(strlit "key")key ->truncate_row s hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)) ->
evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R Map Tables Reads Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
assert(Member:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables Member Field)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field Ready K)as(Row & Query).
refine(runtime_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_mark_row row hp key(n2w 1)ret Tables Member Field Row Ptr Align Hi Query Reads _
(path_mapped _ _ _ _ Map Visit)T K V Run).
intros base off peer Which Slot Live _.
exact(runtime_transaction_read_apart s bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row
Tables Ptr Member ltac:(discriminate)Field Ready base off peer Which Slot Live).
Qed.

Theorem returning_indexed_storage_key {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
code s=guest_table ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->R s ->read_indexes s bs tx ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R Code Key (Before & After) Tables Reads Run.
set(buf:=block_key_address bs)in *.
destruct(storage_key_range s t buf ret Code Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split.
- exact(runtime_storage_key_frame s t bs pl rows n bo arr tx log builder msg fence first
Tables Before After Names Domain Byte Words).
- pose proof Tables as(hp & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr Stop (N.le_refl _) Domain Byte _ _ _).
+ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ unfold gas_cell;apply Words;left;rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);lia.
+ intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first buf 64)
by(left;apply active_key_region).
specialize(Away buf 64 b len Buffer Seg);unfold segment_apart in Away;unfold contained_word in Cell.
apply Words;lia.
Qed.
End Qbwx.

Module QbeQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QT QU Qax QbY QcO Qaf Qan QJ Qcl QN QzP Qao Qwx.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation storage_key := (function_body guestFn_sk_make).

Local Definition storage_mark(p:prog 64):bool:=
match p with Call(Some(None,None))f
[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v] =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&bool_decide(off=n2w 24) &&
bool_decide(k=strlit "k") &&bool_decide(v=n2w 1)
| _=>false end.

Local Definition mark_parent(p:prog 64):bool:=
match p with
| Seq a b=>storage_mark a &&negb(storage_mark b)
| DecCall k One f _ b=>storage_mark b&&bool_decide(k=strlit "k")&&bool_decide(f=strlit "sk_make")
| _=>false end.

Local Definition out_of_scope_parent(p:prog 64):bool:=
match p with Seq a _=>storage_mark a|_=>false end.
Local Definition nested_callees:=Eval vm_compute in call_closure 5000 [](QcO.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))nested_callees.
Local Definition unexpected_set(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")&&negb(storage_mark p)
| _=>false end.

Local Example storage_mark_checked:
origins_checked storage_mark mark_parent no_origin /\
excludes_site(disallowed_parent storage_mark mark_parent)(fun _=>true)clear_storage=true /\
forallb(excluded_entry unexpected_set in_clear)(functions guestAst)=true /\
excludes_site unexpected_set in_clear clear_storage=true /\
forallb(excluded_entry out_of_scope_parent in_clear)(functions guestAst)=true /\
excludes_site out_of_scope_parent in_clear clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example storage_key_decl:
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [in_clear].

Local Lemma reached_storage_mark {F}(en caller:state 64 F)site args:
code en=guest_table ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->storage_mark site=true.
Proof.
intros Code At Call.
destruct storage_mark_checked as(_ & _ & Sites & Safe & _).
pose proof(excluded_reach _ _ Sites _ _ _ _ Code Safe At)as Good.
destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
cbn[unexpected_set]in Good;apply Bool.negb_false_iff;exact Good.
Qed.

Theorem clear_storage_mark_uses_key_buffer {F}(en caller:state 64 F)site args buf:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->has_word caller(strlit "k")buf.
Proof.
intros Code Buf Fit At Call.
destruct storage_mark_checked as((Decl & Parents) & Root & _ & _ & Local & Scope).
pose proof(reached_storage_mark en caller site args Code At Call)as Mark.
destruct(reached_incoming storage_mark mark_parent no_origin Decl Parents clear_storage en caller site
Code Root eq_refl At Mark)as(p & s & Visit & Edge & [Parent|(f & xs & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(excluded_reach _ _ Local _ _ _ _ Code Scope Visit)as Only.
pose proof(path_code _ _ Code _ _ Visit)as Cs.
destruct p;try discriminate Parent.
- change(storage_mark p1=false)in Only.
change(storage_mark p1 &&negb(storage_mark p2)=true)in Parent.
rewrite Only in Parent;discriminate Parent.
- destruct s0;try discriminate Parent.
cbn[mark_parent]in Parent;apply andb_true_iff in Parent as[Both Name];apply andb_true_iff in Both as[_ Slot].
apply bool_decide_spec in Name,Slot;subst.
inversion Edge;subst.
+ match goal with Entry:QJ.entry_call s(strlit "sk_make")_ _ _ _|-_ =>
pose proof Entry as(vs & Operands & Lookup & Tick);
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->
end.
discriminate Mark.
+ match goal with Entry:QJ.entry_call s(strlit "sk_make")_ _ _ _|-_ =>
pose proof Entry as(vs & Operands & Lookup & Tick);
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->
end.
assert(ReachedKey:reached clear_storage en storage_key(set_locals ls(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Visit _);eapply bound_run;eassumption. }
assert(Global:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "sk_buf")=Some(ValWord buf)).
{ rewrite(transfer_table_bindings_at_reached en _ _ _ (or_intror(or_introl eq_refl))Code ReachedKey);
[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]. }
match goal with KeyRun:evaluate(storage_key,set_locals ls(dec_clock s))=(Some(panSem.Return ?ret),_)|-_ =>
pose proof(returning_storage_key_is_buffer (set_locals ls(dec_clock s)) _ buf ret Cs Global Fit KeyRun)as ->
end.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Local Lemma storage_mark_key_operand p args:
storage_mark p=true ->calls_here p(strlit "htab_set")args ->
exists field value,args=[field;Var Local(strlit "k");value].
Proof.
intros Mark Call;unfold storage_mark in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
cbn[calls_here]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix _];apply andb_true_iff in Prefix as[_ Key].
apply bool_decide_spec in Key;subst;eauto.
Qed.

Local Example storage_mark_decl:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem clear_storage_mark_entry_key {F}(en caller:state 64 F)site args buf ls rt:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->
QJ.entry_call caller(strlit "htab_set")args(function_body guestFn_htab_set)ls rt ->
has_word (set_locals ls(dec_clock caller))(strlit "key")buf.
Proof.
intros Code Buf Fit At Call Enter.
pose proof(clear_storage_mark_uses_key_buffer en caller site args buf Code Buf Fit At Call)as Key.
destruct(storage_mark_key_operand site args (reached_storage_mark en caller site args Code At Call)Call)
as(field & value & ->).
destruct Enter as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(eval caller field)as[tab|]in Args;[|discriminate Args].
destruct(eval caller value)as[val|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ At),storage_mark_decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QbeQ.

Module QbXg.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY Qh6 QT QU QZ QaD QQ Qg0 QkB Qbh QaH QCh Qarg QN Qam Qar QaJ Qpt Qad QaX Qxt QaS Qd4 Qb2 Qae.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_transaction_key_set_keeps_fields_and_regions {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer) /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(stop & target & Stop & Span & Address & Size & New & Tables & Keep).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(RecordCell:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(widen_truncate_row t hp stop other (proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(truncate_row_segments s t hp other Row Domain Byte).
assert(Apart:apart_from(instance_segments other)r).
{ exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Different) Slot (proj1 Linked) Other (proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(reusable_set_segment s t hp r key value ret (proj1 Linked)Ptr Limit Map T K V Run
b len a Low Len Top((proj1(apart_as_segments _ _))Apart b len Seg)Cell).
Qed.

Theorem returning_transaction_key_set_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(returning_transaction_key_set_keeps_fields_and_regions s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(Tables & Cells & Links & Regions).
exact(conj Tables(conj Cells Links)).
Qed.

Theorem returning_transaction_set_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))
key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
exact(returning_transaction_key_set_keeps_linked_fields s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit (or_introl Key)Map T K V Run).
Qed.
End QbXg.

Module QaKE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbl QY QT Qaw Qfy Qbp5 Qcy6 Qbwx Qani QU Qax QcS QZ QbcQ QQ Qa6 Qg0 QcO QeT Qa2 QRa Qab QeM QNU QhL Qag QbL Qaf Qan QaqN QJ Qbt QbeQ QaH QMq QbXg QN Qam Qar Qaz Qbv QaJ Qpt Qad QaX Qgo Qao Qxt QaS Qwx Qb2 Qae.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](QcO.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem indexed_storage_clear_reached_call_with_message {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
R caller /\read_indexes caller bs tx /\transaction_fields_after_record caller tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field caller tx spec) /\
(forall off,off+8<=72 ->gas_cell caller tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a) /\
(forall a,contained_word msg 176 a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _)(conj Ready(conj Reads(conj Floor(conj Linked(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
destruct(returning_indexed_clear_storage_mark en z t bs pl rows n bo arr tx log builder msg fence first
ret Map Tables Indexes Entered Supported Run)as(Next & ReadNext).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(returning_transaction_set_keeps_linked_fields z t bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query
(path_mapped _ _ _ _ Map Entered)T K V Run)as(_ & RecordCell & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(RecordCell(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(or_intror(Links spec MemberSpec))).
* split.
{ intros off FitOff;rewrite RecordCell by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High.
rewrite(returning_clear_storage_mark_keeps_high_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run High).
exact(Scratch a High). }
intros a Cell.
rewrite(returning_clear_storage_mark_keeps_message_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run Cell).
exact(Message a Cell).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(old_owned_region_keeps_transaction_fields z t bs pl rows n bo arr tx log builder msg fence first
hp hp (block_key_address bs)64 Tables Ptr Stop (N.le_refl _)Buffer (proj2 Order)Domain Byte Writes)as(Keep & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(Keep(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(Links spec MemberSpec)).
* split.
{ intros off FitOff;rewrite Keep by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High;rewrite Words;[exact(Scratch a High)|right].
change(w2n hp<=scratchStart)in Hi;pose proof(proj2 Order);lia. }
intros a Cell;rewrite Words;[exact(Message a Cell)|right].
unfold contained_word in Cell;pose proof(proj2 Order);lia.
Qed.

Theorem indexed_storage_clear_reached_call {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
R caller /\read_indexes caller bs tx /\transaction_fields_after_record caller tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field caller tx spec) /\
(forall off,off+8<=72 ->gas_cell caller tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
destruct(indexed_storage_clear_reached_call_with_message en caller site f args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked At Call Marker)
as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Links(conj Cells Scratch))))).
Qed.
End QaKE.

Module QS9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaw Qas QY QZ QaE Qfx Qbd QhL QxU Qbh QaH Qam Qar Qad Qae.

Open Scope N_scope.

Theorem runtime_journal_keeps_read_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros Tables Read Ptr Stop Al Span Before After BG TG Domain Byte Write.
split.
- exact(runtime_tables_across_journal s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After BG TG Domain Byte Write).
- pose proof Tables as(h & past & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Read Ptr Stop (proj1 Span) Domain Byte _ _ _).
+ unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(J:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents B Wide b len Seg)
as(_ & _ & Top).
specialize(Away log journal_bytes b len J Seg).
unfold contained_word in Cell;unfold segment_apart in Away;apply Write;lia.
Qed.
End QS9.

Module Qa23.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaw QY QT Qzy QU QZ QaE Qfx QaD QQ Qg0 QRa Qab Qbd QhL Qg2 Qac Qag QbL QJ Qhr QS9 QaH Qcy7 QCh QMq QbH4 QbXg Qar QaJ Qpt Qad QaX Qgo Qxt QaS Qb2 Qae.

Import Qam.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_indexed_commit_jset_keeps_fields_and_message {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
(forall z hp row key,has_word s(strlit "key")key ->reached jset s (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->
runtime_set_key z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:table_bytes row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(table_address row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot z base off(table_address q) ->truncate_row z stop q ->
apart_from(message_table_regions bs pl rows n bo arr tx log builder fence first)q ->
apart_from(instance_segments q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(runtime_transaction_read_apart z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(runtime_key_set_keeps_read_indexes z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast & ReadsLast).
destruct(returning_transaction_key_set_keeps_fields_and_regions z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_ & CellsLast & LinkedLast & Message).
split;[exact(runtime_msg_state_frame last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(read_indexes_state_frame last t bs tx End ReadsLast)|split;[|split]].
- apply(transaction_field_floor_frame s t tx Floor);intros spec MemberSpec.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell s tx(record_offset spec)).
rewrite End;change(gas_cell last tx(record_offset spec)=gas_cell s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(linked_transaction_field_data last t tx spec(f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros a Cell.
assert(OwnMsg:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Within:contained_word fence(w2n first-w2n fence)a)by(unfold contained_word in *;lia).
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold contained_word in Cell;apply Write;[left;lia|lia].
Qed.
End Qa23.

Module Qdjn.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU QZ QaG Qlz QQ Qg0 Qa2 QhL QbL Qia Qeh Qi4 QaH QbH4 Qam Qar QaJ Qad QaX QaS Qb2.

Open Scope N_scope.

Theorem runtime_transaction_delete_keeps_reads {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first spec hp selected ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
R s ->read_indexes s bs tx ->List.In spec tx_rows ->record_offset spec<>8 ->
gas_cell s tx(record_offset spec)=Word(table_address selected) ->truncate_row s hp selected ->heap_ptr_at s hp ->
mapped s ->has_word s(strlit "t")(table_address selected) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R owns Tables Reads Member Different Field Row Ptr Map Tab Run.
pose proof(proj1 Map)as Code.
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,heap_ptr_at s frontier ->
represents_block_row s tx spec row ->reusable_instance_ready s frontier row ->
reusable_table_contents t frontier(table_address row)(table_bytes row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=selected)
by(apply(reusable_address_unique s hp hp row selected Ready (proj1 Row));congruence).
subst row;exact(proj1(linked_member_delete s t hp selected ret (proj1 Row)(proj2 Row)Code Tab Run)). }
destruct(runtime_message_delete s t bs pl rows n bo arr tx log builder msg fence first transaction_fields
spec (table_address selected)ret Tables Member Field Map Tab Run Contents)as(TablesT & Keep & High).
split;[exact TablesT|].
pose proof Tables as(h & past & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(PtrT:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr PtrT (N.le_refl _) Domain Byte _ _ _).
- unfold gas_cell;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Live _ b len cell Seg Cell.
pose proof(runtime_transaction_read_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec selected Tables Ptr Member Different Field (proj1 Row)base off q Which Slot Live)as ApartRows.
apply(runtime_delete_writes s t selected hp ret (proj1 Row)Code Tab Run).
intros(addr & size & Target & CellIn).
pose proof(ApartRows b len addr size Seg Target)as Disjoint.
unfold segment_apart in Disjoint;unfold contained_word in *;lia.
Qed.
End Qdjn.

Module QcRs.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU QZ QaD Qlz QQ Qg0 Qa2 QbL Qeh Qia Qi4 QaH Qarg QN Qam Qar QaJ Qad Qxt QaS Qd4 Qb2 Qae.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_transaction_delete_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->
mapped s ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Map T Run.
pose proof(proj1 Map)as Code.
destruct(linked_member_delete s t hp r ret (proj1 Linked)(proj2 Linked)Code T Run)as(Deleted & Links).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,heap_ptr_at s frontier ->
represents_block_row s tx spec row ->reusable_instance_ready s frontier row ->
reusable_table_contents t frontier(table_address row)(table_bytes row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=r)by(apply(reusable_address_unique s hp hp row r Ready (proj1 Linked));congruence).
now subst row. }
destruct(runtime_message_delete s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec(table_address r)ret Layout Member Slot Map T Run Contents)as(Tables & Keep & High).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(Stop:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
assert(RecordCell:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists hp,r;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(proj1 Linked)as(Base & Width & Wide & _);exact(conj(conj Base(conj Width(conj Wide Deleted)))Links).
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists hp,other;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(truncate_row_segments s t hp other Row Domain Byte).
assert(Apart:apart_from(instance_segments other)r).
{ exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Different) Slot (proj1 Linked) Other (proj1 Row)). }
intros b len a Seg Cell;apply(runtime_delete_writes s t r hp ret (proj1 Linked)Code T Run).
intros(addr & size & Target & CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold segment_apart in Disjoint;unfold contained_word in *;lia.
Qed.
End QcRs.

Module Qcy8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QL9 QU QaE Qfx QQ QRa Qab Qbd QNU QhL Qac Qag QbL QJ Qdjn QaCr QS9 QaH QcRs QMq Qar QaJ Qad Qgo Qxt QaS Qb2 Qae.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_indexed_storage_delete_keeps_fields {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Reads & Ordered & Link);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Reads(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Link spec Member)). }
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same s t Early Domain Byte(conj Layout(conj Indexes(conj Floor Links)))).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
destruct(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Indexes Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)as(_ & ReadsZ).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Ordered:transaction_fields_after_record z tx).
{ apply(transaction_field_floor_frame s z tx Floor);intros spec Member;exact(Old _ (transaction_field_fits spec Member)). }
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:truncate_row z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 32=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
destruct(runtime_transaction_delete_keeps_reads z last bs pl rows n bo arr tx log builder msg fence first
storage_outer_row stop row value Tables ReadsZ Member ltac:(discriminate)Slot
Selected Stop M T Eval)as(TablesLast & ReadsLast).
destruct(returning_transaction_delete_keeps_linked_fields z last bs pl rows n bo arr tx log builder msg fence first
stop storage_outer_row row value Tables Member Slot Selected Stop M T Eval)as(_ & CellsLast & LinkedLast).
apply(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)).
split;[exact TablesLast|split;[exact ReadsLast|split]].
+ apply(transaction_field_floor_frame z last tx Ordered);intros spec MemberSpec;exact(CellsLast _ (transaction_field_fits spec MemberSpec)).
+ intros spec MemberSpec;exact(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec)))).
Qed.
End Qcy8.

Module QaTL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbl QaA Qb6 Qjr QT Qbu QaL Qac Qag Qaf QJ Qbx QN QcA Qau.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Definition storage_clear_delete_args:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Definition storage_clear_delete_call:=Call(Some(None,None))(strlit "jdel")storage_clear_delete_args.
Local Definition return_zero:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition delete_tail:=Seq storage_clear_delete_call return_zero.
Local Definition after_lookup:=
match clear_storage with Dec _ _ _ (DecCall _ _ _ _ body)=>body|_=>Skip end.
Local Definition early_test:=match after_lookup with Seq p _=>p|_=>Skip end.
Local Definition on_hit:=match after_lookup with Seq _ q=>q|_=>Skip end.
Local Definition lookup_mark(p:prog 64):=
match p with Seq(If _ (panLang.Return _) Skip)(Dec _ _ _ _)=>true|_=>false end.
Local Definition delete_tail_mark(p:prog 64):=
match p with Seq(Call _ f _)(panLang.Return _) => bool_decide(f=strlit "jdel")|_=>false end.

Local Example clear_prefix_checked:
prefix_target lookup_mark [] clear_storage=Some after_lookup /\
prefix_target delete_tail_mark [] on_hit=Some delete_tail /\
arithmetic_read_only(arithmetic_reader 10)(before_mark lookup_mark clear_storage)=true /\
arithmetic_read_only(arithmetic_reader 10)early_test=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example after_lookup_shape:after_lookup=Seq early_test on_hit.
Proof. reflexivity. Qed.

Local Example journal_delete_decl:
FLOOKUP guest_table(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem returning_storage_clear_cut {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/
exists caller en last value,reached clear_storage s storage_clear_delete_call caller /\
reached clear_storage s journal_del en /\state_frame en=state_frame caller /\
evaluate(journal_del,en)=(Some(panSem.Return value),last) /\state_frame t=state_frame last.
Proof.
intros Code Run.
destruct clear_prefix_checked as(Lookup & Delete & Pure & Guard).
destruct(checked_prefix_path _ _ _ _ Lookup _ _ _ _ _ (reached_root _ _)Run)
as(u & result & Path & At & _ & Suffix).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(v & Full & Frame).
rewrite Run in Full;injection Full as <-.
rewrite after_lookup_shape in At,Suffix.
rewrite evaluate_eqn in Suffix;cbn[evaluate_body]in Suffix;rewrite fix_clock_evaluate in Suffix.
destruct(evaluate(early_test,u))as[[out|] z]eqn:Gate.
- left;assert(Out:out=panSem.Return ret)by(congruence);assert(EndState:z=result)by(congruence).
subst out z.
destruct(before_mark_state _ _ _ _ _ Path)as(mid & Prefix & Entry).
pose proof(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10)
_ Pure s mid None Code Prefix)as Begin.
pose proof(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10)
_ Guard u result (Some(panSem.Return ret))
(path_code _ _ Code _ _ At)Gate)as End.
change(memory_globals (state_frame t)=memory_globals s).
rewrite Frame;change(memory_globals result=memory_globals s).
now rewrite End,<-Entry,Begin.
- pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Hit.
destruct(checked_prefix_path _ _ _ _ Delete _ _ _ _ _ Hit Suffix)
as(caller & stop & Cut & Tail & _ & Exec).
destruct(caller_path_exit_frame _ _ _ _ _ Cut _ _ Exec)as(w & Whole & Same).
rewrite Suffix in Whole;injection Whole as <-.
destruct(returning_sequence storage_clear_delete_call return_zero caller stop ret eq_refl Exec)
as(after & Call & Return).
unfold return_zero in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return.
injection Return as <- <-.
pose proof(reached_child _ _ _ _ _ _ Tail (seq_left_run _ _ _))as Seen.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)
as(vs & body & ls & rt & value & last & Args & Look & Body & _ & ->).
assert(Entered:entry_call caller(strlit "jdel")storage_clear_delete_args body ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Call]]. }
pose proof(path_code _ _ Code _ _ Seen)as C.
unfold lookup_code in Look;rewrite C,journal_delete_decl in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
right;exists caller,(set_locals ls(dec_clock caller)),last,value.
split;[exact Seen|split;[|split;[reflexivity|split;[exact Body|]]]].
+ exact(reached_child _ _ _ _ _ _ Seen(called_run _ _ _ _ _ _ _ Entered)).
+ now rewrite Frame,Same.
Qed.
End QaTL.

Module QaSC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QY QT Qcy8 Qbp5 Qcy6 QaKE QaE QQ Qa6 QNU QhL Qac Qag QaH QN Qam Qaz QaTL Qbv QaJ Qgo Qxt QaS Qwx.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Theorem returning_indexed_storage_clear_with_message {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live & Indexes & Ordered & Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked
(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
- destruct(indexed_storage_clear_reached_call_with_message en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)
(returning_indexed_storage_delete_keeps_fields en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))
as(Live & IndexesLast & OrderedLast & LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+ intros a High;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_high_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(Scratch a High).
+ intros a Cell;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_message_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(Message a Cell).
Qed.

Theorem returning_indexed_storage_clear {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
destruct(returning_indexed_storage_clear_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Run)
as(Tables & Indexes & Ordered & Linked & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End QaSC.

Module Qazi.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbl QY QT QbiK Qa23 QU QaE QQ Qa6 Qab QNU QhL Qac Qag Qaf QJ QdL QaSC QaH QCh QN Qar Qaz Qbv QaJ Qpt Qad QaX Qgo Qxt QaS Qwx.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=
commit_writer f||arithmetic_reader 10 f||
match fuel with
| O=>false
| S k=>match FLOOKUP guest_table f with
| Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p
| None=>false
end
end.

Local Example commit_control:
checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.

Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.

Import Qam.

Theorem returning_indexed_commit_frame {F}(en t:state 64 F)ret(P:state 64 F->Prop):
code en=guest_table ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v) ->
returning_frame_calls commit en P commit_writer ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->P en ->P t.
Proof.
intros Code Same Writers Run Seed.
assert(Callees:forall fuel,returning_frame_calls commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;
cbn[indexed_commit_callee]in Check;
repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[
pose proof(path_code _ _ Code _ _ Visit)as C;
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);
exact(Same (state_frame u)(state_frame v)
(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B Inv)].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP guest_table f)as[[ps [p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee fuel)
IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Same (state_frame t)t eq_refl eq_refl eq_refl).
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _
(reached_root _ _)Run Logic.I (Same en (state_frame en)eq_refl eq_refl eq_refl Seed)).
Qed.

Theorem returning_indexed_modify_state_commit_with_message {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,contained_word msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Scratch & Message);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Scratch & Message).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High.
rewrite(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(returning_indexed_commit_frame en t ret P Code Same Writers Run (conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))).
Qed.

Theorem returning_indexed_modify_state_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
destruct(returning_indexed_modify_state_commit_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run)
as(Tables & Indexes & Ordered & Linked & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End Qazi.

Module Qyj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QY QT QyY QU QaE QQ Qa6 QhL Qazi QaH QN Qar Qaz Qbv Qpt Qgo Qxt QaS Qae.

Open Scope N_scope.

Definition separated_account_commit_key tx (key:word 64):=
w2n key+27<=w2n(tx:word 64)+72 \/(w2n heap_limit<=w2n key /\w2n key+20<=dimword 64).

Theorem returning_indexed_commit_with_separated_key {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")address ->separated_account_commit_key tx address ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(returning_indexed_modify_state_commit en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en from address (proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold has_word in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End Qyj.

Module QbH5.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QKs QasR QT QHp QQ QhL QaH QN Qad Qbk Qgo Qxt QaS Qae.

Open Scope N_scope.

Local Abbreviation copy_body := (function_body guestFn_acct_copy).

Theorem returning_account_copy_heap_frame {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
table_heap_frame s t hp (heap_next hp(n2w 56)).
Proof.
intros Map Ptr Al Hi Run.
destruct(acct_copy_fresh s t hp ret Map Ptr Hi Run)as(_ & Span & G & Keep).
set(next:=heap_next hp(n2w 56))in *.
assert(Aligned:aligned 3 next).
{ apply aligned_iff in Al;apply aligned_iff.
change(w2n hp mod 8=0)in Al.
unfold next;change 56 with(8*7);rewrite aligned_heap_next_words by
(try exact Al;change(w2n heap_limit)with 2952790016 in Hi;
change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
constructor.
- exact Ptr.
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Aligned.
- lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Domain.
- exact Byte.
- exact Keep.
Qed.

Theorem returning_account_copy_keeps_indexed_tables {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Run.
pose proof Layout as(hp & old & fresh & warm & Ptr & Align & Hi & _).
exact(indexed_table_heap_frame s t bs pl rows n bo arr tx log builder msg fence first
hp (heap_next hp(n2w 56)) Layout Indexes Floor Links (returning_account_copy_heap_frame s t hp ret Map Ptr Align Hi Run)).
Qed.
End QbH5.

Module QaG4.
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
Import QT QU Qyr Qax QbY QcO Qaf Qan QJ Qcl QN Q2z.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation commit_name := (strlit "modify_state_commit").

Local Definition commit_body_marker (p:prog 64):bool:=
match p with Seq a (DecCall _ _ f _ (Seq (If _ _ _) (panLang.Return _))) =>
invokes_name (strlit "set_account") a && bool_decide(f=strlit "acct_is_empty")
| _=>false end.

Local Definition transfer_commit key account (p:prog 64):bool:=
match p with panLang.Call (Some(None,None)) f [Var Local k;Var Local v] =>
bool_decide(f=commit_name) && bool_decide(k=key) && bool_decide(v=account)
| _=>false end.

Local Definition sender_commit:=transfer_commit(strlit "sender")(strlit "s").
Local Definition recipient_commit:=transfer_commit(strlit "recipient")(strlit "r").
Local Definition transfer_names:=Eval vm_compute in call_closure 5000 [](QcO.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition other_commit p:=invokes_name commit_name p &&negb(sender_commit p ||recipient_commit p).
Local Definition commit_parent mark (p:prog 64):bool:=
match p with Seq a b=>mark a &&negb(mark b)|_=>false end.

Local Example commit_origins_checked:
origins_checked commit_body_marker no_origin (fun f=>bool_decide(f=commit_name)) /\
excludes_site(disallowed_parent commit_body_marker no_origin)(fun _=>true)move=true /\
forallb(excluded_entry other_commit transfer_callee)(functions guestAst)=true /\
excludes_site other_commit transfer_callee move=true /\
origins_checked sender_commit (commit_parent sender_commit) no_origin /\
excludes_site(disallowed_parent sender_commit (commit_parent sender_commit))(fun _=>true)move=true /\
forallb(excluded_entry (commit_parent sender_commit) transfer_callee)(functions guestAst)=true /\
scoped_slot(strlit "sender")(commit_parent sender_commit)transfer_callee move=true /\
origins_checked recipient_commit (commit_parent recipient_commit) no_origin /\
excludes_site(disallowed_parent recipient_commit (commit_parent recipient_commit))(fun _=>true)move=true /\
forallb(excluded_entry (commit_parent recipient_commit) transfer_callee)(functions guestAst)=true /\
scoped_slot(strlit "recipient")(commit_parent recipient_commit)transfer_callee move=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example commit_decl:
FLOOKUP guest_table commit_name=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [transfer_callee].

Local Lemma commit_operands key account site args:transfer_commit key account site=true ->
calls_here site commit_name args ->args=[Var Local key;Var Local account].
Proof.
intros Mark Call;unfold transfer_commit in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
cbn[calls_here]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix V];apply andb_true_iff in Prefix as[_ K].
apply bool_decide_spec in K,V;subst;reflexivity.
Qed.

Local Lemma commit_binds_key {F}(s:state 64 F)operand account key ls rt:
code s=guest_table ->has_word s operand key ->
QJ.entry_call s commit_name[Var Local operand;Var Local account]commit ls rt ->
has_word (set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Key(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(FLOOKUP(locals s)account)as[v|]in Args;[injection Args as <-|discriminate].
unfold lookup_code in Lookup;rewrite Code,commit_decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Local Lemma reached_commit_parent {F}(en caller:state 64 F)mark site:
origins_checked mark (commit_parent mark) no_origin ->
excludes_site(disallowed_parent mark (commit_parent mark))(fun _=>true)move=true ->mark move=false ->
code en=guest_table ->reached move en site caller ->mark site=true ->
exists p,reached move en p caller /\commit_parent mark p=true.
Proof.
intros(Decl & Parents)Root Off Code At Mark.
destruct(reached_incoming mark (commit_parent mark) no_origin Decl Parents move en caller site
Code Root Off At Mark)as(p & s & Visit & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[commit_parent]in Good;apply andb_true_iff in Good as[Left Right].
inversion Edge;subst.
- exists(Seq site p2);split;[exact Visit|unfold commit_parent;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Theorem transfer_commit_reads_its_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->has_word en(strlit "sender")sender ->
has_word en(strlit "recipient")recipient ->reached move en commit seen ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Sender Recipient Visit.
destruct commit_origins_checked as((Decl & Parents) & Root & Only & InRoot &
SenderOrigin & SenderRoot & StableSender & ScopedSender &
RecipientOrigin & RecipientRoot & StableRecipient & ScopedRecipient).
destruct(reached_incoming commit_body_marker no_origin (fun f=>bool_decide(f=commit_name))
Decl Parents move en seen commit Code Root eq_refl Visit eq_refl)
as(site & caller & At & _ & [Off|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Invoke:invokes_name commit_name site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(excluded_reach _ _ Only _ _ _ _ Code InRoot At)as Safe.
unfold other_commit in Safe;rewrite Invoke in Safe.
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
destruct(sender_commit site)eqn:From.
- rewrite(commit_operands _ _ _ _ From Call)in Entry.
left;refine(commit_binds_key caller (strlit "sender")(strlit "s")sender ls rt C _ Entry).
destruct(reached_commit_parent en caller sender_commit site SenderOrigin SenderRoot eq_refl Code At From)
as(p & P & Mark).
unfold has_word;rewrite(scoped_slot_sound (strlit "sender")(commit_parent sender_commit)transfer_callee
StableSender move ScopedSender en caller p Code P Mark);exact Sender.
- assert(To:recipient_commit site=true)by(destruct(recipient_commit site);[reflexivity|discriminate Safe]).
rewrite(commit_operands _ _ _ _ To Call)in Entry.
right;refine(commit_binds_key caller (strlit "recipient")(strlit "r")recipient ls rt C _ Entry).
destruct(reached_commit_parent en caller recipient_commit site RecipientOrigin RecipientRoot eq_refl Code At To)
as(p & P & Mark).
unfold has_word;rewrite(scoped_slot_sound (strlit "recipient")(commit_parent recipient_commit)transfer_callee
StableRecipient move ScopedRecipient en caller p Code P Mark);exact Recipient.
Qed.
End QaG4.

Module Q1x.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qyj QU QbH5 QaE QQ Qa6 QeT Qab QeM Q0B Qaf Qan QJ Qbt QN Qha Qaz Qbv Qao Qwx QaG4.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Local Example transfer_writers_checked:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem indexed_transfer_commit_frame {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ forall a,Parameters.scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(transfer_table_bindings_at_reached en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,has_word z(strlit "addr")address /\separated_account_commit_key tx address).
{ destruct(transfer_commit_reads_its_address en z sender recipient (proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address & Addr & Range).
destruct(returning_indexed_commit_with_separated_key z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New & NewIndexes & NewFloor & NewLinks & High).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) High).
Qed.

Theorem returning_indexed_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run.
exact(proj1(indexed_transfer_commit_frame en z t bs pl rows n bo arr tx log builder msg fence first sender recipient ret
M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run)).
Qed.

Theorem indexed_transfer_prefix {F}(en caller:state 64 F)site bs pl rows n bo arr tx log builder msg fence first sender recipient:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall p args,calls_here p(strlit "get_account")args ->
preserves_invocation move_body en R p(strlit "get_account")args) ->
reached move_body en site caller ->transfer_prefix_site site=true ->R caller.
Proof.
intros R Map Ready Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Read At Mark.
refine(returning_transfer_prefix en caller site R Map Ready _
(fun p Good=>returning_sender_store_keeps_indexes en p bs pl rows n bo arr tx log builder msg fence first Map Ready Read Good)
_ At Mark).
- intros s t;exact(indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first).
- intros p f args Allowed Here.
unfold transfer_writer in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[ReadName|CopyName]|WriteName].
+ apply bool_decide_spec in ReadName;subst f;exact(Read p args Here).
+ apply bool_decide_spec in CopyName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(quiet_call_finishes_as_return s t(strlit "acct_copy")args body ls rt r (proj1 Ms)
(proj1(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)(proj1 transfer_writers_checked)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
destruct(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)as(Layout & Indexes & Floor & Links).
exact(returning_account_copy_keeps_indexed_tables z t bs pl rows n bo arr tx log builder msg fence first
ret Ms Layout Indexes Floor Links Run).
+ apply bool_decide_spec in WriteName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(quiet_call_finishes_as_return s t(strlit "modify_state_commit")args body ls rt r (proj1 Ms)
(proj2(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)(proj1(proj2 transfer_writers_checked))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached move_body en commit z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
exact(returning_indexed_transfer_commit en z t bs pl rows n bo arr tx log builder msg fence first
sender recipient ret Map
(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run).
Qed.
End Q1x.

Module QbH6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaPL Qf8 Qbl QaA QY QT QU QHp QQ QajH Qab Qac Qag Qaf QJ Qbx QN Qha Q92 Qad Qbk Qao Qata Qau Qae.

Open Scope N_scope.

Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(copy_local_account(strlit "r"))
(Seq add_amount(Seq(copied_balance_store_at(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(function_body guestFn_u256_add,fields)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem returning_receiver_balance_frame {F}(s t:state 64 F)(R:state 64 F->Prop) ret:
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(returning_binding_state _ _ _ _ _ receiver_balance_suffix s s t ret (reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(returning_sequence (copy_local_account(strlit "r")) _ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(returning_sequence add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(returning_local_call copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(path_code _ _ (proj1 Map) _ _ AtAdd)as C.
rewrite C in L.
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vals fn ls' sh
L (set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:memory_globals sum=memory_globals copied).
{ change(memory_globals(state_frame sum)=memory_globals copied);rewrite Data;exact Pure. }
assert(SumPtr:has_word sum(strlit "r")hp).
{ unfold has_word in *;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(assigned_return_shape copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(returning_sequence (copied_balance_store_at(strlit "r")) _ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n heap_limit)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(copied_balance_store_keeps_older_words sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact Old.
- unfold heap_ptr_at;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(upper_frame_of_copied_balance sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n heap_limit);lia) High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _ (path_mapped _ _ _ _ Map AtCopy) (mapped_preserved _ _ _ _ Write (mapped_preserved _ _ _ _ Add (mapped_preserved _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy)))) Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd (seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Write))as AtCommit.
destruct(returning_sequence commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply return_zero_state in Return;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Map) _ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _ (Commit _ _ _ Entered (Same updated (set_locals locals'(dec_clock updated)) eq_refl Updated)Call)).
exact Exit.
Qed.
End QbH6.

Module Q3C.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qyj QU QbH6 Q1x QaE QHT QaL QQ Qa6 Qab Qeo QeM Qag Q0B Qaf Qan QJ Qbt Qaa QN Qha Qaz Qbv Qao.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.
End Q3C.

Module Qcmf.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qdu Qaw QY QT Qyj QU QakQ QD4 QaD QQ QhL Qg2 Qac Qag QbL QaH QCh QMq QbXg QN Qha Qam Qar QaJ Qpt Qad QaX Qgo Qxt QNv QaS Qb2.

Open Scope N_scope.

Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma linked_transaction_read_from_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
linked_transaction_field s tx account_reads ->linked_account_reads s tx.
Proof.
intros Tables (hp & row & Ptr & Field & Linked).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
account_reads(table_address row)Tables read_row Field)
as(h & actual & Heap & _ & Address & (Slot & Width & _) & Ready & _).
assert(Eq:actual=row)by(exact(reusable_address_unique s h hp actual row Ready(proj1 Linked)Address)).
subst actual;exists hp,row;exact(conj Ptr(conj Slot(conj Linked Width))).
Qed.

Theorem indexed_transaction_account_mark_with_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
(forall hp row,heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->truncate_row s hp row ->
table_bytes row=20 ->runtime_set_key s hp row addr) ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->R t /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables & (Read & Block) & Floor & Links).
destruct Read as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(returning_mark_read s t 8 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
destruct(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Entry)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:gas_cell en tx(record_offset account_reads)=Word(table_address row)).
{ change(gas_cell(state_frame en)tx 8=Word(table_address row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Safe:runtime_set_key en hp row addr).
{ destruct(KeyRange hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(repeat_read_frame s en hp row addr Entry Resident). }
destruct(returning_transaction_key_set_keeps_fields_and_regions en fin bs pl rows n bo arr tx log builder msg fence first
hp account_reads row addr(n2w 1)ret TablesE read_row Field (truncate_row_frame s en hp row Entry Linked)
PtrE Align Hi Safe Me T K V Body)as(New & Cells & Kept & Regions).
assert(Layout:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first)
by(exact(runtime_msg_state_frame fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
{ intros spec Member;exact(linked_transaction_field_data fin t tx spec(f_equal (@memory_globals F)Exit)
(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)
(Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+ exact(linked_transaction_read_from_layout t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+ exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first
account_reads "addr" addr Tables Block read_row Map Addr Run).
+ apply(transaction_field_floor_frame en t tx OrderE);intros spec Member.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell en tx(record_offset spec)).
rewrite Exit;exact(Cells _ (field_fit spec Member)).
+ exact LinksT.
- intros b len a Own Cell.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
End Qcmf.

Module QcRt.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import Qaw Qa3 QY Qh6 QT QU Qj3 QZ QakQ Qgn Qcmf QaD QQ Qg0 Qa2 Qac Qag QbL QkB Qbh QaH QCh QN Qam Qha Qar QaJ Qpt Qad QaX Qgo Qbe Qxt QaS Qd4 Qb2.

Open Scope N_scope.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp item spec peer:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->gas_cell s bs 72=Word(table_address item) ->reusable_instance_ready s hp item ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address peer) ->
reusable_instance_ready s hp peer ->apart_from(instance_segments peer)item.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Hp Fld BlockItem Member Slot TxItem.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(MemberBlock:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block MemberBlock)
as(pre & selected & post & Old & ((_ & Cell) & _)).
destruct(row_binding_member s tx _ fresh spec Tx Member)
as(earlier & kept & later & Fresh & ((_ & Other) & _)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(gas_cell s bs 72=Word(table_address selected))in Cell.
assert(First:selected=item).
{ apply(reusable_address_unique s hp hp selected item (proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(reusable_address_unique s hp hp kept peer (proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj (map table_address old)(map table_address fresh)Unique(table_address item)
(in_map table_address old item Selected)ltac:(rewrite Equal;exact(in_map table_address fresh peer Kept))).
Qed.

Theorem indexed_block_account_mark_with_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
(forall hp row,heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->
table_bytes row=20 ->runtime_set_key s hp row addr) ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables & (_ & Block) & Floor & Links).
destruct Block as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(returning_block_mark s t bs (table_address row)ret (proj1 Map)Bs Slot Run)
as(en & fin & value & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
destruct(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Entry)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:gas_cell en bs 72=Word(table_address row)).
{ change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(RowE:truncate_row en hp row)by(exact(truncate_row_frame s en hp row Entry Linked)).
assert(MemberBlock:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
assert(Safe:runtime_set_key en hp row addr).
{ destruct(Supported hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(repeat_read_frame s en hp row addr Entry Resident). }
destruct(runtime_set_with_key en fin bs pl rows n bo arr tx log builder msg fence first
block_fields account_index_table row hp addr(n2w 1)value TablesE MemberBlock Field RowE
PtrE Align Hi Safe Me T K V Body)
as(stop & target & Next & Span & Address & Size & New & TablesF & Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain & _ & Byte & _).
assert(Cells:forall off,off+8<=72 ->gas_cell fin tx off=gas_cell en tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->linked_transaction_field fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h & peer & H & Peer & Row).
unfold heap_ptr_at in PtrE,H;rewrite PtrE in H;injection H as <-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(widen_truncate_row fin hp stop peer (proj1 Span)).
apply(truncate_row_segments en fin hp peer Row Domain Byte).
assert(Apart:apart_from(instance_segments peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first
hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base & W & Wide & Contents).
destruct(reusable_table_contents_segments en hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(reusable_set_segment en fin hp row addr(n2w 1)value (proj1 RowE)PtrE Hi Me T K V Body
b len a Low Len Top((proj1(apart_as_segments _ _))Apart b len Seg)Cell). }
assert(BlockF:linked_block_index fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(state_frame en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold gas_cell;rewrite(Keep bs 80).
+ exact Field.
+ left;left;left;split;reflexivity.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(indexed_transfer_tables_same_data fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Exit)(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)
(conj TablesF(conj(conj(linked_transaction_read_from_layout fin bs pl rows n bo arr tx log builder msg fence first
TablesF (LinksF (Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF)
(conj(transaction_field_floor_frame en fin tx OrderE(fun spec Member=>Cells _ (field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End QcRt.

Module Qdjo.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdu Qaw QaA Qb7 Qas QT Qyj QU QcRt Qcmf QaD QQ Qp3 QGz Qab Qac Qag Qhy QJ QCh QN Qam Qha Qar Qpt Qad QaX Qb2.

Open Scope N_scope.

Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation block_mark := (function_body guestFn_record_pre_state_read).

Section OptionalAccountFrame.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64)(tracked:word 64->Prop).
Local Abbreviation R := (fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.

Local Lemma frame_keeps_indexes (s t:state 64 F):
state_frame t=state_frame s ->R s ->R t.
Proof.
intro Frame;exact(indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Frame)(f_equal (@memaddrs 64 F)Frame)(f_equal (@be 64 F)Frame)).
Qed.

Hypothesis TxKey:forall (s:state 64 F) hp row,R s ->heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->
truncate_row s hp row ->table_bytes row=20 ->runtime_set_key s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->table_bytes row=20 ->
runtime_set_key s hp row addr.
Hypothesis Owned:forall (s:state 64 F),R s ->forall a,tracked a ->
exists b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len /\contained_word b len a.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
R t /\forall a,tracked a ->memory t a=memory s a.

Local Lemma tracked_kept(s t:state 64 F):
R s ->(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a) ->
forall a,tracked a ->memory t a=memory s a.
Proof.
intros Ready Frame a Track;destruct(Owned s Ready a Track)as(b & len & Region & Cell).
exact(Frame b len a Region Cell).
Qed.

Local Lemma frame_keeps_tracked (s t:state 64 F):
state_frame t=state_frame s ->forall a,tracked a ->memory t a=memory s a.
Proof. intros Frame a _;exact(f_equal(fun st=>memory st a)Frame). Qed.

Local Lemma returning_indexed_block_lookup s t ret:
reached root start block_lookup_tail s ->R s ->has_word s(strlit "addr")addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t /\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
destruct(block_lookup_frame_reached_read root start s t addr ret At
(proj1(path_mapped _ _ _ _ Map At))Ptr Run)as[Same|(mark & marked & before & last & value &
AtMark & Entry & Key & Write & ReadEntry & _ & AtRead & Read & Exit)].
- exact(conj(frame_keeps_indexes s t Same Live)(frame_keeps_tracked s t Same)).
- pose proof(frame_keeps_indexes s mark Entry Live)as Rm.
destruct(indexed_block_account_mark_with_frame mark marked bs pl rows n bo arr tx log builder msg fence first
addr value (path_mapped _ _ _ _ Map AtMark)Rm Key (fun hp row=>BlockKey mark hp row AtMark Rm)Write)
as(Updated & KeepMark).
destruct(Witness before last ret AtRead(frame_keeps_indexes marked before ReadEntry Updated)Read)as(Rlast & KeepRead).
split;[exact(frame_keeps_indexes last t Exit Rlast)|].
intros a Track.
rewrite(frame_keeps_tracked last t Exit a Track), (KeepRead a Track),
(frame_keeps_tracked marked before ReadEntry a Track), (tracked_kept mark marked Rm KeepMark a Track).
exact(frame_keeps_tracked s mark Entry a Track).
Qed.

Theorem returning_indexed_optional_with_frame s t ret:
reached root start optional s ->R s ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t /\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
pose proof(path_mapped _ _ _ _ Map At)as Ms.
rewrite(proj1 installed_account_marks)in At,Run.
destruct(returning_sequence (mark_read_call 8 "addr") (after_account_mark optional) s t ret eq_refl Run)
as(u & Mark & Tail).
destruct(indexed_transaction_account_mark_with_frame s u bs pl rows n bo arr tx log builder msg fence first addr
Ms Live Ptr (fun hp row=>TxKey s hp row Live)Mark)as(Ru & KeepFirst).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Mark))as AtTail.
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u addr Ptr Mark)as Au.
destruct(optional_mark_branches _ _ u t addr ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- split;[exact(frame_keeps_indexes u t Same Ru)|].
intros a Track;rewrite(frame_keeps_tracked u t Same a Track).
exact(tracked_kept s u Live KeepFirst a Track).
- pose proof(frame_keeps_indexes u mark Entry Ru)as Rm.
assert(Mm:mapped mark).
{ change(mapped(state_frame mark));rewrite Entry;exact Mu. }
destruct(indexed_transaction_account_mark_with_frame mark marked bs pl rows n bo arr tx log builder msg fence first
addr Mm Rm AddrM (fun hp row=>TxKey mark hp row Rm)MarkM)as(Rmarked & KeepSecond).
destruct(returning_indexed_block_lookup marked last value
AtBlock Rmarked (account_mark_keeps_bindings mark marked addr AddrM MarkM)Read)as(Rlast & KeepRead).
split;[exact(frame_keeps_indexes last t Exit Rlast)|].
intros a Track;rewrite(frame_keeps_tracked last t Exit a Track), (KeepRead a Track),
(tracked_kept mark marked Rm KeepSecond a Track), (frame_keeps_tracked u mark Entry a Track).
exact(tracked_kept s u Live KeepFirst a Track).
Qed.
End OptionalAccountFrame.

Section OptionalAccount.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64).
Local Abbreviation R := (fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Hypothesis TxKey:forall (s:state 64 F) hp row,R s ->heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->
truncate_row s hp row ->table_bytes row=20 ->runtime_set_key s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->table_bytes row=20 ->
runtime_set_key s hp row addr.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t.

Theorem returning_indexed_optional_account s t ret:
reached root start optional s ->R s ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros At Live Ptr Run.
refine(proj1(returning_indexed_optional_with_frame root start bs pl rows n bo arr tx log builder msg fence first addr
(fun _:word 64=>False)Map TxKey BlockKey _ _ s t ret At Live Ptr Run)).
- intros u Ready a [].
- intros st fin value Visit Ready Read;split;[exact(Witness st fin value Visit Ready Read)|intros a []].
Qed.
End OptionalAccount.
End Qdjo.

Module Qq1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qb7 Qa3 QY QT Qyj QU Qap Qak Qdjo QGZ QaD QQ QcP Qcc Qab Qai Qbd QbL QJ Qaa QaH QCh QFw QN Qam Qha Qar QG QaJ Qpt Qad QaX Qbe Qb2 Qae.

Open Scope N_scope.

Local Abbreviation optional := (function_body guestFn_get_account_optional).

Definition separated_block_account_key(bs addr:word 64):=
w2n addr+27<=w2n bs+80 \/(w2n heap_limit<=w2n addr /\w2n addr+20<=dimword 64).

Local Lemma block_read_table_after_record {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp row:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->
w2n bs+80<=w2n(table_address row).
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Group & _ & Bounds)
Heap Slot Linked.
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Member)
as(pre & chosen & post & Old & ((_ & Cell) & _)).
assert(InRow:List.In chosen((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready & Apart).
assert(Same:chosen=row).
{ apply(reusable_address_unique s hp hp chosen row Ready(proj1 Linked));change(gas_cell s bs 72=Word(table_address chosen))in Cell;
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Head:instance_segments row(table_address row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold segment_apart in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.

Theorem returning_initialized_indexed_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start optional s ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock t ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->separated_block_account_key bs addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(TxRange:separated_account_commit_key tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(returning_indexed_optional_account optional s bs pl rows n bo arr tx log builder msg fence first addr
Ms _ _ _ s t ret (reached_root _ _)Live Key Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32)
(table_address row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row
(proj1 Ready)Heap Slot Linked);lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
exact(returning_witness_keeps_indexed_tables input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.

Import QaD QCh Qam.

Theorem returning_initialized_indexed_optional_with_message input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start optional s ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock t ->
R s ->w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->
(forall u hp row,R u ->heap_ptr_at u hp ->leaf_table_slot u tx 8(table_address row) ->
truncate_row u hp row ->table_bytes row=20 ->runtime_set_key u hp row addr) ->
(forall u hp row,reached optional s (function_body guestFn_record_pre_state_read)u ->
R u ->heap_ptr_at u hp ->leaf_table_slot u bs 72(table_address row) ->
truncate_row u hp row ->table_bytes row=20 ->runtime_set_key u hp row addr) ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
R t /\forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
refine(returning_indexed_optional_with_frame optional s bs pl rows n bo arr tx log builder msg fence first addr
(contained_word msg 176) Ms TxKey BlockKey _ _ s t ret (reached_root _ _)Live Key Run).
- intros u Ready a Cell.
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & _).
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|].
unfold contained_word in *;lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
exact(returning_witness_keeps_indexed_tables_and_message input ctxt initial k u v lower
bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
End Qq1.

Module QcRu.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QT QU Qyr Qax QbY Qbc Qbq QcO Qac Qaf Qan QJ Qcl QN Qao.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation account := (function_body guestFn_get_account).
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation get_optional := (strlit "get_account_optional").

Local Definition read_site f b key (p:prog 64):bool :=
match p with DecCall x One n [Var Local k] _ =>
bool_decide(x=b) && bool_decide(n=f) && bool_decide(k=key)
| _=>false end.

Local Definition sender_site := read_site get (strlit "s") (strlit "sender").
Local Definition recipient_site := read_site get (strlit "r") (strlit "recipient").

Local Definition account_wrapper (p:prog 64):bool :=
read_site get_optional (strlit "a") (strlit "addr") p &&
match p with DecCall _ _ _ _ (Seq (If _ call _) (panLang.Return _)) =>
invokes_name (strlit "acct_empty") call
| _=>false end.

Local Definition optional_reader (p:prog 64):bool :=
match p with Seq (panLang.Call _ f [panLang.Load One (Op asm.Add [Var Global x;Const off]);Var Local k;Const one])
(DecCall _ _ g [panLang.Load One (Op asm.Add [Var Global y;Const next]);_] _) =>
bool_decide(f=strlit "htab_set") && bool_decide(g=strlit "htab_get") &&
bool_decide(y=strlit "ts") && bool_decide(next=n2w 16) &&
bool_decide(x=strlit "ts") && bool_decide(off=n2w 8) &&
bool_decide(k=strlit "addr") && bool_decide(one=n2w 1)
| _=>false end.

Local Definition transfer_names:=Eval vm_compute in call_closure 5000 [](QcO.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition unexpected_read p :=
(invokes_name get_optional p && negb(account_wrapper p)) ||
(invokes_name get p && negb(sender_site p || recipient_site p)).

Local Definition sender_tail :=
match move with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.

Local Example read_origins_checked:
origins_checked optional_reader no_origin (fun f=>bool_decide(f=get_optional)) /\
origins_checked account_wrapper no_origin (fun f=>bool_decide(f=get)) /\
excludes_site(disallowed_parent optional_reader no_origin)(fun _=>true)move=true /\
excludes_site(disallowed_parent account_wrapper no_origin)(fun _=>true)move=true /\
forallb(excluded_entry unexpected_read transfer_callee)(functions guestAst)=true /\
excludes_site unexpected_read transfer_callee move=true /\
forallb(excluded_entry sender_site transfer_callee)(functions guestAst)=true /\
excludes_site sender_site transfer_callee sender_tail=true /\
transfer_callee get=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example sender_binding:move=DecCall(strlit "s")One get[Var Local(strlit "sender")]sender_tail.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [transfer_callee].

Local Lemma invokes_calls f site args:calls_here site f args ->invokes_name f site=true.
Proof.
destruct site;cbn[calls_here];try contradiction;intros[-> _];apply bool_decide_spec;reflexivity.
Qed.

Local Lemma read_operands f b key p args:
read_site f b key p=true ->calls_here p f args ->
exists tail,p=DecCall b One f[Var Local key]tail /\args=[Var Local key].
Proof.
destruct p;try discriminate;destruct s;try discriminate.
destruct l as[|e[|? es]];try discriminate.
all:destruct e;try discriminate;destruct v;try discriminate.
cbn[read_site calls_here];intros Pass [-> <-].
apply andb_true_iff in Pass as[Left Key];apply andb_true_iff in Left as[Bind _].
apply bool_decide_spec in Bind;apply bool_decide_spec in Key;subst.
eexists;split;reflexivity.
Qed.

Local Lemma initial_sender {F}(en caller:state 64 F)site:
code en=guest_table ->reached move en site caller ->sender_site site=true ->site=move /\caller=en.
Proof.
intros Code Visit Mark.
destruct read_origins_checked as(_ & _ & _ & _ & _ & _ & Closed & Tail & Get).
destruct(reach_first _ _ _ _ Visit)as[(-> & ->)|(? & ? & Step & Rest)];[auto|].
rewrite sender_binding in Step;inversion Step;subst.
- match goal with Entry:QJ.entry_call en get _ _ _ _|-_ =>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ Code Entry Get)as Safe
end.
pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ Code Step)Safe Rest)as No;congruence.
- pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ Code Step)Tail Rest)as No;congruence.
Qed.

Theorem transfer_account_read_origin {F}(en on:state 64 F)p:
code en=guest_table ->reached move en p on ->account_wrapper p=true ->
exists site caller args ls rt,reached move en site caller /\calls_here site get args /\
QJ.entry_call caller get args account ls rt /\p=account /\on=set_locals ls(dec_clock caller) /\
((caller=en /\args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail /\args=[Var Local(strlit "recipient")]).
Proof.
intros Code AtOp Wrapper;destruct read_origins_checked as(_ & (DeclGet & ParentsGet) & _ & RootGet & NoBad & NoRootBad & _).
destruct(reached_incoming account_wrapper no_origin (fun f=>bool_decide(f=get)) DeclGet ParentsGet
move en on p Code RootGet eq_refl AtOp Wrapper)
as(site & caller & AtRead & _ & [Off|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Decl:FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs & E & Lookup & Tick).
pose proof(mapped_body caller _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ AtRead) Decl Lookup)as ->.
do 5 eexists;repeat first[eassumption|reflexivity|split].
pose proof(excluded_reach _ _ NoBad _ _ _ _ Code NoRootBad AtRead)as Safe.
unfold unexpected_read in Safe;rewrite(invokes_calls _ _ _ Call)in Safe.
destruct(sender_site site)eqn:Sender.
- destruct(initial_sender en caller site Code AtRead Sender)as(_ & ->).
destruct(read_operands _ _ _ _ _ Sender Call)as(_ & _ & ->);left;auto.
- assert(Recipient:recipient_site site=true)
by(destruct(recipient_site site);[reflexivity|apply orb_false_iff in Safe as[_ Bad];discriminate Bad]).
right;exact(read_operands _ _ _ _ _ Recipient Call).
Qed.

Theorem transfer_optional_read_origin {F}(en seen:state 64 F):
code en=guest_table ->reached move en optional seen ->
exists site caller args ls rt op_ls op_rt,
reached move en site caller /\
calls_here site get args /\
QJ.entry_call caller get args account ls rt /\
QJ.entry_call (set_locals ls(dec_clock caller)) get_optional
[Var Local(strlit "addr")] optional op_ls op_rt /\
seen=set_locals op_ls(dec_clock (set_locals ls(dec_clock caller))) /\
((caller=en /\ args=[Var Local(strlit "sender")]) \/
exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail /\
args=[Var Local(strlit "recipient")]).
Proof.
intros Code Visit.
destruct read_origins_checked as((DeclOp & ParentsOp) & (DeclGet & ParentsGet) &
RootOp & RootGet & NoBad & NoRootBad & _).
destruct(reached_incoming optional_reader no_origin (fun f=>bool_decide(f=get_optional)) DeclOp ParentsOp
move en seen optional Code RootOp eq_refl Visit eq_refl)
as(p & on & AtOp & _ & [Off|(f & xs & ols & ort & Name & CallOp & EnterOp & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach _ _ NoBad _ _ _ _ Code NoRootBad AtOp)as Form.
unfold unexpected_read in Form;rewrite(invokes_calls _ _ _ CallOp)in Form.
assert(Wrapper:account_wrapper p=true).
{ destruct(account_wrapper p);[reflexivity|discriminate Form]. }
assert(Operands:xs=[Var Local(strlit "addr")]).
{ assert(Mark:read_site get_optional(strlit "a")(strlit "addr")p=true).
{ unfold account_wrapper in Wrapper;apply andb_true_iff in Wrapper;tauto. }
destruct(read_operands _ _ _ _ _ Mark CallOp)as(_ & _ & Args);exact Args.
}
subst xs.
destruct(transfer_account_read_origin en on p Code AtOp Wrapper)as(site & caller & args & ls & rt & AtRead & Call & Entry & -> & -> & Role).
do 7 eexists;repeat first[eassumption|reflexivity|split].
Qed.
End QcRu.

Module Qdjp.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QKs QasR QT QQ QeT Qab QeM Qg2 QJ Qbt Qbh QaH QN Qad Qao Qae.

Open Scope N_scope.

Local Abbreviation copy_body := (function_body guestFn_acct_copy).




Local Example copy_decl:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
evm_quiet_fn(strlit "acct_copy")=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qdjp.

Module QcRv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qdjp QIB QT QU Qax Qap QQ QcO QeT Qab QeM Qg2 Qaf Qan QJ Qbt Q0B QaH QN Q2z QbC7 Qaa QG Qao.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation account_body := (function_body guestFn_get_account).
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Definition transfer_callees:=Eval vm_compute in call_closure 5000 [](QcO.callees move_body).
Local Definition in_transfer f:=existsb(fun k=>bool_decide(k=f))transfer_callees.

Local Example recipient_binding_checked:
forallb(excluded_entry recipient_account_site in_transfer)(functions guestAst)=true /\
scoped_slot(strlit "recipient")recipient_account_site in_transfer move_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem transfer_recipient_keeps_its_key {F}(en caller:state 64 F)site key:
code en=guest_table ->reached move_body en site caller ->recipient_account_site site=true ->
has_word en(strlit "recipient")key ->has_word caller(strlit "recipient")key.
Proof.
intros Code Visit Mark Key;unfold has_word.
rewrite(scoped_slot_sound (strlit "recipient")recipient_account_site in_transfer
(proj1 recipient_binding_checked)move_body(proj2 recipient_binding_checked)en caller site Code Visit Mark).
exact Key.
Qed.




Local Opaque evaluate.
End QcRv.

Module QVx.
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
Import QT QU Qp3 Qac Qaf QJ Qg2 QL8 QD4 Qbh QaH QN QcRu QcRv.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation account := (function_body guestFn_get_account).
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation get_optional := (strlit "get_account_optional").

Local Example read_declarations:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\
FLOOKUP guest_table get_optional=Some([(strlit "addr",One)],(optional,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma scalar_account_binding {F}(s:state 64 F) f body read_key key ls rt:
code s=guest_table ->
FLOOKUP guest_table f=Some([(strlit "addr",One)],(body,One)) ->
has_word s read_key key ->QJ.entry_call s f[Var Local read_key]body ls rt ->
has_word (set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Decl Key (vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Theorem transfer_optional_table_rows {F}(en seen:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender:
let R:=fun s=>runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first in
code en=guest_table ->reached move en optional seen ->
has_word en(strlit "sender")sender ->R en ->account_key_phase true en tx sender ->
(forall caller tail,reached move en (DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail)caller ->
exists key,has_word caller(strlit "recipient")key /\R caller /\account_key_phase true caller tx key) ->
exists key,R seen /\account_key_phase true seen tx key /\has_word seen(strlit "addr")key.
Proof.
intros R Code Visit Sender Start SenderPhase Recipient.
destruct(transfer_optional_read_origin en seen Code Visit)as
(site & caller & args & ls & rt & op_ls & op_rt & At & Called & Entry & Read & -> & Role).
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in *.
set(s:=set_locals op_ls(dec_clock a))in *.
assert(Same:state_frame s=state_frame caller)by reflexivity.
assert(Ca:code a=guest_table)by exact C.
assert(Handoff:forall operand key,has_word caller operand key ->
QJ.entry_call caller get[Var Local operand]account ls rt ->
R caller ->account_key_phase true caller tx key ->
R s /\account_key_phase true s tx key /\has_word s(strlit "addr")key).
{ intros operand key Key Call Tables Phase;split.
- exact(runtime_msg_state_frame caller s bs pl rows n bo arr tx log builder msg fence first Same Tables).
- split.
+ destruct Phase as[(Linked & Lo & Hi)|Heap].
* left;exact(conj(account_reads_frame caller s tx Same Linked)(conj Lo Hi)).
* right;exact(heap_account_read_frame true caller s tx key Same Heap).
+
exact(scalar_account_binding a get_optional optional (strlit "addr")key op_ls op_rt
Ca (proj2 read_declarations)
(scalar_account_binding caller get account operand key ls rt C (proj1 read_declarations)Key Call) Read). }
destruct Role as[(-> & ->)|(tail & -> & ->)].
- exists sender;exact(Handoff (strlit "sender")sender Sender Entry Start SenderPhase).
- destruct(Recipient caller tail At)as(key & Addr & Tables & Phase).
exists key;exact(Handoff (strlit "recipient")key Addr Entry Tables Phase).
Qed.

Theorem transfer_getter_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->reached move en account seen ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(transfer_account_read_origin en seen account Code Visit eq_refl)as(site & caller & args & ls & rt & At & Here & Enter & _ & -> & Role).
destruct Role as[(-> & ->)|(tail & -> & ->)].
- left;exact(scalar_account_binding en get account (strlit "sender")sender ls rt Code(proj1 read_declarations)Sender Enter).
- right;exact(scalar_account_binding caller get account (strlit "recipient")recipient ls rt (path_code _ _ Code _ _ At)(proj1 read_declarations)
(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient)Enter).
Qed.

Theorem transfer_optional_read_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->reached move en optional seen ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(transfer_optional_read_origin en seen Code Visit)as
(site & caller & args & ls & rt & op_ls & op_rt & At & Called & Entry & Read & -> & Role).
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in *.
assert(Ca:code a=guest_table)by exact C.
assert(Handoff:forall operand key,has_word caller operand key ->
QJ.entry_call caller get[Var Local operand]account ls rt ->
has_word (set_locals op_ls(dec_clock a))(strlit "addr")key).
{ intros operand key Key Call.
exact(scalar_account_binding a get_optional optional (strlit "addr")key op_ls op_rt
Ca (proj2 read_declarations)
(scalar_account_binding caller get account operand key ls rt C (proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail & -> & ->)].
- left;exact(Handoff (strlit "sender")sender Sender Entry).
- right;apply(Handoff (strlit "recipient")recipient);[|exact Entry].
exact(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient).
Qed.
End QVx.

Module Qcmg.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QIB QT Qyj QU Qap Qak Q1x Q3C Qq1 QaE QQ QcP Qa6 QeT Qab Qai QeM Q0B Qaf Qan QJ Qbt Qaa QN Qha QG Qaz Qbv Qao QVx.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate.

Theorem indexed_transfer_get_account_invocation input ctxt initial k en fin outcome lower site args
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
calls_here site get args ->preserves_invocation move en R site get args.
Proof.
intros D start R Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Here s body ls rt r t At Live Enter Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(quiet_call_finishes_as_return s t get args body ls rt r Code (proj2 get_declaration)Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached move en account z).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
refine(returning_account_keeps_indexed_tables input ctxt initial k move en z t ret bs pl rows n bo arr tx log builder msg fence first
D Root Entered
(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)
Sponge _ Run).
intros u v value Visit Ready Read.
destruct(transfer_optional_read_address en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(returning_initialized_indexed_optional input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first sender D (reached_trans _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge From SenderRange Read).
- exact(returning_initialized_indexed_optional input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first recipient D (reached_trans _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge To RecipientRange Read).
Qed.

Theorem initialized_indexed_transfer_prefix input ctxt initial k en fin outcome lower site caller
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move en site caller ->transfer_prefix_site site=true ->R caller.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer
Before After Log Cap At Mark.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ intros addr [Older|High];[left;lia|right;exact High]. }
exact(indexed_transfer_prefix en caller site bs pl rows n bo arr tx log builder msg fence first sender recipient
(path_mapped _ _ _ _ Map Root)Live Sender Recipient (Range _ SenderRange)(Range _ RecipientRange)
Order Buffer Before After Log Cap
(fun p args Here=>indexed_transfer_get_account_invocation input ctxt initial k en fin outcome lower p args
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Here)At Mark).
Qed.
End Qcmg.

Module Qcy9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QIB QT Qyj QU Qap Qak Q1x Q3C Qq1 QaE QQ QcP Qa6 QeT Qab Qai QeM Q0B Qaf Qan QJ Qbt Qaa QN Qha QG Qaz Qbv Qao QVx.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qcmg Qp3 QhL QD4 QL8 Q81 Qoy Qaw Qgo QaJ Qg2 QaD QaX Qam Qad QcRv QaH Qar.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Lemma indexed_account_phase {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
separated_block_account_key bs addr ->account_key_phase true s tx addr.
Proof.
intros (Layout & (Read & _) & Floor & Links) [Older|High];[right|left;exact(conj Read High)].
pose proof Layout as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
destruct Read as(hp & row & H & Slot & Ready & Width).
exists hp,row;refine(conj H(conj Slot(conj Ready(conj Width _)))).
unfold heap_read_key,first_read_key,relative_table_key;left;rewrite Width.
pose proof(Floor (Build_record_table 8 20 24 32)(table_address row)
(or_introl eq_refl)(proj2 Slot))as Sep;clear - Older BsTx Sep;lia.
Qed.
Theorem initialized_transfer_optional_rows input ctxt initial k en fin outcome lower seen
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move en (function_body guestFn_get_account_optional) seen ->
exists addr,runtime_message_tables seen bs pl rows n bo arr tx log builder msg fence first /\
account_key_phase true seen tx addr /\has_word seen(strlit "addr")addr.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Visit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Root)as Code.
apply(transfer_optional_table_rows en seen bs pl rows n bo arr tx log builder msg fence first sender Code Visit Sender
(proj1 Live)(indexed_account_phase en bs pl rows n bo arr tx log builder msg fence first sender Live SenderRange)).
intros caller tail At;exists recipient.
split;[exact(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient)|].
pose proof(initialized_indexed_transfer_prefix input ctxt initial k en fin outcome lower _ caller
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Live Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap At eq_refl)as Ready.
exact(conj(proj1 Ready)(indexed_account_phase caller bs pl rows n bo arr tx log builder msg fence first recipient Ready RecipientRange)).
Qed.
End Qcy9.

Module QaWs.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qba3.
Import QT Qyj QU QbH6 Q1x QaE QHT QaL QQ Qa6 Qab Qeo QeM Qag Q0B Qaf Qan QJ Qbt Qaa QN Qha Qaz Qbv Qao.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import QasR QbH5 QbC7 QbC6 Qbk Qad Qae QdM QeT Qa4.
Import alignment.
Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qjr Qac.
Local Opaque guest_table.
Theorem returning_transfer_observed {F}(en t:state 64 F)(R:state 64 F->Prop) ret:
mapped en ->R en ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
(forall p args,calls_here p getter args ->preserves_invocation move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(checked_prefix_path _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(returning_transfer_prefix en s receiver_balance_suffix R M Init Same _ _ Found (orb_true_intro _ _ (or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>transfer_copy_entry_frame en pre R M Init Same Read At)as Before.
destruct(returning_sender_store_globals en x y p outcome M (fun pre At=>Heap _ (Before pre At)) Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _ (path_mapped _ _ _ _ M Entry) (mapped_preserved _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry) Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(returning_account_copy_heap_frame u y h v Mx Ptr Al Max Body)as Frame.
destruct(acct_copy_range u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n heap_limit<=w2n a)in A;lia. }
apply(Carry u y h _ Mx (mapped_preserved _ _ _ _ Body Mx) Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v (entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Rx) Body). }
assert(End:R last).
{ refine(returning_receiver_balance_frame s last R ret _ Heap Carry (path_mapped _ _ _ _ M Found) Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@memory_globals F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v (reached_trans _ _ _ _ _ _ Found At)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@memory_globals F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End QaWs.

Module Q3L.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QIB QT Qyj QU Qap Qak Q1x Q3C Qq1 QaE QQ QcP Qa6 QeT Qab Qai QeM Q0B Qaf Qan QJ Qbt Qaa QN Qha QG Qaz Qbv Qao QVx.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Qcmg Qcy9 QaWs QHp QdM Qp3 Q5M QcP Qb7 Qag Qac.
Import Parameters.
Theorem initialized_indexed_move_high input ctxt initial k en fin value lower a
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
scratchStart<=w2n a ->returning_witness_read_cell move en a ->R fin /\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ memory x a=memory en a).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ now rewrite(f_equal fst Same:memory y=memory x).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Floor & Links) & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ now rewrite(Upper a High).
- intros site args Here x body ls rt r y At (Tables & Word) Enter Run Flow;split.
+ exact(indexed_transfer_get_account_invocation input ctxt initial k en fin _ lower site args bs pl rows n bo arr tx log builder msg fence first
sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here x body ls rt r y At Tables Enter Run Flow).
+ pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
assert(Optional:returning_optional_account_cell_from move en a).
{ intros u last rv Seen Read.
destruct(initialized_transfer_optional_rows input ctxt initial k en fin _ lower u bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Seen)
as(key & Ready & Phase & Addr).
exact(returning_optional_account_high move en u last key rv a bs pl rows n bo arr tx log builder msg fence first
M Seen Ready Phase Addr High Witness Read). }
exact(eq_trans(initialized_scoped_get_account_keeps_high input ctxt initial k move en (set_locals ls(dec_clock x)) y v a D Root Optional
(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter) High Run) Word).
- intros u last rv Seen (Ready & Word) Run.
destruct(indexed_transfer_commit_frame en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Range _ SenderRange)(Range _ RecipientRange) Order Buffer Before After Log Cap Seen Run)as(New & Upper).
exact(conj New(eq_trans(Upper a High)Word)).
Qed.
End Q3L.

Module QNq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY QT QU QQ Qab Qex QXm Qag Qaf Qan QJ QN.

Local Lemma loaded_message_field {F}(s:state 64 F)msg offset value:
has_word s(strlit "msg")msg ->memaddrs s(msg+n2w offset)%w ->
gas_cell s msg offset=panSem.Word value ->
eval s(panLang.Load One(increment(strlit "msg")(n2w offset)))=Some(ValWord value).
Proof.
intros Msg Domain Cell.
cbn[eval];rewrite(increment_eval _ _ _ _ Msg);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[|contradiction].
unfold gas_cell in Cell;rewrite Cell;reflexivity.
Qed.

Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(function_body guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem prologue_transfer_addresses {F}(en caller:state 64 F)site args body ls rt ev msg from dst:
mapped en ->reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->
gas_cell en ev 112=panSem.Word msg ->
memaddrs en(msg+n2w 16)%w ->gas_cell en msg 16=panSem.Word from ->
memaddrs en(msg+n2w 32)%w ->gas_cell en msg 32=panSem.Word dst ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
let entry:=set_locals ls(dec_clock caller)in
body=function_body guestFn_move_ether /\memory_globals entry=memory_globals en /\
has_word entry(strlit "sender")from /\has_word entry(strlit "recipient")dst.
Proof.
intros Map At Called Ev Domain Msg FromDomain Sender ToDomain Recipient Enter entry.
pose proof(path_mapped _ _ _ _ Map At)as Mc.
pose proof(prologue_move_memory en caller site args(proj1 Map)At Called)as Same.
pose proof(prologue_move_operands en caller site args(proj1 Map)At Called)as ->.
assert(Loc:has_word caller(strlit "msg")msg).
{ exact(prologue_move_message en caller site _ msg(proj1 Map)At Called
(prologue_loads_message _ _ _ Ev Domain Msg)). }
assert(Dom:memaddrs caller=memaddrs en)by(rewrite(proj2 Mc),(proj2 Map);reflexivity).
assert(Mem:memory caller=memory en)by exact(f_equal fst Same).
assert(A:eval caller(panLang.Load One(increment(strlit "msg")(n2w 16)))=Some(ValWord from)).
{ apply(loaded_message_field _ msg 16);[exact Loc|now rewrite Dom|unfold gas_cell;now rewrite Mem]. }
assert(B:eval caller(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord dst)).
{ apply(loaded_message_field _ msg 32);[exact Loc|now rewrite Dom|unfold gas_cell;now rewrite Mem]. }
destruct Enter as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite A,B in Args.
destruct(eval caller(Var Local(strlit "v")))as[value|]in Args;[injection Args as <-|discriminate].
destruct prologue_move_decl as(amount & Decl).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end.
2:discriminate Lookup.
injection Lookup as <- <- _.
split;[reflexivity|split;[exact Same|]].
unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End QNq.

Module QPT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiz Qb7 QT Qd7 QcC Qax QiE QbR QhN Qbc QiP QcG QQ QcO Qat QgY Qex Qaf QJ QN Qj0 QFW QG Qis Qae.

Open Scope N_scope.

Import Qcle.

Import QeP Qav QaxD Qak Qpq Qcc Qai QP5 Qaa.

Theorem returning_prologue_witness_separate input ctxt initial k en s t value a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start prologue en ->
reached prologue en after_block_read s ->scratchStart<=w2n a ->
scratch_order(w2n a)(globals en) ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Pro)as Code.
pose proof(Qav.declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Pro Read)as Visit.
destruct(prologue_witness_scratch_cap en s (w2n a)Code Order Read)as(fp & sp & Fp & Sp & Range).
destruct(reached_account_witness_heap start s Map Base Visit)as(hp & Heap & _ & Fit & _).
destruct nibble_global_sources as(Only & Observe & Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D)as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start Map Base Init
after_block_read s Visit)as(buf & Buf & End).
exact(reached_witness_high_cell input ctxt initial k s t value buf a hp sp lower D Visit Above
Heap Fit Sp (proj2 Range) Releases Pairs Low Buf ltac:(lia)Run).
Qed.
End QPT.

Module QcRw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaw Qbl QY QT QL9 Qani QU Qax QcS QZ QQ QcO Qa9 QeT Qab QeM Qac Qag Qaf Qan QaqN QJ Qbt QkB QaH QMq QN Qam Qar Qaz Qbv QaJ Qad Qao QaS Qae.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem returning_clear_storage_mark_keeps_transaction_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret off:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
off+8<=72 ->gas_cell t tx off=gas_cell s tx off.
Proof.
intros Map Layout Visit Run Fit.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Hi0 & Bs & Tx & Fence & Msg & First & Block & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72).
{ left;right;split;reflexivity. }
destruct(Bounds tx 72 Own)as(Low & Width & End).
subst tab;unfold gas_cell.
apply(reusable_set_segment s t hp row key(n2w 1)ret Ready Hp Hi
(path_mapped _ _ _ _ Map Visit)T K V Run tx 72);try assumption.
- exact(proj1(apart_as_segments _ _)Apart tx 72 Own).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](QcO.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Theorem outer_table_field_at_storage_delete {F}(en s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first:
mapped en ->runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
w2n(block_key_address bs)+64<=w2n tx ->
(forall z,reached clear_storage en table_set z ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first) ->
(forall z,reached clear_storage en sk_make z ->
FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))) ->
reached clear_storage en journal_del s ->
gas_cell s tx 32=gas_cell en tx 32.
Proof.
intros Map Layout Buffer Tables Key Visit.
assert(TxFit:w2n tx+72<=dimword 64).
{ destruct Layout as(hp & xs & ys & zs & Ptr & Align & Hi & Bs & Tx & Fence & Msg & First & _).
pose proof(w2n_lt hp);lia. }
destruct(clear_storage_delete_reached_caller en s (proj1 Map)Visit)
as(site & caller & At & Mark & Entry).
set(P:=fun z:state 64 F=>gas_cell z tx 32=gas_cell en tx 32).
assert(Same:forall u v,memory_globals v=memory_globals u ->P u ->P v).
{ intros u v Data Old;unfold P,gas_cell in *;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed & Check).
assert(Before:P caller).
{ refine(reached_prefix_sound delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en site caller (proj1 Map)(reached_root _ _)eq_refl At Mark).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good u v out
(path_code _ _ (proj1 Map) _ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(path_code _ _ (proj1 Map) _ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in *.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs & Args & Lookup & Tick).
destruct clear_prefix_decls as(SetDecl & KeyDecl & SetQuiet & KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+ rewrite Code in Lookup;refine(Same u v _ Live).
exact(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup z v out Code Run).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(ret & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
unfold P;rewrite(returning_clear_storage_mark_keeps_transaction_cell en z v bs pl rows n bo arr tx
log builder msg fence first ret 32 Map(Tables z AtBody)AtBody Run ltac:(lia));exact Live.
+ unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(ret & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(storage_key_range z v (block_key_address bs)ret Code (Key z AtBody)
ltac:(pose proof(w2n_lt tx);lia)Run)as(_ & Words).
unfold P,gas_cell;rewrite Words.
* exact Live.
* right;rewrite frame_slot_offset by lia;lia. }
change(gas_cell(state_frame s)tx 32=gas_cell en tx 32);rewrite Entry;exact Before.
Qed.
End QcRw.

Module Q86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdL QJ Qac Qag Qbl Qaf QN QT.

Open Scope N_scope.

Local Definition set_body:=function_body guestFn_set_account.
Local Definition delete_storage_body:=function_body guestFn_destroy_storage.
Local Definition destroy_body:=function_body guestFn_destroy_account.
Local Definition commit_body:=function_body guestFn_modify_state_commit.

Local Definition account_writes f:bool:=
bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=
account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.

Local Example commit_control_checked:
checked_frame_control (fun _=>false)account_writes destroy_body=true /\
checked_frame_control (fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_leaf_declarations:
FLOOKUP guest_table(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP guest_table(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.

Definition returning_account_write_cells {F} root(start:state 64 F)a:Prop:=
forall body s t value,
(body=set_body \/body=delete_storage_body) ->reached root start body s ->
evaluate(body,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.

Theorem returning_modify_state_commit_frame {F} root(start s t:state 64 F)a ret:
code start=guest_table ->returning_account_write_cells root start a ->
reached root start commit_body s ->evaluate(commit_body,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code Writes Visit Run.
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_leaf_declarations as(SetDecl & StorageDecl & DestroyDecl).
assert(Leaf:returning_frame_calls root start P account_writes).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold account_writes in Allowed;apply orb_true_iff in Allowed as[Name|Name];
apply bool_decide_spec in Name;subst f;unfold lookup_code in Lookup;
[rewrite SetDecl in Lookup|rewrite StorageDecl in Lookup];
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup|injection Lookup as <- _ _|discriminate Lookup];
unfold P in *;change(memory v a=memory s a).
- rewrite(Writes _ _ _ _ (or_introl eq_refl)At Eval);exact Before.
- rewrite(Writes _ _ _ _ (or_intror eq_refl)At Eval);exact Before. }
assert(Commit:returning_frame_calls root start P commit_calls).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold commit_calls in Allowed;repeat rewrite orb_true_iff in Allowed;destruct Allowed as[[LeafName|Destroy]|Pure].
- exact(Leaf _ _ _ _ _ LeafName Lookup _ _ _ At Eval Before).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite DestroyDecl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control root start P Code(fun _=>false)account_writes Leaf
ltac:(intros p No;discriminate No)destroy_body(proj1 commit_control_checked)
u v _ At Eval Logic.I Before).
- pose proof(path_code _ _ Code _ _ At)as Cu.
pose proof(arithmetic_reader_sound 8 f Pure vs body ls rt Lookup u v _ Cu Eval)as Same.
unfold P in *;change(memory v a=memory s a).
pose proof(f_equal fst Same)as Mem;change(memory v=memory u)in Mem;rewrite Mem;exact Before. }
exact(checked_normal_frame_control root start P Code(fun _=>false)commit_calls Commit
ltac:(intros p No;discriminate No)commit_body(proj2 commit_control_checked)
s t _ Visit Run Logic.I eq_refl).
Qed.

Import SourceSemantics Parameters.
Import QG Qav QQ Qak Qab Qbv QqD Qbo Qao Qaa.




















Local Transparent guest_table.
End Q86.

Module QbRz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbl QY QT QbiK Qbp5 QcRw QU QcS QaE QQ Qa9 Qab Qac Qag Qaf QJ QdL QaH Qaa QN Qaz Qbv Qao Q86 Qae.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation set_account := (function_body guestFn_set_account).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation journal_set := (function_body guestFn_jset).
Local Abbreviation storage_key := (function_body guestFn_sk_make).

Definition journal_binding {F}(s:state 64 F)log:Prop:=
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).

Definition storage_clear_tables {F}(s:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
R s /\(forall z,reached clear_storage s table_set z ->R z) /\
(forall z,reached clear_storage s storage_key z ->
FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))) /\
(forall z,reached clear_storage s journal_del z ->R z /\journal_binding z log).

Local Definition is_mark f:=bool_decide(f=strlit "htab_set").
Local Definition is_key f:=bool_decide(f=strlit "sk_make").
Local Definition is_jdel f:=bool_decide(f=strlit "jdel").
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Definition clear_callee f:=arithmetic_reader 10 f||is_mark f||is_key f||is_jdel f.

Local Example commit_high_control:
checked_frame_control(fun _=>false)clear_callee clear_storage=true /\
checked_frame_control(fun _=>false)is_jset set_account=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_high_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)) /\
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(journal_set,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.

Theorem returning_clear_storage_keeps_high_cell {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>runtime_message_tables state bs pl rows n bo arr tx log builder msg fence first in
mapped s ->storage_clear_tables s R bs log ->w2n bs+80<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros R Map (Layout & Marks & Key & Deletes) Before After Buffer High Run.
pose proof Layout as(hp & xs & ys & zs & H & Al & Hi & Bs & Tx & Fence & Msg & First & _ & Ts & _).
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_high_decls as(SetDecl & KeyDecl & DeleteDecl & _).
assert(Callees:returning_frame_calls clear_storage s P clear_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Keep.
unfold clear_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|Mark]|Make]|Delete].
- pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
pose proof(@arithmetic_reader_sound F 10 f Pure vs body ls sh Lookup u v _ Code Eval)as Same.
change(memory v a=memory s a);rewrite(f_equal fst Same:memory v=memory u);exact Keep.
- unfold is_mark in Mark;apply bool_decide_spec in Mark;subst f.
unfold lookup_code in Lookup;rewrite SetDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
change(memory v a=memory s a).
rewrite(returning_clear_storage_mark_keeps_high_cell s u v bs pl rows n bo arr tx log builder msg
fence first value a Map(Marks u Visit)Visit Eval High);exact Keep.
- unfold is_key in Make;apply bool_decide_spec in Make;subst f.
unfold lookup_code in Lookup;rewrite KeyDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
destruct(storage_key_range u v (block_key_address bs)value Code (Key u Visit)
ltac:(pose proof(w2n_lt hp);lia)Eval)as(_ & Words).
change(memory v a=memory s a);rewrite Words;[exact Keep|right;change scratchStart with (w2n heap_limit)in High;lia].
- unfold is_jdel in Delete;apply bool_decide_spec in Delete;subst f.
unfold lookup_code in Lookup;rewrite DeleteDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
destruct(Deletes u Visit)as(Tables & Log & Cap).
pose proof(outer_table_field_at_storage_delete s u bs pl rows n bo arr tx log builder msg fence first
Map Layout Buffer Marks Key Visit)as Outer.
change(memory v a=memory s a).
rewrite(returning_clear_storage_delete_keeps_high_cell s u v bs pl rows n bo arr tx log builder msg
fence first value a Map Tables Ts Outer Before After Log Cap Visit Eval High);exact Keep. }
exact(checked_normal_frame_control clear_storage s P (proj1 Map)(fun _=>false)clear_callee
Callees ltac:(intros p No;discriminate No)clear_storage(proj1 commit_high_control)
s t _ (reached_root _ _)Run Logic.I eq_refl).
Qed.

Definition commit_layout_sites {F}(en:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
(forall u,reached commit en journal_set u ->R u /\journal_binding u log) /\
(forall u,reached commit en clear_storage u ->storage_clear_tables u R bs log).

Theorem returning_commit_keeps_high_cell_from_tables {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>runtime_message_tables state bs pl rows n bo arr tx log builder msg fence first in
mapped en ->commit_layout_sites en R bs log ->w2n bs+80<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros R Map (Journal & Clear) Before After Buffer High Run.
refine(returning_modify_state_commit_frame commit en en t a ret (proj1 Map) _ (reached_root _ _)Run).
intros body u v value [->| ->] Visit Eval.
- set(P:=fun z:state 64 F=>memory z a=memory u a).
assert(Setter:returning_frame_calls set_account u P is_jset).
{ intros f vs p ls rt Allowed Lookup s z rv At Run' Keep.
unfold is_jset in Allowed;apply bool_decide_spec in Allowed;subst f.
unfold lookup_code in Lookup;rewrite(proj2(proj2(proj2 commit_high_decls)))in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Within.
destruct(Journal s Within)as(Tables & Log & Cap).
change(memory z a=memory u a).
rewrite(returning_commit_jset_keeps_high_cell en s z bs pl rows n bo arr tx log builder msg fence
first rv a Map Tables Before After Log Cap Within Run' High);exact Keep. }
exact(checked_normal_frame_control set_account u P (path_code _ _ (proj1 Map) _ _ Visit)
(fun _=>false)is_jset Setter ltac:(intros p No;discriminate No)set_account(proj2 commit_high_control)
u v _ (reached_root _ _)Eval Logic.I eq_refl).
- exact(returning_clear_storage_keeps_high_cell u v bs pl rows n bo arr tx log builder msg fence
first value a (path_mapped _ _ _ _ Map Visit)(Clear u Visit)Before After Buffer High Eval).
Qed.
End QbRz.

Module Qjy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb7 QT Qd7 QU Qak QbRz QaE QQ QcP Q6w Qp3 Qab Qai QoT Qex QPT Qaf Qan QJ QaH Qaz Qaa QN QG Qao Q5M.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).

Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Definition reached_transfer_table_frames {F}(en:state 64 F):Prop:=
(forall s t value,
reached move_body en commit s ->
evaluate(commit,s)=(Some(panSem.Return value),t) ->
exists bs pl rows n bo arr tx log builder msg fence first,
commit_layout_sites s
(fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first)bs log /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\w2n(block_key_address bs)+64<=w2n tx) /\
(forall s t value,
reached move_body en optional_body s ->
evaluate(optional_body,s)=(Some(panSem.Return value),t) ->
exists key bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
account_key_phase true s tx key /\has_word s(strlit "addr")key).

Definition reached_prologue_transfer_table_frames {F}(en:state 64 F):Prop:=
forall move,reached prologue en move_body move ->reached_transfer_table_frames move.

Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],(move_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem prologue_transfer_scopes_from_table_frames input ctxt initial k en r fin a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->
lower<=clock fin ->scratchStart<=w2n a ->scratch_order(w2n a)(globals en) ->
reached_prologue_transfer_table_frames en ->
prologue_transfer_scopes start en a.
Proof.
intros D start Earlier Saved Pro Whole Low Above Order Rows site s args body ls rt At Called Entry Global.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Pro)as Code.
destruct prologue_move_decl as(amount & Decl).
pose proof Entry as(vs & Args & Look & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ At)Decl Look)as ->.
set(move:=set_locals ls(dec_clock s))in *.
assert(Within:reached prologue en move_body move).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(path_mapped _ _ _ _ Map Global)as Mm.
destruct(Rows move Within)as(Commit & Optional).
assert(Witness:returning_witness_read_cell move_body move a).
{ intros u v value Visit Run.
pose proof(reached_trans _ _ _ _ _ _ Within Visit)as Actual.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Actual Whole Run)as Time.
exact(returning_prologue_witness_separate input ctxt initial k en u v value a lower
D Earlier Saved ltac:(lia) Pro Actual Above Order Run). }
intros fn u v value [->| ->] Visit Run.
- refine(initialized_scoped_get_account_keeps_high input ctxt initial k move_body move u v value a
D Global _ Visit Above Run).
intros entry last result ReadAt Eval.
destruct(Optional entry last result ReadAt Eval)
as(key & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Tables & Phase & Addr).
exact(returning_optional_account_high move_body move entry last key result a bs pl rows n bo arr tx
log builder msg fence first Mm ReadAt Tables Phase Addr Above Witness Eval).
- destruct(Commit u v value Visit Run)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Layout & Before & After & Buffer).
exact(returning_commit_keeps_high_cell_from_tables u v bs pl rows n bo arr tx log builder msg fence
first value a(path_mapped _ _ _ _ Mm Visit) Layout Before After Buffer Above Run).
Qed.
End Qjy.

Module Q3M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qax Qaj QeN Qbc QcO Qat QoT Qex Qaf Qan QJ QbJ QN.

Open Scope N_scope.

Local Definition move_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000 [](QcO.callees prologue_dispatch).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_move_away_from_transfer_branch:
forallb(excluded_entry move_site dispatch_name)(functions guestAst)=true /\
excludes_site move_site dispatch_name prologue_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match prologue_prefix with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
prologue_prefix=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma zero_transfer_guard {F}(en:state 64 F)msg:
memaddrs en(msg+n2w 136)%w ->gas_cell en msg 136=Word(n2w 0) ->
eval(prologue_entry en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=prologue_entry en msg).
pose proof(increment_eval s (strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(read_stored_scalar s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s (panLang.Load One(QU.increment(strlit "msg")(n2w 136)))
with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0) then n2w 1 else n2w 0))
|_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.

Theorem zero_transfer_excludes_move_ether {F}(en caller:state 64 F)site args ev msg:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->gas_cell en msg 136=Word(n2w 0) ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:move_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed & Dispatch).
rewrite prologue_shape in Visit.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & First)].
{ pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(reach_first _ _ _ _ Rest)as[(<- & <-)|(body & entry & Step' & Rest')];[discriminate Move|].
pose proof(prologue_loads_message en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(gas_load _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as <- end.
set(s:=prologue_entry en msg)in *.
destruct(reach_first _ _ _ _ Rest')as[(<- & <-)|(body & at_body & Edge & Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Before)].
- rewrite prologue_prefix_shape in Within.
destruct(reach_first _ _ _ _ Within)as[(<- & <-)|(body & selected & Branch & After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>
is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;
rewrite Off in Tested;injection Tested as <-
end.
change(reached panLang.Skip s site caller)in After.
pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(excluded_reach move_site dispatch_name Closed prologue_dispatch at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Q3M.

Module Q4z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qos Qaiu Qpr Qor Qd2 Qk9 QC9 QmU Quc Qfa QvJ Qns QCf Qpl QQa QGI Qoj QGu Qca Qaq Qfc QY QbK Qcm Qah QQ Qak Qav Qao Qab Qaa QG QJ Qaf Qan QN QT.

Open Scope N_scope.







Local Example delegation_decl:
FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)).
Proof. vm_compute;reflexivity. Qed.









Import QaGj QhK Qamq Qd7 QaIw QO2 Qay Qbo Qa4.
End Q4z.
