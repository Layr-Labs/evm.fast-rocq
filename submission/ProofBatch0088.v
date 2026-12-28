From Candidate Require Import ProofBatch0054 ProofBatch0067 ProofBatch0047 ProofBatch0051 ProofBatch0043 ProofBatch0013 ProofBatch0004 ProofBatch0044 ProofBatch0009 ProofBatch0000 ProofBatch0014 ProofBatch0015 ProofBatch0005 ProofBatch0023 ProofBatch0018 ProofBatch0045 ProofBatch0046 ProofBatch0070 ProofBatch0069 ProofBatch0068 ProofBatch0057 ProofBatch0076 ProofBatch0087 ProofBatch0077 ProofBatch0055 ProofBatch0086 ProofBatch0074 ProofBatch0022 ProofBatch0036 ProofBatch0056 ProofBatch0063 ProofBatch0058 ProofBatch0071 ProofBatch0042 ProofBatch0049 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0006 ProofBatch0037 ProofBatch0024 ProofBatch0001 ProofBatch0035 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0053 ProofBatch0041 ProofBatch0080 ProofBatch0072 ProofBatch0007 ProofBatch0030 ProofBatch0059 ProofBatch0019 ProofBatch0027 ProofBatch0003 ProofBatch0011 ProofBatch0012 ProofBatch0010 ProofBatch0033 ProofBatch0025 ProofBatch0031 ProofBatch0028 ProofBatch0061 ProofBatch0008 ProofBatch0017 ProofBatch0032 ProofBatch0066 ProofBatch0065 ProofBatch0073 ProofBatch0060 ProofBatch0020 ProofBatch0075 ProofBatch0064 ProofBatch0078 ProofBatch0079 ProofBatch0084 ProofBatch0082 ProofBatch0062 ProofBatch0083 ProofBatch0081.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.

Module Qakl.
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
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import QAH Q2L QbT Qdp.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QON QmF.
Import QanI QalF Qcd Qli QnD.

 
Theorem Yg0a {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
Yj s msg 152=Word dst ->
(forall h target,Yo s h ->Ybb s h target ->Yv target=dst ->YaM s h target /\
Yoi(Yv target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target))
(YcT(table_arrays_at target))(table_stride target)key(Yas target)) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(exists hp top target arrays,Yo s hp /\Ybb s hp target /\Yo t top /\Yv target=dst /\
YaM t top(Ydt target arrays) /\(Ydt target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros BsOwn TxOwn FenceOwn M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Strong ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(Ybg s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & Dw & _)).
change(Yj s msg 152=Word(Yv target))in Dptr;change(Yas target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as RdT.
destruct(Strong hp target Ptr RdT(eq_sym Di))as(Row0 & Rq).
destruct(YjIt s t hp owns front target post key value ret M ltac:(congruence)Key Val ND Bounds Rq Ptr A Max Row0 Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|split;[exact W|exists hp,top,target,arrays;exact(conj Ptr(conj RdT(conj P(conj(eq_sym Di)(conj Ready Origin)))))]].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YA5 s t ret M Run)as Gl.
exists top,old,fresh,(pre++Ydt target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(YSN t msg _ pre target post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*
replace((old++fresh)++(pre++Ydt target arrays::post))with(front++Ydt target arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qakl.

Module Q2C.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import words.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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

Import QJ Qao QU QyX Qae Qat Qa0 Qik Qdl QbD QjK Qd9 Qro QdP Qcw Qkp.

Import QbY QnW Qff Qee Qan.
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ.
Import QCQ Qac.
Import Qb5 Qbn.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qar Qad QdL Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import ffi.
Import QaA Qbx QbT QbL QcJ Qdr Qkg QwL QY QT Qah QU Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan QZ Qcw QdQ QcI Qdg Qct QaN Qhy Qdf QbY QaI QaM QQ Qat Q0o Qa9 Qd8 Qab QaC Qdp QvB Qn0 QaY QbN QJ QbI QfL Qa8 Qaa QN Qc7 Qe2 QcG Qad Qam QiK Qq3 Qaod QD6 Qi3 Qaeo Qae.
Import Qiu QajE Qcd Qav QaG Qar Qac Qe0 Qa4 Qh6 QcD QnD Qaq Qdk Qk2 Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE Qbf.

Import QEc QxQ QON QbM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Ydem {F}(s t:state 64 F)child r hp a ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yv r) ->
Ya s(strlit "addr")a ->YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yas r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yat(fun b len=>b=a /\len=24)r ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
(forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\
(forall key,List.In key[strlit "bs";strlit "ts";Yae false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaB _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(Ydi s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(Ydi s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(Ydi s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as <-.
assert(Etr:tab=Yv r).
{ pose proof(YbJr s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaM e2 hp r)by exact(Yhs s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yo e2 hp)by exact H.
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
split.
- intros cell Hc;rewrite Mt;exact(YJ9 e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body cell Hc).
- intros key In;rewrite Gt;exact(YA5 e2 z v Me2 Body key In).
Qed.

 
Theorem YlJj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child key written second pa pb ret:
let pair:=[auth_row written pa;auth_row second pb]in
mapped s ->YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
YtO s bs pl rows n bo arr tx log builder msg fence first child ->(exists v,Yj s child 168=Word v) ->
Ya s(strlit "addr")key ->aligned 3 key ->
(forall hp r,Yo s hp ->Yj s msg 152=Word(Yv r) ->Ybb s hp r ->
w2n key+24<=w2n hp /\Yat(fun c k=>c=key /\k=24)r /\YdC s hp(Yr7 Yl3 written)pair /\
(forall row,List.In row pair ->Yat(YV row)r)) ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists hp stop moved,Yo s hp /\Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
Yj s msg 152=Word(Yv moved) /\YaM t stop moved /\YdC t stop(Yr7 Yl3 written)pair /\
(forall row,List.In row pair ->Yat(YV row)moved) /\
YtO t bs pl rows n bo arr tx log builder msg fence first child.
Proof.
intros pair M Fr Ev(G & (C1 & C2) & L1 & L2)(v & V168)Key Ak KeyFacts Run.
destruct G as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tr & W & Gr & ND & Bnd).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(Yj s msg 152=Word(Yv a))in Sa;change(Yj s msg 160=Word(Yv b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Nab:Yv a<>Yv b).
{ rewrite map_app in ND;apply NoDup_app_remove_l in ND;cbn in ND;inversion ND as[|? ? Na _];intros E;apply Na;left;exact(eq_sym E). }
destruct(proj1 Gr a Ia)as(Ra & ApO).
pose proof(conj Ra(YalK s msg 152 hp a L1 Sa Ra))as TrA.
destruct(proj1 Gr b Ib)as(Rb & _).
pose proof(conj Rb(YalK s msg 160 hp b L2 Sb Rb))as TrB.
assert(Slot:Yj s child 168=Word(Yv a)).
{ unfold Ybf,Y8 in C1;unfold Yj in *;rewrite V168,Sa in C1;cbn in C1;subst v;exact V168. }
assert(Wb24:Yas a<=24)by(rewrite Wa;vm_compute;discriminate).
destruct(KeyFacts hp a H Sa Ra)as(Kh & ApK & Gp & PAp).
destruct(Yd4t s t child a hp key written second pa pb ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Gp PAp Run)
as(stop & moved & Hs & Als & Sp & Ad & By & St & Tm & Gm & Pm & Xm & Keep & D & B).
destruct(Ydem s t child a hp key ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Run)as(Hi & Gn).
assert(High:forall off,off=168 \/off=176 ->memory t(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros off Off;apply Hi;pose proof(proj1 Fr)as Lw;change(w2n Yy<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
rewrite Yq by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);lia. }
set(owns:=YR bs pl rows n bo arr tx log builder fence first)in *.
assert(KeepB:forall b0 len x,88<=w2n b0 ->24<=len ->w2n b0+len<=w2n hp ->(forall c k,YV a c k ->YS b0 len c k) ->
YA b0 len x ->memory t x=memory s x).
{ intros b0 len x L0 L24 Lh Sep C;apply(Keep b0 len x L0 L24 Lh);[|exact C].
intros b' n0 c k(-> & ->)Sg;exact(Sep c k Sg). }
destruct(YkWW s t bs pl rows n bo arr tx log builder msg fence first hp old fresh[a;b][]a moved stop Lay Gr(fun q m Q=>match Q with end)Ia
Hs Als Sp(Gn _(or_introl eq_refl))(Gn _(or_intror(or_introl eq_refl)))D B KeepB Ad By St(proj1 Tm)Xm)as(RMt & _).
destruct(Bnd fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(F88 & F24 & Fh).
assert(MsgKeep:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply(KeepB fence(w2n first-w2n fence));[exact F88|exact F24|exact Fh| |].
- intros c k Sg;exact(ApO fence(w2n first-w2n fence)c k(or_intror(conj eq_refl eq_refl))Sg).
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
assert(TrBt:YaM t stop b).
{ apply(truncate_row_mono t hp stop b);[|exact(proj1 Sp)].
apply(Yed s t hp b TrB D B).
intros c k x Sg Cx.
destruct(Ycu s hp _ _ _ _(proj2(proj2(proj2 Rb)))(proj1 Rb)(proj1(proj2(proj2 Rb)))c k Sg)as(C88 & C24 & Ch).
apply(KeepB c k x C88 C24 Ch);[|exact Cx].
intros c' k' Sa';exact(proj2 Gr a b Ia Ib Nab c k c' k' Sg Sa'). }
exists hp,stop,moved;split;[exact H|split;[exact Hs|split;[exact Als|split;[exact Sp|split;[rewrite Ad;exact Sa|split;[exact Tm|split;[exact Gm|split;[exact Pm|]]]]]]]].
split;[exact RMt|split].
- unfold Ybf,Y8 in *;rewrite(High 168),(High 176),(MsgKeep 152),(MsgKeep 160)by auto;exact(conj C1 C2).
- split.
+ exists stop,moved;split;[unfold Yj;rewrite(MsgKeep 152)by auto;rewrite Ad;exact Sa|exact Tm].
+ exists stop,b;split;[unfold Yj;rewrite(MsgKeep 160)by auto;exact Sb|exact TrBt].
Qed.
End Q2C.

Module QadR.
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
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qem.
Import QAH QON.
Import QbT QWm Qes Q6V QqU.
Import Qdp Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import words alignment.
Import Qakz Qfv Qar Qa4 Qaq QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Import QYu QUb QaG.
Import Q8e QbT QxM.
Import Qamr QajE Qcd.
Import Parameters.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).

 
Theorem YkEX {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
Ywj s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
YbA s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Yj s msg 152=Word dst ->
(forall h target,Yo s h ->Ybb s h target ->Yv target=dst ->YaM s h target /\
Yoi(Yv target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target))
(YcT(table_arrays_at target))(table_stride target)key(Yas target)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(Ywj t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X /\YbA t msg) /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(exists hp top target arrays,Yo s hp /\Ybb s hp target /\Yo t top /\Yv target=dst /\
YaM t top(Ydt target arrays) /\(Ydt target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros(RunTables & Catalog)Index Bo To Fence Slot Strong M T K V Run.
destruct(Yg0a s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong T K V Run)as(Final & Frame & Moved).
split;[|exact(conj Frame Moved)].
set(extra:=fun(top:word 64)parts records zones=>(Ycr parts records zones packet bytes /\YzQ t top parts records zones msg) /\
(forall b len,Yea t top dir parts records zones b len ->X b len)).
assert(After:YSj t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs /\YbA t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto))as Global.
refine(Yd2H s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep((Packet & Heat) & Cov).
destruct(YfhZ s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds & warm & Bind & Unique & Gr).
set(ext:=Yd4B owns msg old fresh index)in *.
destruct RunTables as(h & os & fs & ws & H & A & Max & _);unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
destruct(YlJJ s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep & ReadCells & ExD).
exists top,(Yvu parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r & [->|I] & Piece)]].
+ now left.
+ now left.
+ right;right;now left.
+ right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(YbNT s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(YvN s t hp top dir parts(Yvu parts hp top)records zones Dir
(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(Ydz5 t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+ now rewrite Global.
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+ intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h & ps & rs & zs & old & fresh & index & H & D & B & Tx & Group & Rdy & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heated & IX) & Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End QadR.

Module Qa1S.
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
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Theorem YcpB input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
apply(YkD6 block_lookup_tail s s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret
(path_mapped _ _ _ _ M Full)(reached_root _ _)Init Arg Slot Row);[|exact Run].
intros u v r W Inv E.
assert(K:FLOOKUP(globals u)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out u _ D Root(Yn _ _ _ _ _ _ At W)),
<-(YkW input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaN _ _ _ _ W)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(YcGB input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib r
D(Yn _ _ _ _ _ _ Full W)K L F I U P Inv E ltac:(lia)).
Qed.
End Qa1S.

Module QbOl.
Import Qas.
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
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QdL QmF Qfn Qah QOr.
Local Abbreviation allocation:=(Yhh false).
Import Qagv Qk2.
Import Qb9y QaIn QaLI.
Theorem Yd65 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YbA t msg.
Proof.
intros owns M Base Root Low Before Hi Align KB Init Stable Run.
destruct(YdQX initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Stable Run)as(Final & MsgWords & WarmWords).
destruct Init as((h & os & fs & ws & Ph & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & More) &
hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as <-.
set(none:=fun(_:word 64)(_:N)=>False).
assert(Away:Yat(YtV none buf)index)by(intros b k q n0[[]|B];apply Scratch;exact B).
assert(Range:forall b k,YtV none buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp)
by(intros b k[[]|(-> & ->)];unfold sourceBase in Low;lia).
destruct(Yac8 initial s t hp index buf rv none M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & _).
assert(R:forall r,List.In r ws ->Ybb s hp r)by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YezN s t msg hp top index(Ydt index arrays)ws Stable H ltac:(lia)Name Ready _ New eq_refl Origin Warm _ R _).
- rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)(YN _ _(proj1 M)_ _ Root)(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(R r I)as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm R r b k a I)).
Qed.
End QbOl.

Module QbC1.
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
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qfn Q9f QbJz QaLL Qa2Z QUI Qip.
Theorem YbsY input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YbA t msg.
Proof.
intros owns D start Root At Nib lo L F I U P Init Stable Low Hi Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YoL block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- exact(Ynm s t msg Eq Stable).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yq8 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
pose proof(YgQ6 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te(Ynm s en msg Entry Stable)In Exec)as Se.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Row).
destruct(Yc43 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out before _ D Root To),<-(YkW input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
exact(Ynm last t msg Exit(YaFa input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P
(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)Low Hi(Ynm fin before msg Next Se)RunW ltac:(lia))).
Qed.
End QbC1.

Module QbOm.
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
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qfn Q9f QbJz QaLL Qa2Z QUI Qip.
Import QbGo QbJA QXn.
Theorem Yjdz input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YnK s t tx /\forall b len a,owns b len ->YA b len a ->lo<=w2n a ->memory t a=memory s a.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YoL block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[split|].
+ exact(f_equal(fun z=>Yj z tx 16)Eq).
+ intros q Sq off O;exact(f_equal(fun z=>Yj z q off)Eq).
+ intros b len a Own Cell Lo;exact(f_equal(fun z=>memory z a)Eq).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yq8 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
destruct(YgQ5 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te In Exec)as((Aw & Fields) & MarkW).
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Row).
destruct(Yc43 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out before _ D Root To),<-(YkW input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
destruct(YhvL input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P
(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)RunW ltac:(lia))as((Bw & Later) & WitW).
assert(Bf:Yj before tx 16=Yj fin tx 16)by(exact(f_equal(fun z=>Yj z tx 16)Next)).
split;[split|].
+ change(Yj(Yl t)tx 16=Yj(Yl s)tx 16);rewrite Exit,<-Entry;exact(eq_trans Bw(eq_trans Bf Aw)).
+ intros q Sq off O;change(Yj(Yl t)q off=Yj(Yl s)q off);rewrite Exit,<-Entry.
assert(Se:Yj en tx 16=Word q)by(change(Yj(Yl en)tx 16=Word q);rewrite Entry;exact Sq).
exact(eq_trans(Later q(eq_trans Bf(eq_trans Aw Se))off O)(eq_trans(f_equal(fun z=>Yj z q off)Next)(Fields q Se off O))).
+ intros b len a Own Cell Lo;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(eq_trans(WitW b len a Own Cell Lo)(eq_trans(f_equal(fun z=>memory z a)Next)(MarkW b len a Own Cell))).
Qed.
End QbOm.

Module Qb9X.
Import Qas.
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
Import QF3 QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QaE1 QaO QaT.
Import QbW Qcb.
Theorem YbTd {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:

mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yhh false)s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(Yhh false,s)=(Some(panSem.Return rv),t) ->
forall h r,Yo t h ->Yay t h r ->Yj t bs 72=Word(Yv r) ->exists hp,Yo s hp /\Yay s hp r /\Yj s bs 72=Word(Yv r).
Proof.
intros M Base Root Low Before Hi Align KB(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest)Run.
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & _).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as <-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>YLc bs tx(old++fresh)b k \/(b=n2w 88 /\k=prefix)).
assert(IdxEnd:w2n(Yv index)+88<=w2n hp)by(exact(proj2(Yc1 s hp index _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,YtV pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L & W & Wide & Live);exact(Ycu s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:Yat(YtV pinned buf)index)by(intros b k q m[[A|(-> & ->)]|A]Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(Yc1 s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(Yac8 initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top & arrays & _ & _ & _ & _ & _ & _ & Words).
intros h r P R Slot.
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC Bl Member)as(xs & q & ys & Eq & Bind & _).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InQ(or_introl Q))as Rq;pose proof(proj2 Bind)as S;change(Yj s bs 72=Word(Yv q))in S.
assert(Cell:Yj t bs 72=Yj s bs 72).
{ unfold Yj;apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;rewrite Yq by(pose proof(w2n_lt hp);lia);unfold sourceBase in Low;lia|rewrite Yq by(pose proof(w2n_lt hp);lia);left;lia]. }
assert(Id:Yv r=Yv q)by congruence.
assert(Seg:YV q(Yv q)88)by(left;auto).
assert(Pin:pinned(Yv q)88)by(left;right;right;exists q;auto).
destruct(Range _ _(or_introl Pin))as(_ & _ & End).
assert(Own:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yv q)off=Yj s(Yv q)off).
{ intros off O;unfold Yj;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in O;lia).
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q InQ)_ _ _ _ Own Seg);[right|left];lia. }
assert(D:YAQ t(Yv q)=YAQ s(Yv q))by(unfold YAQ,YMC;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:r=q)by(rewrite <-(Yqh t h r(YaO t h r R)),Id,D;exact(Yqh s hp q(YaO s hp q Rq))).
subst r;exists hp;auto.
Qed.
End Qb9X.

Module QbXK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Theorem YcGq {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop)out:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Ygy s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s hp ix ->forall b len,YV ix b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs X s dir out) ->
YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs Y t dir out) /\
exists top ix,Yo t top /\Yay t top ix /\(forall b len,YV ix b len ->Y b len) /\FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv ix)).
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Run.
pose proof(YdQW initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
destruct Accounts as(_ & Addr & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
set(keep:=YabI s hp dir registry R ks ns ord half parts records zones).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & Hp & Al & Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap & os & fs & ws & P & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(heap=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs & Tx & Cell & Buf & Key).
assert(Bounds:forall b n0,YtV keep buf b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros b n0[Phys|(-> & ->)];[exact(Yalx X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b n0 Phys)|unfold sourceBase in Low;lia]. }
assert(Apart:Yat(YtV keep buf)ix).
{ intros b n0 c k[Phys|BufReg]Piece;[|exact(Scratch _ _ _ _ BufReg Piece)].
exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(Yac8 initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top & arrays & Hit & A & Grow & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
split.
- refine(Yc42 X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Ms AT(ex_intro _ top(conj Hit(conj A Grow)))_ Dom Byte Names Final(fun top T=>YaJH s t hp top X H T)).
intros b len a Phys Cell0;apply(Words b len a Phys Cell0).
pose proof(Y2o X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb Buf b len Phys)as Away.
unfold YA,YS in *;lia.
- exists top,(Ydt ix arrays);refine(conj Hit(conj New(conj _ _)));[|rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name].
exact(YaYH s t hp top X ix(Ydt ix arrays)H Hit New eq_refl Origin(Cov hp ix H Name Ready)).
Qed.
End QbXK.

Module Qb9Y.
Import Qas.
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
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QdL QmF Qfn Qah QOr.
Local Abbreviation allocation:=(Yhh false).
Example allocation_record_names:
(forallb(Qah.entry_ok(strlit "bs")YL2)(functions guestAst)=true /\keeps_key(strlit "bs")YL2 allocation=true) /\
(forallb(Qah.entry_ok(strlit "ts")YL2)(functions guestAst)=true /\keeps_key(strlit "ts")YL2 allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QcFn.
Import QDZ Qasx.
Theorem Yd64 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
forall X,Yje s bs tx msg owns X ->Yje t bs tx msg owns X.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run X Cov.
destruct(YeYN initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)as(Words & _).
pose proof(proj1 Tables)as R;pose proof R as(hp & os & fs & ws & H & Rest).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yb24 s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros os0 fs0 ws0;exact(Words hp os0 fs0 ws0 H).
Qed.
End Qb9Y.

Module Qcii.
Import Qxh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import QbXK QK0 Qzi Qbf7 Qbzi QbA Qazk QiI.
Import QCo.
Theorem YhtZ {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Ygy s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s hp ix ->forall b len,YV ix b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
YbA s msg ->YLt s dir buf ->YAj s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet) /\
Yq0 s t /\ YLt t dir buf /\YAj t /\Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(YcGq initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(YdQW initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
set(keep:=fun b len=>YabI s hp dir registry R ks ns ord half parts records zones b len \/ YV item b len \/ (b=tx /\len=72)).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & Hp & Al & Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap & os & fs & ws & P & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(heap=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs & Tx & Cell & Buf & Key).
assert(Bounds:forall b n0,YtV keep buf b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros b n0[[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(Yalx X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0 & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:Yat(YtV keep buf)ix).
{ intros b n0 c k[[Phys|[Seg|TxSeg]]|BufReg]Piece;[|exact(Ybb0 _ _(Pairs hp ix item H Name Named Ready Ready60)b n0 c k Seg Piece)|exact(IXapart _ _ _ _(or_intror(or_introl TxSeg))Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(Yac8 initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top & arrays & Hit & A & Grow & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
assert(NamedT:FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv item))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:Yay t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0 & Wi & Wide & Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes item)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg))C);specialize(Slab b len Seg);unfold YA in C;lia. }
split;[|split;[exact(YatX s t hp top item H Named Ready60 NamedT Ret)|split;[exact(Yb37 t dir buf top item NamedT Ret(Span hp item H Named Ready60))|split]]].
- refine(YaY1 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(YoN s t hp top dir parts parts records zones Dir Ms Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:YabI s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a(or_introl Phys)C).
pose proof(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold YA,YS in *;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(Ya6 t h top st item(YaO t h st Rs)(YaO t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=Ydt ix arrays).
{ apply(Ya6 t h top ac _(YaO t h ac Ra)(YaO t top _ New)).
assert(NamedA:FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv ix)))by(rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(YbU8 s t hp top ix item _ Ready60 New eq_refl Origin(Pairs hp ix item H Name Named Ready Ready60)).
- unfold Y8;rewrite(Words tx 72 _(or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qcii.

Module QbjH.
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
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qa1S QKs Qvd.
Import alignment.
Import Qa6P QbOl Qau.
Import Qvv Qbeu QbOm.
Import QWn Qb9X Qcb QbW QYY QbXK Qix QyA Q6F QbC1 Qfn Q9f.
Import QaBV Qb9Y QDZ.
Import QaFC QK0 Qzi QaHu QaLM QMP Qxh QbA Qcii.
Theorem YjbF input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yq2 false)s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->Yay s h r ->Yj s bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
(forall h r,Yo s h ->Yay s h r ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) ->forall b len,YV r b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
YLt s dir buf ->YrR s bs ->evaluate(Yq2 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yq0 s t /\YLt t dir buf /\YrR t bs /\Y8(memory t)tx 40=Y8(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yje s bs tx msg owns X ->Yje t bs tx msg owns Y) /\YAy t bs Y /\YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
destruct(Yamc false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhJ g aw addr)by(change(YhJ(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaD=Some(ValWord nib));now rewrite En).
assert(SgT:=YHG s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yo g h ->Yay g h r ->Yj g bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(Yay(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yv r))in S;now rewrite En in S]. }
destruct(YeAT input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(YaCz s g dir buf En Span)(YKc s g bs En InitialSep)Read ltac:(lia))as(OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).
assert(IndexA:forall h r,Yo a h ->FLOOKUP(globals a)(Yae false)=Some(ValWord(Yv r)) ->Yay a h r ->forall b len,YV r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(YBD s g a(YFa s g En)(YBD g m a Origin(YFa m a After))h r P0 R0 N0)as(h0 & H0 & Ready0 & Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YF)with 2701132496 in L;unfold sourceBase;lia).
pose proof(YbsY input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P(Yd7 g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (Ynm s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(YHG m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(YKc m a bs After SepM)as SepA.
destruct(YhtZ start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA RegA(Ynm m a msg After Sep)(YaCz m a dir buf After SpanM)(proj1 SepA)Alloc)as(DoneI & OriginS & SpanZ & PairZ & WZ).
destruct(YcGq start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (Ynm m a msg After Sep)Alloc)as(Done & top & ix & Ptr & IxR & NewCover & IxName).
assert(SepZ:YrR z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(Yach z bs tx msg fence first owns(proj1 DoneI))as(tab & Cell).
change(Yv r=theWord(Yj z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(YbTd start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0 & H0 & Ready0 & B0).
destruct(OriginS h st P0 N0 Rs)as(h1 & H1 & St & SR).
unfold Yo in H0,H1;rewrite H0 in H1;injection H1 as <-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(Yv r=theWord(Yj a bs 72));now rewrite B0. }
split;[exact(YDH s g _(YB5 s g En) (YDH g m _ OriginM(YDH m a _(YB5 m a After) (YDH a z _ OriginS(YB5 z t Exit)))))|].
split;[exact(YaCz z t dir buf Exit SpanZ)|split;[exact(YKc z t bs Exit SepZ)|split]].
{ change(Y8(memory(Yl t))tx 40=Y8(memory(Yl s))tx 40);rewrite Exit,<-En;change(Y8(memory z)tx 40=Y8(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>Y8(memory z)tx 40)After). }
exists(Ygy a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(YQF m a bs tx msg owns Y After(Track(YQF s g bs tx msg owns X En Cs)))as Ca.
pose proof(Yd64 start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yq8 m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yd7 m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (Ynm m a msg After Sep)Alloc Y Ca)as Cz.
apply(YQF z t bs tx msg owns _ Exit).
exact(YeHl z bs tx msg owns Y(Ygy a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(YHG z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(Yazw z t bs _ Exit);intros hp r H R[Field|Name]b0 len Piece.
- destruct(YbTd start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yq8 m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yd7 m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))Alloc hp r H R Field)as(h0 & P0 & R0 & Field0).
left;exact(YaTx m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(Ya6 z hp top r ix(YaO z hp r R)(YaO z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
End QbjH.

Module QXp.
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
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qa1S QKs Qvd.
Import alignment.
Import Qa6P QbOl Qau.
Import Qvv Qbeu QbOm.
Import QWn Qb9X Qcb QbW QYY QbXK Qix QyA Q6F QbC1 Qfn Q9f.
Import QaBV Qb9Y QDZ.
Import QaFC QK0 Qzi QaHu QaLM QMP Qxh QbA Qcii.
Import Qk2 QbjH Qi4 Qcm QbO Qcu Qax QfC Qf1 Qip Qmy QfN QfW Qaun Qeb.

 
Lemma YGK {F}(s t:state 64 F)hp r:Yl t=Yl s ->Ybb s hp r ->Ybb t hp r.
Proof.
intros E(L & W & Wide & Content).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs(Yl s));now rewrite E).
assert(Be:be t=be s)by(change(be(Yl t)=be(Yl s));now rewrite E).
assert(Mem:memory t=memory s)by(change(memory(Yl t)=memory(Yl s));now rewrite E).
split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.

Theorem YhuS input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yq2 false)s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->Yay s h r ->Yj s bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
(forall h r,Yo s h ->Yay s h r ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) ->forall b len,YV r b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
YLt s dir buf ->YrR s bs ->(forall h b len,Yo s h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) ->
(forall b len,K b len ->YS b len buf 64) ->
(forall h r,Yo s h ->Ybb s h r ->Yj s bs 72=Word(Yv r) ->Yat K r) ->
(forall h r,Yo s h ->Yay s h r ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) ->Yat(YtV K buf)r) ->
evaluate(Yq2 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yb0 K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
destruct(Yamc false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhJ g aw addr)by(change(YhJ(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaD=Some(ValWord nib));now rewrite En).
assert(SgT:=YHG s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yo g h ->Yay g h r ->Yj g bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(Yay(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yv r))in S;now rewrite En in S]. }
destruct(YeAT input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(YaCz s g dir buf En Span)(YKc s g bs En InitialSep)Read ltac:(lia))as(OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).

pose proof(proj1 Init)as(hs & os & fs & ws & Hs & Als & Ms & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & Wl & Gr & ND & OB).
destruct(Ybg s bs _ _ YaC Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:Yj s bs 72=Word(Yv q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:Yo g hs)by(change(Yo(Yl g)hs);rewrite En;exact Hs).
assert(Cg:code g=Yi)by(change(code(Yl g)=Yi);rewrite En;exact C).
destruct(Yhk(YP9 false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm & Hm & HmB).
assert(KeepM:Yb0 K s m).
{ destruct(YoL block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2 & fin2 & before & last2 & rv2 & Mk & Entry2 & In2 & Exec2 & Next2 & _ & Visit2 & RunW & Exit2)].
- intros b len c Kb Cc;change(memory(Yl m)c=memory s c);rewrite Fm;change(memory(Yl g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=Yi)by(change(code(Yl en2)=Yi);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(Yl g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:Yaj en2 bs 72(Yv q))by(change(Yaj(Yl en2)bs 72(Yv q));rewrite Entry2;change(Yaj(Yl g)bs 72(Yv q));rewrite En;exact Slot72).
destruct(Yoj en2 fin2 bs(Yv q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3 & fin3 & v3 & key3 & Entry3 & Exit3 & _ & T3 & K3 & V3 & Body3).
assert(R3:Ybb en3 hs q)by(exact(YGK en2 en3 hs q Entry3(YGK g en2 hs q Entry2(YGK s g hs q En Rq)))).
assert(H3:Yo en3 hs)by(change(Yo(Yl en3)hs);rewrite Entry3;change(Yo(Yl en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(Yl en3));rewrite Entry3;change(mapped(Yl en2));rewrite Entry2;change(mapped(Yl g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->YA b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _).
exact(YjU en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(YeZ K q)Kq b len Kb)Cc). }
assert(He2:Yo en2 hs)by(change(Yo(Yl en2)hs);rewrite Entry2;exact Hg).
destruct(Yhk(Yh guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb & Hf2 & HbB).
assert(Hb:Yo before hb)by(change(Yo(Yl before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=Yi)by(exact(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Full(Yn _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached QG.entry_call start after_block_read before)by(exact(Yn _ _ _ _ _ _ Full(Yn _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out before _ D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ G Visit2))),<-(YkW input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaN _ _ _ _ Visit2)as TimeW;change(evaluate(YP9 false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->YA b len c ->memory last2 c=memory before c).
{ intros b len c Kb(C1 & C2);destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & B4).
assert(Lo1:w2n nib+64<=w2n c /\w2n YF<=w2n c)by(unfold lo in B4;lia).
apply(YjH before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(Yl m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(Yl before)c=memory s c);rewrite Next2;change(memory(Yl fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(Yl en3)c=memory s c);rewrite Entry3;change(memory(Yl en2)c=memory s c);rewrite Entry2;change(memory(Yl g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM & hp2 & parts & records & zones & old & fresh & ai & Ptr & Dir & B & T & G2 & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & _).
assert(hp2=hm)by(unfold Yo in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' & _ & _ & _ & Hm' & AlM & _).
assert(hm'=hm)by(unfold Yo in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:YKt s m)by(exact(YBD s g m(YFa s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0 & H0 & R0 & N0).
assert(h0=hs)by(unfold Yo in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:Yo a hm)by(change(Yo(Yl a)hm);rewrite After;exact Hm).
assert(RA:Yay a hm ai)by(change(Yay(Yl a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(Yae false)=Some(ValWord(Yv ai)))by(change(FLOOKUP(globals(Yl a))(Yae false)=Some(ValWord(Yv ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n YF)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,YtV K buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hm).
{ intros b len[Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _);lia|unfold lo in L;change(w2n YF)with 2701132496 in L;lia]. }
destruct(Yac8 start a z hm ai buf ret K M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top & arrays & _ & _ & _ & _ & _ & _ & KeepZ).
intros b len c Kb Cc.
change(memory(Yl t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold YS in Sa;lia].
change(memory(Yl a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
End QXp.

Module Qaei.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import words.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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

Import QJ Qao QU QyX Qae Qat Qa0 Qik Qdl QbD QjK Qd9 Qro QdP Qcw Qkp.

Import QbY QnW Qff Qee Qan.
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ.
Import QCQ Qac.
Import Qb5 Qbn.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qar Qad QdL Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qaz Qb7 QeC Qan.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx QlC QhW Qd2 QjG Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import QaO Qjo QzM QkQ QLj Qaa Qaf QaI QaL QbI.
Import QbM QiI QdJ Qc4 QlH QdU.
Import QaA QY QT QU Qck QZ QaD Qge QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.
Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.

Import QIq Qix.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).

 



 
Theorem YfhO {F}(s t:state 64 F)(X:word 64->N->Prop)child r hp a ret bs pl rows n bo arr tx log buf cell dir floor packet(endp:word 64)msg fence first owns:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yv r) ->
Ya s(strlit "addr")a ->YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yas r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yat(fun b len=>b=a /\len=24)r ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yv r) ->
Ywj s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X ->YbA s msg ->
Yje s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s hp ix ->forall b n0,YV ix b n0 ->X b n0) ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
exists z:state 64 F,mapped z /\Yx t=Yx z /\memaddrs t=memaddrs z /\be t=be z /\
(Ywj z bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X /\YbA z msg) /\
(forall b len a0,owns b len ->YA b len a0 ->memory z a0=memory s a0) /\
(exists h0 top target arrays,Yo s h0 /\Ybb s h0 target /\Yo z top /\Yv target=Yv r /\
YaM z top(Ydt target arrays) /\(Ydt target arrays=target \/w2n h0<=w2n(array_keys arrays))).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run S152 Scan Ix Cov IxCov Bo To Fo.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaB _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(Ydi s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(Ydi s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(Ydi s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as <-.
assert(Etr:tab=Yv r).
{ pose proof(YbJr s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaM e2 hp r)by exact(Yhs s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yo e2 hp)by exact H.
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
assert(Strong:forall h target,Yo e2 h ->Ybb e2 h target ->Yv target=Yv r ->
YaM e2 h target /\Yoi(Yv target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))
(array_order(table_arrays_at target))(YcT(table_arrays_at target))(table_stride target)a(Yas target)).
{ intros h target Hh Rt0 Ad.
assert(Eh:h=hp)by(unfold Yo in Hh,H2;rewrite H2 in Hh;injection Hh as ->;reflexivity);subst h.
assert(Et:target=r)by exact(eq_sym(Ya6 e2 hp hp r target(proj1 Tr2)Rt0(eq_sym Ad)));subst target.
split;[exact Tr2|exact(YazE hp r a 3 Aa ltac:(cbn;lia)ltac:(cbn;lia)Ap)]. }
destruct(Yyt s e2 bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns M eq_refl eq_refl eq_refl eq_refl Fo
(conj(Yd7 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns _ Scan)Ix))as(_ & Ix2).
pose proof(Ycyu s e2 bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first hp hp owns X M Scan H H2 Al(conj(N.le_refl _)Lim)Cov IxCov
(fun k _=>eq_refl)eq_refl eq_refl(fun b0 n0 a0 _ _=>eq_refl))as Scan2.
destruct(YkEX e2 z X bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first(Yv r)a vw v owns
Scan2 Ix2 Bo To Fo S152 Strong Me2 Ht Hk Hv Body)as(ScIx & Frame & Moved).
exists z;split;[exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M))(eq_trans Dz(proj2 M)))|].
split;[unfold Yx;rewrite Mt,Gt;reflexivity|split;[exact(eq_trans Dmt(eq_sym Dz))|split;[exact(eq_trans Bmt(eq_sym Bz))|]]].
split;[exact ScIx|split;[exact Frame|]].
destruct Moved as(h0 & top & target & arrays & Hh0 & Rd0 & Ht0 & At0 & Tt0 & Or0).
exists h0,top,target,arrays;split;[exact Hh0|split;[exact(YGK e2 s h0 target eq_refl Rd0)|split;[exact Ht0|split;[exact At0|split;[exact Tt0|exact Or0]]]]].
Qed.
End Qaei.

Module QaiX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import words.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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

Import QJ Qao QU QyX Qae Qat Qa0 Qik Qdl QbD QjK Qd9 Qro QdP Qcw Qkp.

Import QbY QnW Qff Qee Qan.
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ.
Import QCQ Qac.
Import Qb5 Qbn.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qar Qad QdL Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qaz Qb7 QeC Qan.
Import QbX Qas QeU QhA QlC QhW QjG Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj Qaa Qaf.
Import QbM QiI QdJ QlH QdU.
Import QaA QT Qck QaD Qge QQ Qab QfY Qac Qie QN.

Import Qjj.
Import QAh QMW QgC Qxe.
Import Qk2.
Import QbC.



Import QmF.
Import QakE Q8q QacD Qes QyA Qc4 QaG Qbf QaO QaR QbI QaT Qa9 Qbm QbW Qad QaL Qaq Qe0 QaI Qd0 QY QU Qae Qx1 QmA QAQ.
Import Q4N QqU Qem QjO Qd2 Qcb Qbn QDZ QdL.
Import QOr QcV Qcq Qbb QdR.
Import Qak QPS QZ Qbx.
Import Qix Qfn QaiC.
Import Qagx QaoE Qalv Q3N QXd Qajs Qzv QadC QDi Qao Qa3 QLQ Qtl QaV Qa2 QpO QkX Qiz Qbw QbT Qaoe QG Qah ProtectedGlobal Qbt Qam Qh3 Qiu QYV QcD QJ Qa4 Qat Qar Qaio.
Import Qaei QTr QIq.
Open Scope N_scope.

 
Lemma YbM8 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):
Ywj s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->
Ywj s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.

Import Qcq Qbb QbW Qbf QPS.
 
Lemma YbJE {F}(s z:state 64 F)(bs tx msg fence first:word 64)(owns X:word 64->N->Prop)(hp:word 64)old fresh warm target moved(top:word 64):
Yo s hp ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->Yje s bs tx msg owns X ->
w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first<=w2n hp ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len a,owns b len ->YA b len a ->memory z a=memory s a) ->
List.In target((old++fresh)++warm) ->Yo z top ->Ybb z top moved ->Yv moved=Yv target ->
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yat(fun c k=>c=base /\k=bytes)target ->
YA base bytes cell ->memory z cell=memory s cell) ->
Yje z bs tx msg owns(fun b len=>X b len \/YV moved b len).
Proof.
intros Hp B T W G Cover Bsh Txh FM MF Fh Ob Ot Of Frame It Ht Rm Am Keep.
pose proof(w2n_lt hp)as HL.
apply(YdE6 s z bs tx msg owns hp old fresh warm X _ Hp B T W G Cover(fun b len P=>or_introl P)).
- intros spec I.
assert(Off:record_offset spec+8<=80)by(apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]).
unfold Yj;apply(Frame bs 80 _ Ob);unfold YA;rewrite Yq by lia;lia.
- intros spec I.
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity ||(vm_compute;discriminate)).
unfold Yj;apply(Frame tx 72 _ Ot);unfold YA;rewrite Yq by lia;lia.
- intros spec[<-|[<-|[]]];unfold Yj;apply(Frame fence(w2n first-w2n fence)_ Of);unfold YA;
change(record_offset _)with 152 || change(record_offset _)with 160;rewrite Yq by lia;lia.
- intros r q top' Ir Ht' Rq Aq.
destruct(classic(Yv r=Yv target))as[E|NE].
+ right;assert(Eq:q=moved).
{ unfold Yo in Ht,Ht';rewrite Ht in Ht';injection Ht' as <-.
exact(Ya6 z top top q moved Rq Rm(eq_trans Aq(eq_trans E(eq_sym Am)))). }
subst q;intros b len S;right;exact S.
+ left;destruct(proj1 G r Ir)as((Base & Wd & Wide & Rep) & _).
apply(YE0 s z hp top' r q(conj Base(conj Wd(conj Wide Rep)))Rq Aq).
intros a C;destruct(Ycu s hp _ _ _ _ Rep Base Wide(Yv r)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
apply(Keep(Yv r)88 a H88 ltac:(lia)Hh);[|exact C].
intros b' n' c k(-> & ->)Sg.
exact(proj2 G target r It Ir(fun E=>NE(eq_sym E))(Yv r)88 c k(or_introl(conj eq_refl eq_refl))Sg).
Qed.

Import Qcb.
 
Lemma YbDj {F}(s z:state 64 F)(hp top:word 64)ix0 moved(X:word 64->N->Prop):
Yo s hp ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix0)) ->Yay s hp ix0 ->
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s hp ix ->forall b n,YV ix b n ->X b n) ->
FLOOKUP(globals z)(Yae false)=FLOOKUP(globals s)(Yae false) ->
YPU s z(Yv ix0) ->Yo z top ->
forall ix,FLOOKUP(globals z)(Yae false)=Some(ValWord(Yv ix)) ->Yay z top ix ->
forall b n,YV ix b n ->X b n \/YV moved b n.
Proof.
intros H G0 R0 IxCov Gz Hd Ht ix Gix Rix b n Sg.
rewrite Gz,G0 in Gix;injection Gix as Ea.
assert(E:ix=ix0)by exact(YE0 s z hp top ix0 ix(YaO s hp ix0 R0)(YaO z top ix Rix)(eq_sym Ea)Hd).
subst ix;left;exact(IxCov ix0 G0 R0 b n Sg).
Qed.

Import QcV Qar.
 
End QaiX.

Module QaGb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi QgM Qcd QbI QaV Qm7 QVI Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qmy QhU QaG QmD Qag Qac QlG QN QJ Qk2 Qe0 Qaf.
Import Qtl Qadn Qat7.
Import alist.
Definition YdOm {F}(en:state 64 F)written second:=
forall hp a b,Yo en hp ->YdC en hp(Yr7 Yl3 written)
[auth_row written a;auth_row second b] ->
exists dest,Ya en(strlit "t")(Yv dest) /\ Ybb en hp dest /\
forall row,List.In row[auth_row written a;auth_row second b] ->Yat(YV row)dest.

Theorem Yg5c {F}(s t:state 64 F)xs body ls rt out written second hp a b:
mapped s ->w2n written<=w2n second ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YdC s hp(Yr7 Yl3 written)[auth_row written a;auth_row second b] ->
QJ.entry_call s(strlit "htab_set")xs body ls rt ->
YdOm(set_locals ls(dec_clock s))written second ->
evaluate(body,set_locals ls(dec_clock s))=(out,t) ->Yaf out ->
exists top,Yo t top /\aligned 3 top /\w2n top<=w2n Yy /\
YdC t top(Yr7 Yl3 written)[auth_row written a;auth_row second b].
Proof.
intros M Order H A Cap Group Enter Layout Run Good.
pose proof Enter as(vs & Av & _).
destruct warm_address_facts as(_ & Fn).
destruct(Qadn.entry3 s _ _ _ _ _ _ vs body ls rt(proj1 M)Fn Av Enter)as(tab & key & val & -> & -> & Loc).
set(e:=set_locals ls(dec_clock s))in *.
destruct(Yayr e t out(proj1 M)Run Good)as(rv & ->).
assert(Gr:YdC e hp(Yr7 Yl3 written)[auth_row written a;auth_row second b]).
{ apply(YwA s e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(Layout hp a b H Gr)as(dest & T & Ready & Peers).
assert(K:Ya e(strlit "key")key)by(unfold e,Ya;rewrite Loc;reflexivity).
assert(V:Ya e(strlit "value")val)by(unfold e,Ya;rewrite Loc;reflexivity).
destruct(YF6(w2n hp)e t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top & Pt & Size).
destruct(YYJ e t _ M(ex_intro _ hp(conj H A))Run Logic.I)as(h & P & Al);rewrite Pt in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Size)|]]].
apply(YwA e t hp top _ _ Gr(proj1 Size)D B).
intros row base n cell I Seg Inside;destruct(proj1(proj1 Gr row I))as(Base & Width & Wide & Contents).
destruct(YgU e hp _ _ _ _ Contents Base Wide base n Seg)as(L & Len & Hi).
assert(Apart:Yat(fun c k=>c=base /\k=n)dest)by(intros c k x m(-> & ->)Part;exact(Peers row I _ _ _ _ Seg Part)).
exact(YjU e t hp dest key val rv Ready H Cap M T K V Run base n cell L Len Hi
(proj1(YeZ _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.

Theorem Ykme {F}(s t:state 64 F)xs body ls rt out written second:
mapped s ->w2n written<=w2n second ->Yh0 s written second ->
QJ.entry_call s(strlit "htab_set")xs body ls rt ->
YdOm(set_locals ls(dec_clock s))written second ->
evaluate(body,set_locals ls(dec_clock s))=(out,t) ->Yaf out ->Yh0 t written second.
Proof.
intros M Order(hp & a & b & H & A & Cap & Gr)Ent Layout E Good.
destruct(Yg5c s t xs body ls rt out written second hp a b M Order H A Cap Gr Ent Layout E Good)
as(top & Pt & Al & Size & Rows);exists top,a,b;auto.
Qed.
End QaGb.

Module QaDz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV QVI Qwt Qcu QaS.
Definition account_query f:=existsb(fun k=>bool_decide(f=strlit k))["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition YeUV f:=bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "get_code") ||
bool_decide(f=strlit "ws_get_account_optional").
Definition YblV f:=arithmetic_reader 8 f ||bool_decide(f=strlit "acct_empty")||YeUV f.
Fixpoint query_check(depth:nat)f:bool:=match depth with
|O=>YblV f
|S d=>YblV f ||YeM Yk6(query_check d)(bodyof f)
end.
Example YeUX:forallb(query_check 5)(map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"])=true.
Proof. vm_compute;reflexivity. Qed.

Definition Ya7D {F} root(en:state 64 F)written second:=
(forall u,reached root en(Yh guestFn_htab_set)u ->YdOm u written second) /\
(forall u hp a b,reached root en(Yh guestFn_get_code)u ->Yo u hp ->
YdC u hp(Yr7 Yl3 written)[auth_row written a;auth_row second b] ->
YbWm u written second a b) /\
(forall u t hp cell out,reached root en Yu9 u ->Yh0 u written second ->Yo u hp ->
w2n written<=w2n cell ->w2n cell+8<=w2n hp ->evaluate(Yu9,u)=(out,t) ->Yaf out ->memory t cell=memory u cell).

Lemma YfmV:bodyof(strlit "acct_empty")=Yh guestFn_acct_empty.
Proof. vm_compute;reflexivity. Qed.
Lemma Yf8v:bodyof(strlit "htab_set")=Yh guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Lemma YcRT:bodyof(strlit "get_code")=Yh guestFn_get_code.
Proof. vm_compute;reflexivity. Qed.
Lemma YhsC:bodyof(strlit "ws_get_account_optional")=Yh guestFn_ws_get_account_optional.
Proof. vm_compute;reflexivity. Qed.
Lemma YklX {F}(e t:state 64 F)written second r:
mapped e ->w2n written<=w2n second ->Yh0 e written second ->
evaluate(Yh guestFn_acct_empty,e)=(r,t) ->Yaf r ->Yh0 t written second.
Proof.
intros Me Order Pe Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pe as(hp & a & d & H & A & Cap & _);
destruct(Y3g(w2n hp)e t _ Me(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top & Pt & Size);
destruct(Y3f e t _ Me(ex_intro _ hp(conj H A))Run Logic.I)as(h & Ph & Al);rewrite Pt in Ph;injection Ph as <-;
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Bt & _);
exact(Yvn e t written second hp top Pe H Pt Al Size Dom Bt
(fun a _ Hi=>YXs e t hp rv Me H Cap Run a ltac:(lia))Order).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YamM(strlit "EvmErr")err(Yh guestFn_acct_empty,e)t Run)as(label & ex & v & At & -> & _).
pose proof(YaT Y4a Yos dispatch_nonfee_closed(Yh guestFn_acct_empty)e(Raise(strlit "EvmErr")ex)v(proj1 Me)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
Lemma Ykl0 {F}(e t:state 64 F)written second r:
mapped e ->w2n written<=w2n second ->Yh0 e written second ->
(forall hp a d,Yo e hp ->YdC e hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
YbWm e written second a d) ->
evaluate(Yh guestFn_get_code,e)=(r,t) ->Yaf r ->Yh0 t written second.
Proof.
intros Me Order Pe Codes Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pe as(hp & a & d & H & A & Cap & Gr).
exact(YfE5 e t hp written second a d rv Me Order H A Cap Gr(Codes hp a d H Gr)Run).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YamM(strlit "EvmErr")err(Yh guestFn_get_code,e)t Run)as(label & ex & v & At & -> & _).
pose proof(YaT Y4a Yos dispatch_nonfee_closed(Yh guestFn_get_code)e(Raise(strlit "EvmErr")ex)v(proj1 Me)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
End QaDz.

Module QaAT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi QgM Qcd QbI QaV Qm7 QVI Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qmy QhU QaG QmD Qag Qac QlG QN QJ Qk2 Qe0 Qaf.
Import Qtl Qadn Qat7.
Import alist.

Import QaGb QaDz Qh3 Qch Qjb QfT QcT Qbnk Qbzq QaR QaT Qa9 Qbb QaI QaA Qaqq QaO QU Qcr Qao.
Definition YbMU:=[block_reads;QfT.Ysz;transaction_code].
Definition Ydv4(p:prog 64):=match p with
|Call _ f args |DecCall _ _ f args _=>YJk f &&negb(existsb(fun k=>Y8b k args)YbMU)
|_=>false end.
Definition Ycw1:=map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition YklY:=Eval vm_compute in grow_preparation 14 Ycw1.
Definition YdOk f:=existsb(fun k=>bool_decide(f=k))YklY.
Definition YdOl f:=
excludes_site Ydv4 YdOk(bodyof f) &&
excludes_site(YhI YF5(fun _=>false))(fun _=>true)(bodyof f) &&
negb(YF5(bodyof f)).
Example query_origin_quote:
forallb(YaE Ydv4 YdOk)(functions guestAst)=true /\ forallb YdOl Ycw1=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Ykmd {F} f(en v:state 64 F):
account_query f=true ->code en=Yi ->reached(bodyof f)en(Yh guestFn_htab_set)v ->
exists field holder tab key,List.In field YbMU /\YDl v field holder tab key.
Proof.
intros Q C At;unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
assert(In:List.In(strlit k)Ycw1)by(now apply in_map).
pose proof(proj1(forallb_forall _ _)(proj2 query_origin_quote)_ In)as Checks.
unfold YdOl in Checks;repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as((Exclude & NoParents) & Off).
apply Bool.negb_true_iff in Off.
destruct setter_incoming_checked as(Decl & Parents).
destruct(Ygb YF5(fun _=>false)YJk Decl Parents(bodyof(strlit k))en v(Yh guestFn_htab_set)
C NoParents Off At eq_refl)as(site & x & V & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaT _ _(proj1 query_origin_quote)_ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>Y8b d args)YbMU=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
change(negb(existsb(fun d=>Y8b d args)YbMU)=false)in Good;now apply Bool.negb_false_iff in Good. }
apply existsb_exists in M as(field & I & Arg);rewrite(YaPn _ _ Arg)in Enter.
destruct(YA0 x field _ ls rt(YN _ _ C _ _ V)Enter)as(_ & h & tab & key & Fields & _).
exists field,h,tab,key;auto.
Qed.

Definition YbMV {F}(en:state 64 F)written second:=
forall hp a d,Yo en hp ->YdC en hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
exists bs tx msg fence first owns,YZ en bs tx msg fence first owns /\
forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,
YV row c k ->exists b n,owns b n /\w2n b<=w2n c /\w2n c+k<=w2n b+n.
Theorem YkD9 {F} f(en v:state 64 F)written second:
account_query f=true ->code en=Yi ->reached(bodyof f)en(Yh guestFn_htab_set)v ->
YbMV v written second ->YdOm v written second.
Proof.
intros Q C At Reg hp a d Heap Group.
destruct(Reg hp a d Heap Group)as(bs & tx & msg & fence & first & owns & Tables & Cover).
destruct(Ykmd f en v Q C At)as(field & holder & tab & key & Member & Fields).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Slot:YbO3 v bs tx msg tab /\Ya v(strlit "t")tab).
{ destruct Member as[<-|[<-|[<-|[]]]];destruct Fields as(G & Dom & Slot & T & _);split;try exact T.
- rewrite Bs in G;injection G as <-;exists bs,(block_rows++[YaC]),YaC;
split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as <-;exists tx,tx_rows,(Build_record_table 8 20 24 32);
split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as <-;exists tx,tx_rows,(Build_record_table 40 52 56 8);
split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]]. }
destruct Slot as(Slot & T).
destruct(YchJ v bs tx msg fence first owns tab Tables Slot)as(h0 & dest & H & _ & Addr & Ready & Away).
unfold Yo in H,Heap;rewrite Heap in H;injection H as <-.
exists dest;split;[now rewrite Addr|split;[exact Ready|]].
intros row I c k x len Seg Part;destruct(Cover row I c k Seg)as(b & n & O & Low & High).
destruct(Away b n x len O Part);[left|right];lia.
Qed.
End QaAT.

Module Qacp.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import QU Qab Qaa Qaf QN.
Import finite_map.
Import QaG Qbf Qac Qaq QdL QDZ QaR Qi4 Qar Qbm Qcb QbW Qbn QaO Qbb Qad QY QaI QbM QaA5 QJ QQ QG Qvd Qae Qa4 QaL.
Open Scope N_scope.

Import Qb2T QKu QaAT Qzv Q6t QDi Qiu Qa4 QdL Qa9 QIq Qix QagN.

 
Lemma YkXy {F}(s:state 64 F)hp bs tx msg fence first region X peers:
YZ s bs tx msg fence first region ->Yje s bs tx msg region X ->
Yo s hp ->(forall peer,List.In peer peers ->Yay s hp peer /\Yat X peer) ->
YZ s bs tx msg fence first(Ymx region peers).
Proof.
intros(h & os & fs & ws & Ptr & A & Cap & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Fresh & Warm & Gr & ND & Bounds)
Cover H Peers.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;pose proof(proj1 Gr row I)as(R & Old).
split;[exact R|];intros c k b n[O|(peer & J & Seg)]Part;[exact(Old c k b n O Part)|].
destruct(Peers peer J)as((Low & _ & Wide & Live) & Away).
destruct R as(L & _ & Stride & Values).
destruct(Ycu s hp _ _ _ _ Values L Stride b n Part)as(_ & Mn & Fit).
destruct(YgU s hp _ _ _ _ Live Low Wide c k Seg)as(_ & Mk & _).
assert(Sep:YS b n c k).
{ apply(Yg3c b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Away p len c k O Seg)].
intros a Cell;eapply(Cover hp os fs ws H Block Fresh Warm Gr);right;right;right;exists row,b,n;auto. }
destruct Sep;unfold YS;auto.
- intros b n[O|(peer & J & Seg)];[exact(Bounds b n O)|].
destruct(proj1(Peers peer J))as(L & _ & W & Contents).
exact(YgU s hp _ _ _ _ Contents L W b n Seg).
Qed.

Theorem YaB8 {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->
forall hp a d,Yo s hp ->YdC s hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
YZ s bs tx msg fence first(Ymx owns[auth_row written a;auth_row second d]).
Proof.
intros(h & a0 & d0 & X & H & A & Cap & Group & Bounds & Below & Cover & Scan & _)hp a d Ptr Pair.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Same:forall p q,Yay s hp p ->Yay s hp q ->Yv p=Yv q ->p=q).
{ intros p q P Q;exact(Ya6 s hp hp p q(YaO _ _ _ P)(YaO _ _ _ Q)). }
pose proof(Same _ _(proj1(proj1 Group _(or_introl eq_refl))) (proj1(proj1 Pair _(or_introl eq_refl)))eq_refl)as E.
pose proof(Same _ _(proj1(proj1 Group _(or_intror(or_introl eq_refl)))) (proj1(proj1 Pair _(or_intror(or_introl eq_refl))))eq_refl)as D.
rewrite E,D in Group.
apply(YkXy s hp bs tx msg fence first owns X _(proj1 Scan)Cover Ptr).
intros peer I;destruct(proj1 Group peer I)as(R & Apart);split;[exact R|].
intros c k b len O Seg;exact(Apart c k b len(or_introl O)Seg).
Qed.

Lemma YjqK {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->
YbMV s written second.
Proof.
intros Layout hp a d Ptr Pair;exists bs,tx,msg,fence,first,(Ymx owns[auth_row written a;auth_row second d]);split.
- exact(YaB8 s written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- intros peer I c k Seg;exists c,k;split;[right;exists peer;auto|lia].
Qed.

Lemma YkXA {F}(s:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)buf size len:
YZ s bs tx msg fence first owns ->owns buf size ->24<=len<=size ->
YZ s bs tx msg fence first(fun b n=>owns b n \/(b=buf /\n=len)).
Proof.
intros(h & os & fs & ws & Ptr & A & Cap & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Fresh & Warm & Gr & ND & Bounds)Own Fit.
exists h,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;destruct(proj1 Gr row I)as(R & Away);split;[exact R|].
intros b n c k[O|(-> & ->)]Seg;[exact(Away b n c k O Seg)|].
specialize(Away buf size c k Own Seg);unfold YS in *;lia.
- intros b n[O|(-> & ->)];[exact(Bounds b n O)|specialize(Bounds buf size Own);lia].
Qed.
End Qacp.

Module Qbly.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbzq Qbey QbSS QamL Qaog QrW QaWR Qc5 Ql1 SiteEm Qa3 Qcr QJ Qao Qaf QG QQ QT QN Qab QlZ QdP.
Open Scope N_scope.
Local Opaque evaluate.

Import Qbt3 Qb9U Qbdd Qbnb Qch Qax Qam Qiw Qaa.

Import Qak.
Import Qd9 Qaty Qb28 QsS QaR QasU QlG Qab Qad.
Definition account_mark(p:prog 64):=match p with
|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>
bool_decide(f=strlit "htab_set")&&((bool_decide(g=strlit "bs")&&bool_decide(off=n2w 72))||
(bool_decide(g=strlit "ts")&&bool_decide(off=n2w 8)))
|_=>false end.
Definition Yauq:=map strlit["record_pre_state_read";"get_account_optional";"get_pre_state_account_optional"].
Definition Ygha(p:prog 64):=match p with
|Seq(Call(Some(_,None))_ _)tail=>forallb(fun x=>negb(account_mark x))(subs tail)
|_=>false end.
Example account_mark_owners:
forallb(fun p=>negb(account_mark p))(subs Ycy)=true /\
forallb(fun g=>existsb(fun k=>bool_decide(g=k))Yauq ||
forallb(fun p=>negb(account_mark p))(subs(bodyof g)))YNw=true /\
forallb(fun g=>Ygha(bodyof g))Yauq=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yghb {F} p(e u:state 64 F)site:
Ygha p=true ->lreach p e site u ->account_mark site=true ->u=e.
Proof.
destruct p;try discriminate;destruct p1;try discriminate.
lazymatch goal with o:option _ |- _=>destruct o as[[dst catch]|];try discriminate;destruct catch;try discriminate end.
intros Check Path Hit;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & ->)|[First|(v & Run & Tail)]];[discriminate| |].
- exact(proj2(YGB _ _ _ _ _ _ First)).
- pose proof(proj1(forallb_forall _ _)Check _(lreach_sub _ _ _ _ Tail))as Bad.
change(negb(account_mark site)=true)in Bad;rewrite Hit in Bad;discriminate.
Qed.

Theorem YhuN {F}(en s:state 64 F)site:
code en=Yi ->reached Ycy en site s ->account_mark site=true ->
exists g,In g Yauq /\reached Ycy en(bodyof g)s.
Proof.
intros C Visit Mark;destruct account_mark_owners as(No & Class & Heads);destruct delegation_update_scope as(A & B & _).
pose(YaoY:=fun f I=>YqT f YNw(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>YqT f YNw(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YNI _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YNw).
{ destruct(YaDn Ycy en YNw C YaoY child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(YaoY g(YI6 _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YI6 _ _ _ _ Ip Here)). }
pose proof(YbQ _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YN _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply existsb_exists in K as(g' & Ig' & Eq);apply bool_decide_spec in Eq;subst g'.
pose proof(proj1(forallb_forall _ _)Heads g Ig')as Head;subst b.
pose proof(Yghb _ _ _ _ Head L Mark)as ->;exists g;auto.
+ subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End Qbly.

Module QbC2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbk QamL Q6t Qbly QaDz QrW QX5 QaU Qax Qaf QJ QN QT Qcr Qa3.

Definition Y9N(p:prog 64):=match p with
|Dec a _ _(Dec n _ _(Dec i _ _ _))=>bool_decide(a=strlit "auths") && bool_decide(n=strlit "n") && bool_decide(i=strlit "i")
|_=>false end.
Definition reader_entry(p:prog 64):=match p with
|Seq a _=>account_mark a
|DecCall x _ f[Var Local k;Var Global empty;Const _]_=>
bool_decide(x=strlit "eq") && bool_decide(f=strlit "memeq") && bool_decide(k=strlit "code_hash") && bool_decide(empty=strlit "empty_code_hash")
|_=>false end.
Definition YkdP:=Eval vm_compute in fwd_iter 24(map strlit["htab_new";"htab_set";"u256_is_zero"]).
Definition Ya7l f:=existsb(fun k=>bool_decide(f=k))YkdP.
Example reader_gate_checks:
forallb(cut_entry Y9N reader_entry Ya7l)(functions guestAst)=true /\
Ye0 Y9N reader_entry Ya7l Ycy=true /\
forallb(fun g=>negb(Ye0 Y9N reader_entry Ya7l(bodyof g)))Yauq=true /\
Ye0 Y9N reader_entry Ya7l(Yh guestFn_get_code)=false /\
forallb(YaE Y9N YaRC)(functions guestAst)=true /\
filter Y9N(subs Ycy)=[Yjc].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YfNy {F}(en s:state 64 F)body:
code en=Yi ->reached Ycy en body s ->
((exists g,In g Yauq /\body=bodyof g) \/ body=Yh guestFn_get_code) ->
exists gate,lreach Ycy en Yjc gate /\reached Yjc gate body s.
Proof.
intros C Visit Reader;destruct reader_gate_checks as(Closed & Init & Acct & Get & Lex & Unique).
assert(Bad:Ye0 Y9N reader_entry Ya7l body=false).
{ destruct Reader as[(g & I & ->)| ->];[|exact Get].
apply negb_true_iff;exact(proj1(forallb_forall _ _)Acct g I). }
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q & gate & On & Pre & Post).
pose proof(Yb3t Y9N en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter Y9N(subs Ycy))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]. }
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End QbC2.

Module Qb9Z.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qtr Q1r Qao QU QdP Qd9 Qbd Qab QWI Qag Qbe QJ Qaf QN QT Qa3 Qcr Qnf QLH Qdl Qam QdV Qr1 Qaa QQ Qbc Qad QaC Qat QbI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.

Lemma Ykua {F} mark allow target(u:state 64 F)p s:
@read_env F allow ->caller_path mark target u p s ->find_read_prefix allow mark p=Some target ->
code s=Yi ->Yx u=Yx s.
Proof.
intros Readers Path;induction Path;intros Found C;[reflexivity| | |];
cbn[find_read_prefix]in Found;rewrite H in Found;try discriminate Found.
- destruct(arithmetic_read_only allow a)eqn:Read in Found;[|discriminate Found].
rewrite(IHPath Found(eq_trans(evaluate_code_invariant _ _ _ _ H0)C)).
exact(Ydf _ Readers a Read _ _ _ C H0).
- destruct(allow f)eqn:Read in Found;[|discriminate Found].
assert(Cmid:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Found Cmid);destruct H0 as(vs & Args & Lookup & Tick);rewrite C in Lookup.
exact(Readers f Read _ _ _ _ Lookup(set_locals ls(dec_clock s))_ _ C H1).
Qed.

Local Abbreviation getcode:=(Yh guestFn_get_code).
Example code_mark_scope:
first_mark_before_call YdnF(strlit "htab_set")getcode=Some YciE /\
allcalls(strlit "htab_set")YIi=[].
Proof. vm_compute;split;reflexivity. Qed.

Theorem YeiB {F}(s u:state 64 F)q args buf:
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->
lreach getcode s q u ->YJ q(strlit "htab_set")args ->
q=YdR 40 "k" /\Ya u(strlit "k")buf /\globals u=globals s /\
memaddrs u=memaddrs s /\be u=be s /\YdA s u(w2n buf)52.
Proof.
intros M Buf Fit At Here.
destruct(YBI _ _ _ _ _ _ _ _(proj1 code_mark_scope)At Here)as(en & Path & Tail).
pose proof(Ykua _ _ _ _ _ _(YbP 8)Path(proj1 get_code_read_prefix)(proj1 M))as Data.
pose proof(YcV _ _ _ _(proj1 M)(YEt _ _ _ _ _ Path))as C.
rewrite(proj1 code_insert_suffix)in Tail.
destruct(Ynb _ _ _ _ _ _ _ _ Tail)as[(-> & _)|(b & ls & rt & val & z & En & E & Sh & Rest)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Hit|(mid & _ & Wrong)]];[contradiction| |].
2:{ pose proof(Yfo _ _ _ _ _ _ Wrong Here)as Bad;rewrite(proj2 code_mark_scope)in Bad;contradiction. }
apply YGB in Hit as(-> & ->).
destruct En as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->.
set(mk:=set_locals ls(dec_clock en))in *.
assert(Sk:FLOOKUP(globals mk)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite(f_equal snd Data:globals en=globals s);exact Buf).
pose proof(YPT mk z buf val C Sk Fit E)as ->.
destruct(Yjn mk z buf _ C Sk Fit E)as(G & W).
split;[reflexivity|split;[apply YaS|split]].
- change(globals z=globals s);rewrite G;exact(f_equal snd Data).
- split;[exact(eq_trans(proj2(path_mapped _ _ _ _ M(Yac _ _ _ _ At)))(eq_sym(proj2 M)))|split].
+ exact(Qr1.reached_byte_order _ _ _ _(Yac _ _ _ _ At)).
+ intros a Away;change(memory z a=memory s a);rewrite(W a Away);change(memory en a=memory s a);now rewrite(f_equal fst Data:memory en=memory s).
Qed.
End Qb9Z.

Module Qbcb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qs2 Qb4 Qba Qbk Qez QaU Qc8 Qah QG Qaf QJ QQ QT QN Qaa Qao Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate.

Example destroy_requires_initialization:
Ye0 Yd6 ProofBatch0086.Qs2.YZE
ProofBatch0086.Qs2.YaiN(Yh guestFn_destroy_storage)=false.
Proof. vm_compute;reflexivity. Qed.

Theorem YgaB input ctxt s0 k en bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_destroy_storage)en ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
forall p u,reached(Yh guestFn_destroy_storage)en p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)).
Proof.
intros D start Root G p u Within.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)
as(q & st & Q & At & Path).
pose proof(Yc9 Yd6 _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(YN _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Path)),BG in G;injection G as <-.
rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs Stable(Yn _ _ _ _ _ _ Path Within)));exact Key.
Qed.
End Qbcb.

Module QJn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbcb Qs2 Qb4 Qba Qbk Qez QaU Qc8 Qah QG Qaf QJ QQ QT QN Qaa Qao Qaz Qby QcI Qdg Qa02 Qa03 QaD QeH Qau Qaj QaG Qae.
Open Scope N_scope.
Local Opaque evaluate.

Theorem YCZ input ctxt s0 k st p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->reached Yec st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
w2n bs+80<=w2n tx ->exists log,w2n(YE bs)+64<=w2n log /\w2n log+YH<=w2n tx /\
FLOOKUP(globals st)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Init At B T Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Init)as C.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)At)),BG in B;injection B as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:YjF(Ykk(w2n log+YH))st)by(exists stop;exact(conj Pt Size)).
destruct(Yff0 st _ C Floor(YeAt input ctxt s0 k st D Init)_ _ At)as(w & W & Bound).
rewrite T in W;injection W as <-;exists log;split;[exact Pre|split;[|exact J]].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Positive;lia|exact Ok].
Qed.
End QJn.

Module QaEe.
Import Base.
Import Ast.
Import Qamc Qbk Qs2.
Example written_after_initialization:
Ye0 Yd6 ProofBatch0086.Qs2.YZE ProofBatch0086.Qs2.YaiN YaE4=false.
Proof. vm_compute;reflexivity. Qed.
End QaEe.

Module QaNr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbR Qah Qax QaU Qct Qba Qbk QQ Qaf QJ Qaa QG Qby QcG Qez Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.


Import Qamc QahX QSP QKu Qacp QaAT Qzv QDi Q6t Qiu QagN QrW QJn Qf8 QaR QaD QeH QcI Qdg Qau Qaj Qaz Qch Qb4 Qc8 Qs2 Qa3 Qct QQ Qa6 QaA Qaq Qar Qas.
Import QaEe QU QdP Qae Qao.
Local Opaque evaluate Yi guestAst Ye0 Ya29.
Theorem YfkK {F}(start en gate:state 64 F)written:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->
lreach Ycy en Yjc gate ->Ya gate(strlit "written")written ->
exists st key log,reached QG.entry_call start Yec st /\
reached Yec st Yjc gate /\ FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)(strlit "journal")=Some(ValWord log) /\w2n key+64<=w2n log /\w2n log+YH<=w2n written.
Proof.
intros M Base Root Prefix W;destruct(Yd6r start en gate written M Base Root Prefix W)as(pre & At & H & Rest).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good written_after_initialization At)as(q & st & Q & Visit & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YBd start st M Base Visit)as(key & log & stop & (Buf & J & Cap & Top) & Gap & Size).
assert(Floor:YjF(Ykk(w2n log+YH))st)by(exists stop;auto).
destruct constructor_heap_checks as(Writers & _).
destruct(Yo8 Ya29 Yec st pre YaE4(w2n log+YH)
Writers(YN _ _(proj1 M)_ _ Visit)(proj1(proj2 initialized_tail_checked))Floor Path ltac:(vm_compute;reflexivity))as(hp & Ptr & Bound & _).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
exists st,key,log;exact(conj Visit(conj(Yn _ _ _ _ _ _ Path Rest)(conj Buf(conj J(conj Gap Bound))))).
Qed.

Theorem YfrX input ctxt s0 k en gate written p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->lreach Ycy en Yjc gate ->Ya gate(strlit "written")written ->
reached Yjc gate p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\w2n(YE bs)+64<=w2n written /\w2n(YE bs)+64<=w2n tx.
Proof.
intros D start Root Prefix W Here Bs Ts Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
destruct(YfkK start en gate written M(Qau.Yad _ _ _ D)Root Prefix W)as(st & key & log & Visit & Path & Buf & J & Gap & Fit).
pose proof(Yn _ _ _ _ _ _ Path Here)as Full.
destruct(YCZ input ctxt s0 k st p u bs tx D Visit Full Bs Ts Positive)as(j & Lo & Hi & _).
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(base & BG & Key).
rewrite Key in Buf;injection Buf as <-.
pose proof(YN _ _(proj1 M)_ _ Visit)as C.
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Full));split;[exact Key|lia].
Qed.




Definition Ycys {F}(s:state 64 F)written second a d:=
exists bs tx msg fence first owns,YZ s bs tx msg fence first owns /\
(exists bytes,52<=bytes /\owns(YE bs)bytes) /\
forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,
YV row c k ->exists b n,owns b n /\w2n b<=w2n c /\w2n c+k<=w2n b+n.

Theorem Ygay input ctxt s0 k en gate written second p u a d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->lreach Ycy en Yjc gate ->Ya gate(strlit "written")written ->
reached Yjc gate p u ->Ycys u written second a d ->YbWm u written second a d.
Proof.
intros D start Root Prefix W Here(bs & tx & msg & fence & first & owns & Tables & (bytes & Len & Buf) & Cover).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & B & T & _).
destruct(YfrX input ctxt s0 k en gate written p u bs tx D Root Prefix W Here B T Pos)as(Sk & Old & Before).
set(addr:=YE bs).
exists bs,tx,msg,fence,first,(fun b n=>owns b n \/(b=addr /\n=52)),addr.
split;[exact(YkXA u bs tx msg fence first owns addr bytes 52 Tables Buf ltac:(lia))|].
split;[exact Sk|split;[unfold addr;lia|split;[unfold addr;lia|split;[right;auto|]]]].
intros peer I c width Seg;destruct(Cover peer I c width Seg)as(b & n & O & Lo & Hi);exists b,n;auto.
Qed.
End QaNr.

Module QcsJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qtr QdP Qd9 Qbd Qab QWI Qag Qbe QJ Qaf QN QT Qa3 Qcr Qnf QLH Qdl Qam QdV Qr1 Qaa QQ Qbc Qad QaC Qat QbI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.

Import QlG Qb9Z Qar QoG Qbh5 Qao Q1r QaR Qk2 Qad QlZ QaG QaT Qbm Qx0 QbR Qmy QZ Qaq Qak QY QaI Qab QaO QU Qae QbX Qbo Qa9 QTq Qas QbC.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qht QOr QdL Qaz Qiu QDi Qbx QcV Qzv QEc Qaio QaNr QaAT QagN.

Lemma YjyI {F}(s t:state 64 F)bs tx msg fence first owns bytes:
YZ s bs tx msg fence first owns ->owns(YE bs)bytes ->52<=bytes ->
w2n(YE bs)+52<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdA s t(w2n(YE bs))52 ->YZ t bs tx msg fence first owns.
Proof.
intros Tabs O Len Gap G D B W;pose proof Tabs as(hp & os & fs & ws & H & A & Cap & Bs & Tx & Fence & Msg & Bound & _).
pose proof(YlI bs ltac:(lia))as KLow.
destruct(YyX s bs tx msg fence first hp owns Tabs H)as(old & fresh & warm & _ & _ & _ & Group & Frame).
apply(Frame t hp);try solve[unfold Yo;now rewrite G|exact A|lia|now rewrite G|exact D|exact B].
intros a Cell;apply W;destruct Cell as[Old|[New|[Mslot|(r & b & n & I & Seg & Word)]]].
- left;unfold YA in Old;lia.
- right;unfold YA in New;lia.
- right;unfold YA in Mslot;lia.
- pose proof(proj2(proj1 Group r I)_ _ _ _ O Seg)as Apart.
unfold YA in Word;unfold YS in Apart;lia.
Qed.

Lemma Yh5q {F}(s u:state 64 F)ls q xs hp written second a d buf:
mapped s ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n written ->lreach getcode s q u ->YJ q(strlit "htab_set")xs ->
let e:=set_locals ls(dec_clock u)in Yo e hp ->
YdC e hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
Yo s hp /\YdC s hp(Yr7 Yl3 written)[auth_row written a;auth_row second d].
Proof.
intros M Order Sk End Lex Call e H Group.
destruct(YeiB s u q xs buf M Sk ltac:(pose proof(w2n_lt written);lia)Lex Call)as(_ & _ & G & D & B & W).
split;[unfold Yo in *;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in H;now rewrite G in H|].
apply(YwA e s hp hp _ _ Group(N.le_refl _) (eq_sym D)(eq_sym B)).
intros row c n cell I Seg Inside;pose proof(proj1(Yc1 e hp row c n(proj1(proj1 Group row I))Seg))as Low.
symmetry;apply W;right;unfold YA in Inside;destruct I as[<-|[<-|[]]];cbn[auth_row Yv]in Low;lia.
Qed.
End QcsJ.

Module QcYw.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbzq Qbey QbSS QamL Qaog QrW QaWR Qc5 Ql1 SiteEm Qa3 Qcr QJ Qao Qaf QG QQ QT QN Qab QlZ QdP.
Open Scope N_scope.
Local Opaque evaluate.

Import Qbt3 Qb9U Qbdd Qbnb Qch Qax Qam Qiw Qaa.

Import Qak.
Definition YbWl(p:prog 64):=match p with
|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>
bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ts")&&bool_decide(off=n2w 40)
|_=>false end.
Example delegated_code_check:
forallb(fun p=>negb(YbWl p))(subs Ycy)=true /\
forallb(fun g=>bool_decide(g=strlit "get_code") ||
forallb(fun p=>negb(YbWl p))(subs(bodyof g)))YNw=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yiow {F} mark(en s:state 64 F)site:
forallb(fun p=>negb(mark p))(subs Ycy)=true ->
forallb(fun g=>bool_decide(g=strlit "get_code") || forallb(fun p=>negb(mark p))(subs(bodyof g)))YNw=true ->
code en=Yi ->reached Ycy en site s ->mark site=true ->
exists u,reached Ycy en(Yh guestFn_get_code)u /\ lreach(Yh guestFn_get_code)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A & B & _).
pose(YaoY:=fun f I=>YqT f YNw(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>YqT f YNw(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YNI _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YNw).
{ destruct(YaDn Ycy en YNw C YaoY child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(YaoY g(YI6 _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YI6 _ _ _ _ Ip Here)). }
pose proof(YbQ _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YN _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;subst g;
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QcYw.

Module Qb3b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ QU QY.
Import Qqw Qa3.
Import QYx Qcr.
Import QXd Qagk Qzv Qagx Qad Qae Qar Qao.
Definition Ycau(f:funname):=existsb(fun g=>bool_decide(f=g))(map strlit["recover_authority";"warm_address";"validate_authorization_checks"]).
Example selector_end_quote:
YeM Yk6 Ycau YB0=true.
Proof. vm_compute;reflexivity. Qed.




Theorem Yk5s {F}(s chosen:state 64 F)written second tab key:
mapped s ->Yh0 s written second ->(tab=written \/tab=second) ->
Ya s(strlit "authority")(n2w 0) ->evaluate(YB0,s)=(None,chosen) ->
Ya chosen(strlit "authority")key ->key<>n2w 0 ->
Ywy chosen tab=Ywy s tab ->
Ywy chosen tab<=w2n key.
Proof.
intros M(hp & a & b & Ptr & A & Cap & Pair)Table Zero Run K NZ Frame.
destruct(Ye5U s chosen key M Zero Run K NZ)as(ls & z & _ & _ & Recover & _).
assert(Nonzero:ValWord key<>ValWord(n2w 0))by(intros Eq;injection Eq as Eq;contradiction).
destruct(YbRc(set_locals ls(dec_clock s))z hp _ M Ptr A Cap Recover Nonzero)as(Eq & _);injection Eq as Eq;subst key.
rewrite Frame;destruct Table as[->| ->].
- exact(YfrU s hp(auth_row written a)(proj1(proj1 Pair _(or_introl eq_refl)))).
- exact(YfrU s hp(auth_row second b)(proj1(proj1 Pair _(or_intror(or_introl eq_refl))))).
Qed.
End Qb3b.

Module QakU.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qd1 Qbv Qag Qqw Qao Qcr Qd9 Qa3 QN QJ Qaf Qbr QaV Qis Qajs Qagk QhN.

Section Prefix.
Variables(mark leaf:prog 64->bool)(callee:funname->bool).
Definition YaT8(p:prog 64):=existsb mark(subs p).
Fixpoint before_setter(p:prog 64):bool:=
if YaT8 p then match p with
| Dec _ _ _ a=>before_setter a
| DecCall _ _ f _ a=>negb(mark p) &&callee f &&before_setter a
| Seq a b=>before_setter a &&before_setter b &&(negb(YaT8 b)||(negb(YaT8 a) &&YeM leaf callee a))
| If _ a b=>before_setter a &&before_setter b
| Call(Some(_,None))_ _=>true
| _=>false end else true.

Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,Yx y=Yx x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.Qis.YvX root start P p.
Hypothesis calls:forall p f xs,mark p=false ->callee f=true ->YJ p f xs ->Yha root start P p f xs.

Lemma YeIB p s q(u:state 64 F):lreach p s q u ->mark q=true ->YaT8 p=true.
Proof. intros R Hit;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ R)|exact Hit]. Qed.

Theorem YfuD p:before_setter p=true ->forall s q u,lreach root start p s ->P s ->
lreach p s q u ->mark q=true ->P u.
Proof.
induction p;intros Check st q u At Live Path Hit;pose proof(YeIB _ _ _ _ Path Hit)as Seen;
cbn[before_setter]in Check;rewrite Seen in Check;try discriminate Check;
destruct(lreach_first _ _ _ _ Path)as[(_ & ->)|(v & z & Step & Rest)];try exact Live;
pose proof(lrs _ _ _ _ _ _ At Step)as Next.
- inversion Step;subst;eapply IHp;[exact Check|exact Next|exact(same st(set_var m val st)eq_refl Live)|exact Rest|exact Hit].
- repeat rewrite andb_true_iff in Check;destruct Check as((L & R) & Pre);inversion Step;subst.
+ eapply IHp1;eassumption.
+ pose proof(YeIB _ _ _ _ Rest Hit)as InR;rewrite InR in Pre;cbn in Pre.
eapply IHp2;[exact R|exact Next| |exact Rest|exact Hit].
apply andb_true_iff in Pre as(Absent & Full);apply negb_true_iff in Absent.
assert(Left:lreach root start p1 st)by(eapply lrs;[exact At|apply l_seql]).
refine(Yawx p1 st P same leaf callee _ _ p1 Full st None _(lr0 _ _)Live _ Logic.I);[| |assumption].
* intros node Ok x o endp Local;exact(leaves node Ok x o endp(Yqt _ _ _ _ _ _ Left Local)).
* intros node f xs Ok Here x body ls rt o endp Local.
assert(Off:mark node=false)by(destruct(mark node)eqn:Test;[pose proof(YeIB _ _ _ _ Local Test);congruence|reflexivity]).
exact(calls node f xs Off Ok Here x body ls rt o endp(Yqt _ _ _ _ _ _ Left Local)).
- apply andb_true_iff in Check as(L & R);inversion Step;subst;
match type of Rest with lreach(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[h|]]|];try discriminate;inversion Step.
- repeat rewrite andb_true_iff in Check;destruct Check as((Off & C) & B);apply negb_true_iff in Off;inversion Step;subst.
eapply IHp;[exact B|exact Next| |exact Rest|exact Hit].
lazymatch type of At with lreach _ _ ?site _ =>
lazymatch goal with E:QJ.entry_call st ?f ?xs ?body ?ls ?rt,
Bdy:evaluate(_,_)=(Some(panSem.Return ?rv),?fin) |- P ?dst =>
exact(same fin dst eq_refl(calls site f xs Off C(conj eq_refl eq_refl)st body ls rt _ fin At Live E Bdy Logic.I))end end.
Qed.
End Prefix.

Definition Ybgc(name:mlstring)(p:prog 64):=match p with
| Call _ f(Var Local k::_)|DecCall _ _ f(Var Local k::_)_=>bool_decide(f=strlit "htab_set") &&bool_decide(k=name)
| _=>false end.
Definition YcIS(f:funname):=existsb(fun n=>bool_decide(f=n))
(map strlit["account_exists";"charge_state_gas";"charge_gas";"htab_has"]).
Definition Ydjr(f:funname):=YcIS f ||existsb(fun n=>bool_decide(f=n))
(map strlit["htab_set";"get_pre_state_account";"get_code";"is_valid_delegation";"memeq"]).
Example authority_setter_prefixes:
before_setter(Ybgc(strlit "written"))Yk6 YcIS YiC=true /\
before_setter(Ybgc(strlit "set_for"))Yk6 Ydjr YiC=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qb3b Qagx Qzv QY Qbe QQ Qab Qaa Qao Qcv QU QLQ QdP.
Open Scope N_scope.
End QakU.

Module QcF6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbzq Qbey QbSS QamL Qaog QrW QaWR Qc5 Ql1 SiteEm Qa3 Qcr QJ Qao Qaf QG QQ QT QN Qab QlZ QdP.
Open Scope N_scope.
Local Opaque evaluate.

Import Qbt3 Qb9U Qbdd Qbnb Qch Qax Qam Qiw Qaa.

Import Qak.
Import Qd9 Qaty Qb28 QsS QaR QasU QlG Qab Qad.
Import Qbly QcYw QaAT QaDz QfT Qh3 Qch QakU.
Definition read_mark(p:prog 64):=account_mark p ||YbWl p.
Definition YeW4 g:=existsb(fun k=>bool_decide(g=k))Yauq ||bool_decide(g=strlit "get_code").
Example query_mark_declarations:
forallb(YqF(YaT8 read_mark)YeW4)(functions guestAst)=true /\
forallb(fun g=>negb(YaT8 read_mark(bodyof g)))Ycw1=true /\
forallb(fun g=>forallb(fun p=>negb(YbWl p))(subs(bodyof g)))Yauq=true /\
forallb(fun p=>negb(account_mark p))(subs(Yh guestFn_get_code))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ykl5 {F} root(e s:state 64 F)q:
YaT8 read_mark root=false ->code e=Yi ->reached root e q s ->read_mark q=true ->
(exists g,In g Yauq /\reached root e(bodyof g)s) \/
exists getter,reached root e(Yh guestFn_get_code)getter /\lreach(Yh guestFn_get_code)getter q s.
Proof.
intros Off C At Mark;destruct query_mark_declarations as(Decl & _ & Readers & Code).
assert(Has:forall p z,lreach p z q s ->YaT8 read_mark p=true).
{ intros p z Path;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]. }
destruct(YNI _ _ _ _ At)as[L|(node & u & g & xs & b & ls & rt & Prior & Here & Enter & L)].
{ pose proof(Has _ _ L)as On;rewrite Off in On;discriminate On. }
pose proof(YN _ _ C _ _ Prior)as Cu.
pose proof(Yakc(YaT8 read_mark)YeW4 Decl _ _ _ _ _ _ Cu Enter(Has _ _ L))as Name.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Body.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Prior Here Enter)as Visit;subst b.
unfold YeW4 in Name;apply orb_true_iff in Name as[Acct|Lookup].
- apply existsb_exists in Acct as(k & I & Eq);apply bool_decide_spec in Eq;subst k.
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Readers _ I)_(lreach_sub _ _ _ _ L))as No.
assert(M:account_mark q=true)by(unfold read_mark in Mark;change(negb(YbWl q)=true)in No;apply negb_true_iff in No;rewrite No,orb_false_r in Mark;exact Mark).
pose proof(proj1(forallb_forall _ _)(proj2(proj2 account_mark_owners))_ I)as Head.
pose proof(Yghb _ _ _ _ Head L M)as ->;left;exists g;auto.
- apply bool_decide_spec in Lookup;subst g;right;exists(set_locals ls(dec_clock u));auto.
Qed.

Lemma YiJL site args: YJ site(strlit "htab_set")args ->
existsb(fun d=>Y8b d args)YbMU=true ->read_mark site=true.
Proof.
intros Here Fields;apply existsb_exists in Fields as(field & Fld & Match).
rewrite(YaPn _ _ Match)in Here;destruct Fld as[<-|[<-|[<-|[]]]];
destruct site;try contradiction;destruct Here as[-> ->];reflexivity.
Qed.

Lemma YhBV site args: YJ site(strlit "htab_set")args ->Ydv4 site=false ->
existsb(fun d=>Y8b d args)YbMU=true.
Proof.
intros Here Good;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
change(negb(existsb(fun d=>Y8b d args)YbMU)=false)in Good;now apply Bool.negb_false_iff in Good.
Qed.

Lemma Yh0e {F} (root:prog 64)(e v:state 64 F):
excludes_site Ydv4 YdOk root=true ->
excludes_site(YhI YF5(fun _=>false))(fun _=>true)root=true ->
YF5 root=false ->YaT8 read_mark root=false ->code e=Yi ->reached root e(Yh guestFn_htab_set)v ->
exists q u args ls,(reached root e q u /\YJ q(strlit "htab_set")args /\v=set_locals ls(dec_clock u)) /\
((exists g,In g Yauq /\reached root e(bodyof g)u) \/
exists getter,reached root e(Yh guestFn_get_code)getter /\lreach(Yh guestFn_get_code)getter q u).
Proof.
intros Exclude NoParents Off No C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(Ygb YF5(fun _=>false)YJk Decl Parents root e v(Yh guestFn_htab_set)C NoParents Off At eq_refl)
as(site & x & V & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaT _ _(proj1 query_origin_quote)_ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>Y8b d args)YbMU=true).
{ exact(YhBV site args Here Good). }
exists site,x,args,ls;split;[auto|].
exact(Ykl5 root e x site No C V(YiJL site args Here M)).
Qed.


Lemma Ykl6 f:account_query f=true ->List.In f Ycw1.
Proof.
unfold account_query;intros Q;apply existsb_exists in Q as(k & K & Eq).
apply bool_decide_spec in Eq;subst f;now apply in_map.
Qed.
Definition YgNJ f:=YdOl f && negb(YaT8 read_mark(bodyof f)).
Example quoted_reader_checks:forallb YgNJ Ycw1=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YlgZ a b c d:(a && b && negb c && negb d)%bool=true ->
a=true /\b=true /\c=false /\d=false.
Proof. destruct a,b,c,d;simpl;intuition discriminate. Qed.

Local Opaque bodyof excludes_site YaT8 YF5 YdOk.
Theorem Ykmf {F} f(e v:state 64 F):
account_query f=true ->code e=Yi ->reached(bodyof f)e(Yh guestFn_htab_set)v ->
exists q u args ls,(reached(bodyof f)e q u /\YJ q(strlit "htab_set")args /\v=set_locals ls(dec_clock u)) /\
((exists g,In g Yauq /\reached(bodyof f)e(bodyof g)u) \/
exists getter,reached(bodyof f)e(Yh guestFn_get_code)getter /\lreach(Yh guestFn_get_code)getter q u).
Proof.
intros Q C At.
pose proof(proj1(forallb_forall _ _)quoted_reader_checks f(Ykl6 f Q))as Check.
unfold YgNJ,YdOl in Check.
destruct(YlgZ _ _ _ _ Check)as(A & B & Off & No).
exact(Yh0e(bodyof f)e v A B Off No C At).
Qed.
End QcF6.

Module QcF7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qtr QdP Qd9 Qbd Qab QWI Qag Qbe QJ Qaf QN QT Qa3 Qcr Qnf QLH Qdl Qam QdV Qr1 Qaa QQ Qbc Qad QaC Qat QbI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.

Import QlG Qb9Z Qar QoG Qbh5 Qao Q1r QaR Qk2 Qad QlZ QaG QaT Qbm Qx0 QbR Qmy QZ Qaq Qak QY QaI Qab QaO QU Qae QbX Qbo Qa9 QTq Qas QbC.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qht QOr QdL Qaz Qiu QDi Qbx QcV Qzv QEc Qaio QaNr QaAT QagN.

Import SourceSemantics Parameters.
Import QcsJ Qba Qbk Qah QG Q6t Qau Qaj QrW QaoD Qaz Qby.

Theorem Yh5A input ctxt s0 k en gate written second s q u xs ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->lreach Ycy en Yjc gate ->Ya gate(strlit "written")written ->
w2n written<=w2n second ->reached Yjc gate getcode s ->lreach getcode s q u ->YJ q(strlit "htab_set")xs ->
(forall hp a d,Yo s hp ->YdC s hp(Yr7 Yl3 written)
[auth_row written a;auth_row second d] ->Ycys s written second a d) ->
YbMV(set_locals ls(dec_clock u))written second.
Proof.
intros D start Root Pre W Order Getter Path Here Rows hp a d Ptr Pair.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)(Yac _ _ _ _ Pre))Getter)as Mg.
destruct(YfkK start en gate written M(Qau.Yad _ _ _ D)Root Pre W)
as(st & key & log & At & Tail & Sk & J & Old & Top).
pose proof(YN _ _(proj1 M)_ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
assert(Key:FLOOKUP(globals s)sk_key=Some(ValWord key)).
{ rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs Stable(Yn _ _ _ _ _ _ Tail Getter)));exact Sk. }
destruct(Yh5q s u ls q xs hp written second a d key Mg Order Key ltac:(lia)Path Here Ptr Pair)as(H & Before).
destruct(Rows hp a d H Before)as(bs & tx & msg & fence & first & owns & Tables & (bytes & Len & Buf) & Cover).
pose proof Tables as(h0 & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & B & T & _).
destruct(YfrX input ctxt s0 k en gate written _ s bs tx D Root Pre W Getter B T Pos)as(Sk0 & _ & End).
rewrite Key in Sk0;injection Sk0 as ->.
destruct(YeiB s u q xs(YE bs)Mg Key ltac:(pose proof(w2n_lt tx);lia)Path Here)as(_ & _ & G & Dom & Byte & Words).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
apply(YjyI s(set_locals ls(dec_clock u))bs tx msg fence first owns bytes Tables Buf Len ltac:(lia)G Dom Byte Words).
Qed.
End QcF7.

Module QaS9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.
Lemma YgJl {F}(s t:state 64 F)f args body ls rt r written second:
mapped s ->base_addr s=n2w sourceBase ->w2n written<=w2n second ->
YblV f=true ->
QJ.entry_call s f args body ls rt ->Ya7D body(set_locals ls(dec_clock s))written second ->
Yh0 s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
Yh0 t written second.
Proof.
intros Ms Base Order Leaf Enter(Setters & Codes & Witness)Pair Run Good.
pose proof(entry_body _ _ _ _ _ _(proj1 Ms)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in *;assert(Me:mapped e)by exact Ms.
pose proof(YWj s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
unfold YblV in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(YWj e t written second Order(YbP 8 f Reader _ _ _ _ Look e t r(proj1 Me)Run)D B Pe).
- apply bool_decide_spec in Empty;subst f;rewrite YfmV in Id;subst body.
exact(YklX e t written second r Me Order Pe Run Good).
- unfold YeUV in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+ apply bool_decide_spec in Setter;subst f;rewrite Yf8v in Id;subst body.
exact(Ykme s t args _ ls rt r written second Ms Order Pair Enter(Setters e(reached_root _ _))Run Good).
+ apply bool_decide_spec in Code;subst f;rewrite YcRT in Id;subst body.
exact(Ykl0 e t written second r Me Order Pe(fun hp a d=>Codes e hp a d(reached_root _ _))Run Good).
+ apply bool_decide_spec in Ws;subst f;rewrite YhsC in Id;subst body.
pose proof Pe as(hp & a & d & H & A & Cap & Gr);
pose proof(proj1(proj1(proj1 Gr _(or_introl eq_refl))))as BaseW;change(sourceBase<=w2n written)in BaseW;
pose proof(YvM e written second hp Pe H)as Floor;
assert(Res:Y5D r)by(clear -Good;destruct r as[[| | | |v|tag err|event]|];cbn in *;tauto);
destruct(YhqJ e t hp r(proj1 Me)Base H ltac:(lia)A Cap Run Res)as(top & Pt & Al & Size);
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Bt & _);
exact(Yvn e t written second hp top Pe H Pt Al Size Dom Bt
(fun cell Low High=>Witness e t hp cell r(reached_root _ _)Pe H Low High Run Good)Order).
Qed.
Definition YeU1 {F} root(en:state 64 F)written second(allow:funname->bool):=
forall f site args s body ls rt r t,allow f=true ->reached root en site s ->YJ site f args ->
QJ.entry_call s f args body ls rt ->Ya7D body(set_locals ls(dec_clock s))written second ->Yh0 s written second ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Yh0 t written second.

Lemma YklW {F} root(en:state 64 F)written second(allow:funname->bool):
mapped en ->w2n written<=w2n second ->YeU1 root en written second allow ->
forall f site args s body ls rt r t,YeM Yk6 allow body=true ->
reached root en site s ->YJ site f args ->QJ.entry_call s f args body ls rt ->
Ya7D body(set_locals ls(dec_clock s))written second ->Yh0 s written second ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Yh0 t written second.
Proof.
intros M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(e:=set_locals ls(dec_clock s))in *;assert(Me:mapped e)by exact Ms.
pose proof(YQa _ _ _ _ _ _ _ _ _ At Here Enter _ _(reached_root _ _))as Full.
pose proof(YWj s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
destruct Layout as(Setters & Codes & Witness).
refine(YEG _ e(fun x=>Yh0 x written second)Yk6 allow Me
(fun x y _=>YWj x y written second Order)_ _ Desc r t Pe Run _).
+ intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(YWj x z written second Order(Ydf no_reads YgZ q Leaf x z o
(YcV _ _ _ _(proj1 Me)Lex)Ev)D B Live).
+ intros q g xs Allow Call x b loc sh o z Lex Live Ent Ev Flow.
refine(IH g q xs x b loc sh o z Allow(Yn _ _ _ _ _ _ Full(Yac _ _ _ _ Lex))Call Ent _ Live Ev Flow).
pose proof(YQa _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Call Ent _ _(reached_root _ _))as Child.
split;[intros v V;exact(Setters _(Yn _ _ _ _ _ _ Child V))|split].
* intros v h a d V;exact(Codes _ h a d(Yn _ _ _ _ _ _ Child V)).
* intros v y h cell out V;exact(Witness _ y h cell out(Yn _ _ _ _ _ _ Child V)).
+ destruct r;[exact Good|contradiction].
Qed.

Lemma Ygru d f:query_check(S d)f=true ->YblV f=true \/YeM Yk6(query_check d)(bodyof f)=true.
Proof. exact(proj1(Bool.orb_true_iff _ _)). Qed.
Theorem YfCs {F} root(en:state 64 F)written second depth:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->
YeU1 root en written second(query_check depth).
Proof.
intros M Base Order.
assert(Leaves:YeU1 root en written second YblV).
{ intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
exact(YgJl s t f args body ls rt r written second(path_mapped _ _ _ _ M At)
(eq_trans(YOq _ _ _ _ At)Base)Order Ch Enter Layout Pair Run Good). }
induction depth as[|depth IH];intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
- exact(Leaves _ _ _ _ _ _ _ _ _ Ch At Here Enter Layout Pair Run Good).
- destruct(Ygru depth f Ch)as[Leaf|Desc].
+ exact(Leaves _ _ _ _ _ _ _ _ _ Leaf At Here Enter Layout Pair Run Good).
+ pose proof(entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)Enter)as Id.
rewrite <-Id in Desc;exact(YklW root en written second(query_check depth)M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good).
Qed.
End QaS9.

Module QbGw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Qat8 Q6G QasV QagN QasM Qao1.
Import QaAT QaDz QaS9 QaLi QaHZ Qayy Qwt QbK Qs1 QvL Qaw QcI Qdg QaGb.
Definition Yb8z {F} b(e:state 64 F)written second:=
(forall v,reached b e(Yh guestFn_htab_set)v ->YbMV v written second) /\
(forall v hp a d,reached b e(Yh guestFn_get_code)v ->Yo v hp ->
YdC v hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->YbWm v written second a d).

Theorem YcwY {F}(start parent gate e:state 64 F)written second f b:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->
(forall k,List.In k YyV ->Yhq start k) ->
(forall v,reached Ycy parent Yvd v ->Y7 v) ->
lreach Ycy parent Yjc gate ->Ya gate(strlit "written")written ->
reached Yjc gate b e ->account_query f=true ->b=bodyof f ->
Yb8z b e written second ->Ya7D b e written second.
Proof.
intros M Base Root Constants Arena Prefix W Path Q Id(Sets & Codes).
pose proof(Yac _ _ _ _ Prefix)as Begin.
pose proof(Yn _ _ _ _ _ _ Begin Path)as Child.
pose proof(Yn _ _ _ _ _ _ Root Child)as Source.
split;[|split;[exact Codes|]].
- intros v Visit;apply(YkD9 f e v written second Q(YN _ _(proj1 M)_ _ Source));
[rewrite <-Id;exact Visit|exact(Sets _ Visit)].
- intros v z hp cell out Visit Pv H Low High E Flow.
pose proof(Yn _ _ _ _ _ _ Path Visit)as ToV.
assert(Floor:YjF(Ykk(w2n cell+8))v).
{ destruct Pv as(h & a & d & P & _ & Cap & _);unfold Yo in H,P;rewrite H in P;injection P as <-;exists hp;auto. }
refine(initialized_witness_word start parent gate v z written cell out M Base Root Prefix W ToV Low Floor _ E Flow).
exact(Yhqz start v cell M Base Constants(Yn _ _ _ _ _ _ Source Visit)Floor
(fun x V=>Arena _(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Visit V)))).
Qed.
End QbGw.

Module Qbpt.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QY QT QDp QU QaD QQ Qa9 Qab Qac QJ QxQ QCQ QaG QQ3 QN Qar QaO Qad QaT Qae.

Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation journal_set := (Yh guestFn_jset).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Definition YfFQ:=Build_record_table 16 20 24 32.

Theorem Yh6I {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached commit en journal_set s ->
evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->
exists inside last v hp row key value,
reached commit en table_set inside /\evaluate(table_set,inside)=(Some(panSem.Return v),last) /\
Yl t=Yl last /\R inside /\Ybb inside hp row /\
Yo inside hp /\w2n hp<=w2n Yy /\
Yj inside tx 16=Word(Yv row) /\
Ya inside(strlit "t")(Yv row) /\Ya inside(strlit "key")key /\
Ya inside(strlit "value")value /\
(forall a,w2n Yy<=w2n a ->memory inside a=memory s a).
Proof.
intros R Map Layout Before After Log Cap Visit Run.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & _).
destruct(YyG en s tx(proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(YgZ1 commit en s t bs pl rows n bo arr tx log builder msg fence first
tab key value ret Map Layout Before After Log Cap T K V Visit Run)
as(inside & last & v & Seen & Eval & End & Live & Table & Key & Value & Old & High).
pose proof(eq_trans(Old 16 ltac:(lia))Field)as Fld.
destruct(Yx9 inside bs pl rows n bo arr tx log builder msg fence first
YfFQ tab Live ltac:(unfold YfFQ;cbn[tx_rows List.In];tauto)Fld)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;exists inside,last,v,hp,row,key,value;repeat first[assumption|split].
Qed.

Theorem Ybkc {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached commit en journal_set s ->
evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->
memory t a=memory s a.
Proof.
intros Map Layout Before After Log Cap Visit Run High.
destruct(Yh6I en s t bs pl rows n bo arr tx log builder msg fence first
ret Map Layout Before After Log Cap Visit Run)
as(inside & last & v & hp & row & key & value & Seen & Eval & End & _ & Ready & Heap & Fit & _
& Table & Key & Value & Older).
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YJ9 inside last hp row key value v Ready Heap Fit
(path_mapped _ _ _ _ Map Seen)Table Key Value Eval a High).
exact(Older a High).
Qed.
End Qbpt.

Module QIr.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=
commit_writer f||arithmetic_reader 10 f||
match fuel with
| O=>false
| S k=>match FLOOKUP Yi f with
| Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p
| None=>false
end
end.

Local Example commit_control:
checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.

Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.


Theorem Y1w {F}(en t:state 64 F)(P:state 64 F->Prop)ret:
mapped en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
(forall s z,Yl z=Yl s ->P s ->P z) ->
(forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->
P en ->P t.
Proof.
intros Map Run Lift Same Step Start;pose proof(proj1 Map)as Code.
assert(Writers:YwI commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
apply(Lift v(Yl v)eq_refl).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step jset u v value(or_introl eq_refl)Visit Eval(Lift(Yl u)u eq_refl Inv)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step clear_storage u v value(or_intror eq_refl)Visit Eval(Lift(Yl u)u eq_refl Inv)). }
assert(Callees:forall fuel,YwI commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;
cbn[indexed_commit_callee]in Check;
repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[
pose proof(YN _ _ Code _ _ Visit)as C;
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);
apply(Lift v(Yl v)eq_refl);exact(Same u v(path_mapped _ _ _ _ Map Visit)
(@YbP F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B(Lift(Yl u)u eq_refl Inv))].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
exact(YKw commit en P Code(fun _=>false)(indexed_commit_callee fuel)
IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Lift(Yl t)t eq_refl).
exact(YKw commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _
(reached_root _ _)Run Logic.I(Lift en(Yl en)eq_refl Start)).
Qed.

Import Qbpt Qh5.
Theorem Yb8B {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)key ret:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\YA b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YH)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
commit_rows t tx fence /\reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg Map Key Q Base Room Cover Away Before After IxLo FloorLo J Cap Init Rows Run.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence /\reg s /\forall a,watch a ->memory s a=memory en a).
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(C & R & W);split;[change(commit_rows(Yl z)tx fence);now rewrite E|split].
- exact(YfV s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((S & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YDb s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YVK s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem].
- refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- intros a Wa;rewrite Mem;exact(W a Wa). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym2 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
destruct(YaxW en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])
ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|intros a Wa]];transitivity(memory u a);[|exact(W a Wa)].
destruct(Cover a Wa)as[High|(b & len & O & Fit)];[|exact(Kept b len a O Fit(Away a Wa))].
refine(Ybkc en u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value a
Map _ Before After _ _ Visit Eval High).
+ exact(Yd4 u bs tx msg fence first owns _(fun b len B=>Base b len(or_introl B))(proj1 R)).
+ rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto].
+ rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
- pose proof(YQn u v value Mu(YabG u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y1w en t P ret Map Run Lift Same Writers(conj Rows(conj Init(fun _ _=>eq_refl)))).
Qed.

Theorem Ybxo {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)key ret:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YH)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
commit_rows t tx fence /\reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg M Key Query Included Room Cover.
exact(Yb8B en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Key Query Included Room(fun a W=>or_intror(Cover a W))).
Qed.
End QIr.

Module QaRP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi QgM Qcd QbI QaV Qm7 QVI Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qmy QhU QaG QmD Qag Qac QlG QN QJ Qk2 Qe0 Qaf.
Import lemmas.
Import QarM QaR Qbm Qa9 QaI QaO QaT QaA Qaqq Qm7 Qpp QtS Qcr.

Import QYx QbO QcA QiB QaN Qcu Qao QqG QfC Qf1 QaS Qdw Qax Qbi Qf9 Qis Qa3 Qab Qaa QJ.

Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Example commit_frontier_checks:YjK[]commit_body=true /\YhO commit_body=true /\
excludes_site YlV Yl9 commit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QIr QcU QcT Qge QaD QTq Qas QZ QdI QW1 QaA QY Qbe QbC Qdp QaR.
Definition Ybpr {F}(en:state 64 F)written second:=
forall hp a d,Yo en hp ->YdC en hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key,
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
QW1.commit_rows en tx fence /\Ya en(strlit "addr")key /\Yb5 20 owns key /\
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
w2n msg+176<=w2n packet /\Ybt en log /\YbH bs tx log bo arr floor /\
w2n log+YH<=w2n written /\
forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,
YV row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.

Theorem YfFN {F}(en t:state 64 F)written second rv:
mapped en ->w2n written<=w2n second ->
Yh0 en written second ->Ybpr en written second ->
evaluate(commit_body,en)=(Some(panSem.Return rv),t) ->Yh0 t written second.
Proof.
intros M Order Pair Reg Run;destruct Pair as(hp & a & d & H & A & Cap & Group).
destruct(Reg hp a d H Group)as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & msg & fence & first
& packet & stop & owns & key & R & Rows & Key & Owned & Included & Room & (J & JC) & Bounds & Before & Cover).
destruct Bounds as(BL & LB & BA & AT & AF).
set(watch:=fun cell=>exists row c k,List.In row[auth_row written a;auth_row second d] /\
YV row c k /\YA c k cell).
assert(Protected:forall cell,watch cell ->exists b len,owns b len /\YA b len cell).
{ intros cell(row & c & k & I & Seg & (Lo & Hi));destruct(Cover row I c k Seg)as(b & len & O & L & U).
exists b,len;split;[exact O|unfold YA;lia]. }
assert(Away:forall cell,watch cell ->~(w2n log<=w2n cell<w2n log+YH)).
{ intros cell(row & c & k & I & Seg & (Lo & Hi)).
pose proof(proj1(Yc1 en hp row c k(proj1(proj1 Group row I))Seg))as Low.
destruct I as[<-|[<-|[]]];cbn[auth_row Yv]in Low;lia. }
destruct(Ybxo en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key rv
M Key Owned Included Room Protected Away BL ltac:(lia)ltac:(lia)ltac:(lia)J JC R Rows Run)as(_ & (Final & _) & Keep).
destruct commit_frontier_checks as(Mark & Pure & No).
destruct Final as(top & os & fs & ws0 & Ptr & Al & Max & _).
assert(Init:YaG(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(YWE _ _ _ _ _(proj1 M)Mark Pure No Init Run Logic.I)as(h & P & Size).
unfold Yo in Ptr;rewrite Ptr in P;injection P as <-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);apply(YwA en t hp top _ _ Group(proj1 Size)D B).
intros row c k cell I Seg In;apply Keep;exists row,c,k;auto.
Qed.
End QaRP.

Module QaYK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.
Import QaNp Qbo QaS9 QaRP Qjb QVI.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Example authorization_getter_check:YeM Yk6(query_check 5)getter=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgVU {F}(en t:state 64 F)written second rv:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->Yh0 en written second ->
Ya7D getter en written second ->evaluate(getter,en)=(Some(panSem.Return rv),t) ->Yh0 t written second.
Proof.
intros M Base Order Pair(Sets & Codes & Witness)Run.
refine(YEG getter en(fun v=>Yh0 v written second)Yk6(query_check 5)M
(fun x y _=>YWj x y written second Order)_ _ authorization_getter_check _ t Pair Run Logic.I).
- intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(YWj x z written second Order(Ydf no_reads YgZ q Leaf x z o
(YcV _ _ _ _(proj1 M)Lex)Ev)D B Live).
- intros q f xs Ch Here x b ls rt o z Path Live Ent E Flow;pose proof(Yac _ _ _ _ Path)as Visit.
refine(YfCs getter en written second 5 M Base Order f q xs x b ls rt o z Ch Visit Here Ent _ Live E Flow).
pose proof(YQa _ _ _ _ _ _ _ _ _ Visit Here Ent _ _(reached_root _ _))as Enter.
split;[intros v V;exact(Sets _(Yn _ _ _ _ _ _ Enter V))|split].
+ intros v h a d V;exact(Codes _ h a d(Yn _ _ _ _ _ _ Enter V)).
+ intros v y h cell out V;exact(Witness _ y h cell out(Yn _ _ _ _ _ _ Enter V)).
Qed.

Definition YjNH:=Eval vm_compute in grow_preparation 14[strlit "increment_nonce"].
Definition Yctp f:=existsb(fun k=>bool_decide(f=k))YjNH.
Example nonce_avoids_evm:forallb(YaE Y4a Yctp)(functions guestAst)=true /\excludes_site Y4a Yctp nonce=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YjNR {F}(en t:state 64 F)written second r:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->Yh0 en written second ->
(forall x,reached nonce en getter x ->Ya7D getter x written second) ->
(forall x,reached nonce en commit x ->Ybpr x written second) ->
evaluate(nonce,en)=(r,t) ->Yaf r ->Yh0 t written second.
Proof.
intros M Base Order Pair Get Commit Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(YkQg en t rv(fun v=>Yh0 v written second)M Pair _ _ _ _ _ Run).
+ intros x z E;change(Yh0(Yl x)written second ->Yh0(Yl z)written second);now rewrite E.
+ intros x z v At Live E;exact(YgVU x z written second v(path_mapped _ _ _ _ M At)
(eq_trans(YOq _ _ _ _ At)Base)Order Live(Get x At)E).
+ intros x At(h & a & d & H & A & Cap & _);eauto.
+ intros x z h top At Live Fr.
refine(Yvn x z written second h top Live(table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr)
(table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr)
(table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi)Order).
+ intros x z v At Live E;exact(YfFN x z written second v(path_mapped _ _ _ _ M At)Order Live(Commit x At)E).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YamM(strlit "EvmErr")err(nonce,en)t Run)as(label & ex & v & At & -> & _).
pose proof(YaT _ _(proj1 nonce_avoids_evm)nonce en _ _(proj1 M)(proj2 nonce_avoids_evm)At)as Bad;discriminate Bad.
Qed.
End QaYK.

Module QcsK.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,Yo s hp /\YNS s tx hp.

Import QdI Qh5.
End QcsK.

Module Q83.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,Yo s hp /\YNS s tx hp.

Import QdI Qh5.
Import QaCk QeE Qcd QF6.
Lemma YeFF {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:
YZ s bs tx msg fence first owns ->Yo s h ->Yo t top ->
w2n h<=w2n top ->owns log YH ->List.In spec tx_rows ->
Yj s tx(record_offset spec)=Word dst ->Yadu s dst ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t h log ->
Yadu t dst.
Proof.
intros(hp & os & fs & ws & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _)H T Span Own Member Field Strong Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as <-.
destruct(Ybg s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(Addr:Yv q=dst)by(congruence).
pose proof(Strong hp q Hp Addr Rq)as Ready.
assert(After:YaM t top q).
{ eapply Yqf;[|exact Span].
apply(Yed s t hp q(conj Rq Ready)Dom Byte).
intros b len a Seg[Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base & Width & Wide & Live).
pose proof(Ycu _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold YS in Far;lia. }
intros p row Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as <-.
assert(row=q)by(apply(Ya6 t top top row q Item(proj1 After));congruence).
subst row;exact(proj2 After).
Qed.
End Q83.

Module QaVg.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,Yo s hp /\YNS s tx hp.

Import QcsK QdI.
Import Q83 QaCk QaLh.
Theorem YgQY {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbH bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->
~List.In(record_offset spec)[8;24;40;56] ->Yadu s dst ->Yb5(record_key_size spec)owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J & Cap) (Before & Bo & Arr & Tx & Floor)Member Off Slot Mut Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(YWF jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log YH)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YbIM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(Strong:Yadu en dst).
{ exact(YeFF s en bs tx msg fence first owns h top spec dst log(proj1 R)Ptr Top(proj1 Span)
Jown Member Slot Ready Dom Byte Write). }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(YeZa false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base(path_mapped _ _ _ _ Ms Visit)Ren Member Mut Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_ & RF & Cells).
split;[exact(YfV fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End QaVg.

Module QcYx.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH.
Import QGG Qdl QDy.
Import QazG QchI QaqP QaLe Qbe Qei Qag QaR Qba Qby Qah.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f || bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true /\
FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\
FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst arithmetic_reader.
Import QaHq QFG QaIJ QbXm QP5 Qa6L Qb9q QCH QaXO QapY QEF QBQ QBf.
End QcYx.

Module QaZ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qad Qae QbA Qap QZ QgW Qdl Qbc Qar Qaq Qcd QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ylmk {F}(s t:state 64 F)floor child a b buf ret :
code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=scratchStart ->
(forall r,r=a \/ r=b ->forall base len,YV r base len ->YS buf 64 base len) ->
YG child ->YeH s floor child a b ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->YeH t floor child a b.
Proof.
intros C Buf High ApartBuf(Low & End & _) (Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb)Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
destruct(Yjn s t buf ret C Buf ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia)Run)as(_ & W).
assert(P:forall r,(r=a \/ r=b) ->YaM s floor r ->YaM t floor r).
{ intros r Bound R;apply(Yed s t floor r R D Bt).
intros base len addr Seg(Lo & Hi);specialize(ApartBuf r Bound base len Seg);unfold YS in ApartBuf;apply W;lia. }
assert(H:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply W;right;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YeH;rewrite !H by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a(or_introl eq_refl)Ra)(conj(P b(or_intror eq_refl)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QaZ3.

Module QaDA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qad Qae QbA Qap QZ QgW Qdl Qbc Qar Qaq Qcd QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QbW QY QaR QtZ QbI QaI Qa9 Qaf.
Lemma YgxU {F}(s:state 64 F)bs tx msg fence first owns child floor a b:
YZ s bs tx msg fence first owns ->YeH s floor child a b ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
forall r,r=a \/ r=b ->forall buf count base len,owns buf count ->YV r base len ->YS buf count base len.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)C Ac St.

inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold Y8 in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yv a=Yv ?x=>set(account:=x)in * end.
lazymatch type of Pb with Yv b=Yv ?x=>set(storage:=x)in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(Ya6 s floor h a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Ya6 s floor h b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

intros r[->| ->]buf n base len Own Seg.
- rewrite Aeq in Seg;exact(proj2(proj1 Group account Ia)buf n base len Own Seg).
- rewrite Beq in Seg;exact(proj2(proj1 Group storage Ib)buf n base len Own Seg).
Qed.
Import QaZ3.
Theorem YjZX {F}(s t:state 64 F)bs tx msg fence first owns child floor a b buf ret :
YZ s bs tx msg fence first owns ->owns buf 64 ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
YG child ->YeH s floor child a b ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->YeH t floor child a b.
Proof.
intros Group Own Ac St C B Fr Rows Run.
pose proof Group as(h & os & fs & ws & Hp & Al & Limit & Bs & Tx & Fence & Top & First & Gb & Gt & Or & Tr & Wr & Gr & Unique & Bounds).
pose proof(Bounds buf 64 Own)as(_ & _ & End).
apply(Ylmk s t floor child a b buf ret C B);[change(w2n Yy)with scratchStart in Limit;lia| |exact Fr|exact Rows|exact Run].
intros r One base len Seg;exact(YgxU s bs tx msg fence first owns child floor a b Group Rows Ac St r One buf 64 base len Own Seg).
Qed.
End QaDA.

Module QaEG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qad Qae QbA Qap QZ QgW Qdl Qbc Qar Qaq Qcd QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbf QaR QaDA QnA Qge QaD Qa4 Qld.
Theorem Ygec {F}(s t:state 64 F)bs tx msg fence first owns child floor a b hp top log:
YZ s bs tx msg fence first owns ->Yo s hp ->owns log YH ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
YG child ->YeH s floor child a b ->w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->YPn s t hp top log ->YeH t hp child a b.
Proof.
intros Group Ptr Own Ac St(Low & End & Al)Rows Limit Dom Byte Frame.
pose proof(Yxf s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
pose proof Group as(h & os & fs & ws & H & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds log YH Own)as(_ & _ & LogEnd).
destruct At as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(P:forall r,(r=a \/ r=b) ->YaM s hp r ->YaM t hp r).
{ intros r One R;apply(Yed s t hp r R Dom Byte).
pose proof R as((Base & Width & Wide & Rep) & _);intros base len addr Seg(Lo & EndWord).
pose proof(Ycu s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
pose proof(YgxU s bs tx msg fence first owns child floor a b Group Rows Ac St r One log YH base len Own Seg)as Sep.
unfold YS in Sep;apply Frame;[left;lia|lia]. }
assert(C:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply Frame;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Hi,Limit;[right;lia|lia]. }
unfold YeH;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a(or_introl eq_refl)Ra)(conj(P b(or_intror eq_refl)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QaEG.

Module QaJQ.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import Qkp QyX.
Import QrK QaC.
Import Qe4 QfZ QnG Qasf Qad Qik Qdl Qbc QaK7.

Import Qge Q8d QbD.
Import Qay2 Qc0.
Import alignment.
Import Qie QbhS QG4.
Definition Ycqe:=Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]:prog 64.
Theorem YaDN {F} root(start s t:state 64 F)hp log tab key n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yx t=Yx s \/exists en fin rv next,reached root start(Yh guestFn_htab_del)en /\
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\
aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\YPn s en hp next log.
Proof.
intros M H Fit Bound J Cap T K N At Run.
destruct(YeCy root start s t hp log ret M H Fit Bound J Cap At Run)
as[Same|(z & last & next & Site & Pub & Frame & Al & Size & G & D & B & Mem & L)];[left;exact Same|right].
destruct(YaB journal_increment(Seq Ycqe(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in *.
assert(AtCall:reached root start Ycqe u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaB Ycqe _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),T,K in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached root start(Yh guestFn_htab_del)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key];split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]]. }
exists en,fin,rv,next;refine(conj SiteEn(conj Ev(conj Frame(conj eq_refl(conj eq_refl(conj Al(conj Size(conj _(conj D(conj B Mem)))))))))).
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End QaJQ.

Module QaXS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qad Qae QbA Qap QZ QgW Qdl Qbc Qar Qaq Qcd QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbf QaR QaDA QnA Qge QaD Qa4 Qld.
Import QaEG QQ QJ Qaf Qab Qaa Qac QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QaG QRu Qe0.
Section Journal.
Context {F}(s t:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(child tab hp log:word 64)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:YG child.
Hypothesis Group:YZ s bs tx msg fence first owns.
Hypothesis Ptr:Yo s hp.
Hypothesis Own:owns log YH.
Hypothesis Ac:Y8(memory s)child 168=Y8(memory s)msg 152.
Hypothesis St:Y8(memory s)child 176=Y8(memory s)msg 160.
Hypothesis J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Hypothesis Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)).
Hypothesis T:Ya s(strlit "t")tab.
Context(floor:word 64)(a b row:table_instance).
Hypothesis Seed:YeH s floor child a b.
Hypothesis Target:Yv row=tab.
Hypothesis Ready:Ybb s hp row.
Hypothesis ApartA:Yat(YV a)row.
Hypothesis ApartB:Yat(YV b)row.
Hypothesis ApartLog:Yat(fun p size=>p=log /\size=YH)row.
Local Lemma Yjk5:w2n hp<=w2n Yy /\w2n log+YH<=dimword 64.
Proof.
destruct Group as(h & os & fs & ws & H & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;pose proof(Bounds log YH Own)as(_ & _ & Bound);pose proof(w2n_lt hp);lia.
Qed.
Local Lemma YlSE en last rv top count:
mapped en ->Ya en(strlit "t")tab ->w2n hp<=w2n top<=w2n Yy ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord count) ->
memaddrs en=memaddrs s ->be en=be s ->YPn s en hp top log ->
((exists k v,Ya en(strlit "key")k /\Ya en(strlit "value")v /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),last)) \/
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),last)) ->YeH last hp child a b.
Proof.
intros Mapped Tab(Grow & Hi)G D B W E.
pose proof(Ygec s en bs tx msg fence first owns child floor a b hp top log Group Ptr Own Ac St Fr Seed Hi D B W)as R.
pose proof(Ycqk s en hp top log row Ready ApartLog Grow D B W)as Live.
assert(H:Yo en top)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
rewrite <-Target in Tab;exact(YgYb en last hp top child a b row rv R Fr Grow Live ApartA ApartB H Hi Mapped Tab E).
Qed.
Theorem YkeU key value:Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YeH t hp child a b.
Proof.
intros Key Value Run;destruct Yjk5 as(Fit & Bound).
destruct(YCk _ s s t hp log tab key value ret M Ptr Fit Bound J Cap T Key Value(reached_root _ _)Run)as(en & last & rv & top & n & At & E & Frame & _ & Tab & K & V & _ & Size & _ & G & D & B & W).
apply(Yb9E last t hp child a b(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)).
apply(YlSE en last rv top _(path_mapped _ _ _ _ M At)Tab Size G D B W);left;exists key,value;auto.
Qed.


End Journal.
End QaXS.

Module QcsL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qad Qae QbA Qap QZ QgW Qdl Qbc Qar Qaq Qcd QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbf QaR QaDA QnA Qge QaD Qa4 Qld.
Import QaEG QQ QJ Qaf Qab Qaa Qac QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QaG QRu Qe0.
Import QaXS QaO8 QGZ Qr3 QbW Qx2.


Section JournalEntry.
Context {F}(s t:state 64 F)(bs tx hp log buf msg fence first child tab kind:word 64)(outer:table_instance)(rows:list table_instance)(owns:word 64->N->Prop)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:YG child.
Hypothesis Group:YZ s bs tx msg fence first owns.
Hypothesis Tx:owns tx 72.
Hypothesis Log:owns log YH.
Hypothesis Reg:forall r,List.In r rows ->forall b n,YV r b n ->owns b n.
Hypothesis Dir:Ym1 s tx hp log buf outer rows.
Hypothesis Ac:Y8(memory s)child 168=Y8(memory s)msg 152.
Hypothesis St:Y8(memory s)child 176=Y8(memory s)msg 160.
Hypothesis Known:Yvx s tx(Yv outer)rows tab kind.
Hypothesis T:Ya s(strlit "t")tab.


End JournalEntry.
End QcsL.

Module QaYL.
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
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QbW QgW QaEY QbA.
Import QaR QnA QaqP Qab Qld.
Import QaYB.
Theorem Yiso {F}(start s t:state 64 F)bs tx msg fence first owns child ret:
mapped start ->reached(Yh guestFn_destroy_storage)start(Yh guestFn_htab_set)s ->
YZ s bs tx msg fence first owns ->YG child ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
YBQ s child -> evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YBQ t child.
Proof.
intros M Visit Group Fr Ac St(floor & a & b & Bound & Rows)Run.
pose proof Group as(hp & os & fs & ws & Ptr & Al & Lim & Bs & Tx & Fence & Top & First & Gb & Ts & O & T & W & Gr & Unique & Bounds).
destruct(YZb start s tx(proj1 M)Visit Ts)as(tab & addr & _ & Field & Tab & Key & Val).
pose proof(Yxf s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
exists hp,a,b;split;[exact Bound|].
apply(YgxQ s t bs tx msg fence first owns child hp a b transaction_fields(Build_record_table 24 52 56 32)tab addr(n2w 1)ret Group Ptr At Fr Ac St);[discriminate|unfold owner_rows,tx_rows;cbn;tauto|exact Field|exact(path_mapped _ _ _ _ M Visit)|exact Tab|exact Key|exact Val|exact Run].
Qed.
End QaYL.

Module QcYy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qei QJ Qac Qag Qbe Qaf QN QT.

Open Scope N_scope.

Local Definition set_body:=Yh guestFn_set_account.
Local Definition delete_storage_body:=Yh guestFn_destroy_storage.
Local Definition destroy_body:=Yh guestFn_destroy_account.
Local Definition commit_body:=Yh guestFn_modify_state_commit.

Local Definition account_writes f:bool:=
bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=
account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.

Local Example commit_control_checked:
checked_frame_control(fun _=>false)account_writes destroy_body=true /\
checked_frame_control(fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_leaf_declarations:
FLOOKUP Yi(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP Yi(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi evaluate.

Import Qld Qfo.
Section Rows.
Context {F}(s t:state 64 F)(child:word 64)(ret:panSem.v 64).
Local Abbreviation P:=(fun u:state 64 F=>YBQ u child).
Hypothesis C:code s=Yi.
Hypothesis Leaves:forall b en last rv,
(b=set_body \/ b=delete_storage_body) ->reached commit_body s b en ->evaluate(b,en)=(Some(panSem.Return rv),last) ->
P en ->P last.


End Rows.
End QcYy.

Module QcF8.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QsS QbGg Qbpf QCw QaDn QaLc.
Import QaS QacC QR6 QHF QaWM Qcm QG.
Import Qge QGG QazG Qie QGZ.
Import QbSx QaIJ Qcr7 Qcr8 QRu QwO.
Import QaJQ Qjo Qag.
Theorem YiH3 {F}(s t:state 64 F)tx hp log buf outer rows n tab addr ret:
mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+YH<=w2n tx ->
Ym1 s tx hp log buf outer rows ->Ybx7 s tx hp log outer rows n ->
Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->
Yvx s tx(Yv outer)rows tab hp ->YbeD s tx hp log outer rows ->
YzD(Yh guestFn_jdel)s log ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top c,w2n hp<=w2n top /\(c=n \/w2n c=w2n n+1) /\Ym1 t tx top log buf outer rows /\Ybx7 t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K Good(r & Target & Ready & Apart)U Run.
unfold Ya in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_ & _ & _ & _ & H & Fit & Log & Limit & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & BE & _).
destruct(YaDN _ s s t hp log(Yv r)addr n ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T K(proj1 Hist)(reached_root _ _)Run)
as[Same|(en & fin & rv & next & At & Ev & Exit & Te & Ke & Al & Size & G & Dom & Byte & Mem)].
- pose proof(f_equal snd Same:globals t=globals s)as Names;pose proof(f_equal fst Same:memory t=memory s)as Memory.
assert(Final:Yo t hp)by(unfold Yo;rewrite Names;exact H).
assert(Dt:Ym1 t tx hp log buf outer rows).
{ apply(Ybaz s t tx hp hp log buf outer rows D End Final(proj1(proj2(proj2(proj2 D))))ltac:(lia));[intros;rewrite Names;reflexivity|exact Domain|exact BE|intros;rewrite Memory;reflexivity]. }
destruct(Yesx true s t tx hp hp log buf outer rows n(Yv r)addr ret M End Low D Hist T K Good U Run Final ltac:(intros;rewrite Memory;reflexivity))as(c & Choice & Last).
exists hp,c;exact(conj(N.le_refl _) (conj Choice(conj Dt Last))).
- destruct(Yged s en tx hp next log buf outer rows(n+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir & Words).
assert(Re:Ybb en next r).
{ refine(Ycqk s en hp next log r Ready _(proj1 Size)Dom Byte Mem).
intros b len d k Own Seg;exact(Apart b len d k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YfWR en fin tx next log buf outer rows rv Dir Tx ltac:(lia)Low ltac:(lia)Me(ex_intro _ r(conj Te(conj Re Apart)))(or_intror Ev))as(top & Grow & Done & _).
pose proof(Ybay fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_ & _ & _ & _ & Ht & _).
assert(Word:forall a,YA tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(Yu7 en fin r next rv Re(proj1 Me)Te Ev).
intros(b & len & Seg & L & R);pose proof(Apart tx 72 b len(or_introl(or_introl(conj eq_refl eq_refl)))Seg)as Gap;unfold YS in Gap;unfold YA in Cell;lia. }
destruct(Yesx true s t tx hp top log buf outer rows n(Yv r)addr ret M End Low D Hist T K Good U Run Ht Word)as(c & Choice & Last).
exists top,c;split;[lia|exact(conj Choice(conj Dt Last))].
Qed.
End QcF8.

Module Qbwu.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QsS QbGg Qbpf QCw QaDn QaLc.
Import QaS QacC QR6 QHF QaWM Qcm QG.
Import Qge QGG QazG Qie QGZ.
Import QbSx QaIJ Qcr7 Qcr8 QRu QwO.
Import QaJQ Qjo Qag.
Import QchJ QcF8 QaO8 Qbnb Qbdd.
Import QbD.
Import list.

Lemma YaYE {F}(deleting:bool)(start s:state 64 F):
let body:=if deleting then Yh guestFn_jdel else Yh guestFn_jset in
code start=Yi ->reached QG.entry_call start body s ->
exists tab key,Ya s(strlit "t")tab /\Ya s(strlit "key")key /\
(deleting=false ->exists val,Ya s(strlit "value")val).
Proof.
intros body C At.
assert(Kind:body=Yh guestFn_jset \/body=Yh guestFn_jdel)by(destruct deleting;auto).
destruct(YksU start s body C Kind At)
as(k & f & x & xs & caller & ls & rt & Path & N & _ & (vs & Args & Lookup & Tick) & ->).
unfold journal_name in N;apply Bool.orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Path)in Lookup.
- assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as Ebody Els Ert;subst ls|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? V Rest3];subst.
inversion Rest3;subst.
destruct(Ye4 a(eq_sym A))as(tab & ->).
destruct(Ye4 b(eq_sym B))as(key & ->).
destruct(Ye4 c(eq_sym V))as(value & ->).
exists tab,key;split;[reflexivity|split;[reflexivity|intro;exists value;reflexivity]].
- assert(D:FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as BodyEq Els Ert;subst ls|discriminate Lookup].
assert(Del:deleting=true)by(destruct deleting;[reflexivity|discriminate BodyEq]).
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2;subst.
destruct(Ye4 a(eq_sym A))as(tab & ->).
destruct(Ye4 b(eq_sym B))as(key & ->).
exists tab,key;split;[reflexivity|split;[reflexivity|discriminate]].
Qed.
End Qbwu.

Module QcsM.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH Qah Qba.
Import QGG QC5 Qx8 Qav.
Import QaR QaYG QbX Qbm Qbb.

Import QGZ QaO Qage QaA QaD QaI QaT.

Import Qbdd Qaqq Qao.

Import QBQ Qbnb Qiw QP5 QaU QbD.
Import Qa6L QCH QaHq Qge Qj8 QrK.
Lemma Ygej {F}(s:state 64 F)f x xs ls rt:
code s=Yi ->journal_name f=true ->QJ.entry_call s f(x::xs)(Yh guestFn_jset)ls rt ->
f=strlit "jset" /\exists tab,Ya(set_locals ls(dec_clock s))(strlit "t")tab /\eval s x=Some(ValWord tab).
Proof.
intros C Name(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval s)(x::xs)=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s x)as[v|]eqn:E in Args;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)xs)as[tail|]in Args;[|discriminate Args];injection Args as <-.
unfold journal_name in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f;unfold lookup_code in Lookup;rewrite C in Lookup.
- assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool eqn:G in Lookup;[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in G as(_ & Types);apply bool_decide_spec in Types;inversion Types as[|a b aa bb Sh Rest];subst.
destruct(Ye4 v(eq_sym Sh))as(tab & ->);split;[reflexivity|exists tab;destruct tail as[|a[|b rest]];split;congruence || reflexivity].
- assert(D:FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;discriminate Lookup.
Qed.
End QcsM.

Module QcYz.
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
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[Ya5B off;key;value]).
End QcYz.

Module QaFD.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH.
Import QGG Qdl QDy.
Import QazG QchI QaqP QaLe Qbe Qei Qag QaR Qba Qby Qah.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Import QaHq QFG QaIJ QbXm QP5 Qa6L Qb9q QCH QaXO QapY QEF QBQ QBf.
Import QcYx QcsL QaYL QaDA Qld QgW QbA Qap.
Import QcYy Qaa QG.
Import alignment.
Import QsS Qim QGG QVu QnA.
Import QaY Qbl Qbg QcYz Qbdd Qid QaC Qol Qln Qat.
Import lemmas.
Definition YdnJ:prog 64:=panLang.Call(Some(None,None))(strlit "jset")[Ya5B 48;Var Local(strlit "h");Var Local(strlit "sl")].
Definition YcLH:prog 64:=Seq(Store(Var Local(strlit "sl"))(Var Local(strlit "code")))
(Seq(Store(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")))YdnJ).
Definition YG0:prog 64:=DecCall(strlit "sl")One(strlit "alloc")[Const(n2w 16)]YcLH.
Local Lemma Ybyy {F}(s t:state 64 F)de ve addr word:
eval s de=Some(ValWord addr) ->eval s ve=Some(ValWord word) ->evaluate(Store de ve,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall p,p<>addr ->memory t p=memory s p.
Proof.
intros D V E;pose proof(YaeB s t de ve addr(panSem.Word word)D V E)as W.
destruct(store_step de ve s t None E)as[(X & _)|(_ & d & v & m & _ & _ & _ & ->)];[discriminate X|exact(conj eq_refl(conj eq_refl W))].
Qed.
End QaFD.

Module QIP.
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
Import Qjy QO5 QyG.
Import Qep Qdu Qca.
Import Qld Qei Qfo QdF QoX Qah Qce.
Import QOw QAU Qjq QRN Qbg Qbl.
Import QbV QOU Qbw ProtectedGlobal Qa2 Qak.
Import Qad QOE Qwe Qbs Qav QZ Qae QgW QVu QnG Qbc QC3 QaI QJ QaJ.
Import lemmas.
Import extra.
Import Qa0 Qff Qee Q3z QbY Qw3 Qrn QaL QazG Qar Qa4 Qbf Qcd QeE QbA.
Import QoF.
Definition YiA:=match Yh guestFn_set_code with
|DecCall _ _ _ _(Seq _(DecCall _ _ _ _ updates))=>updates|_=>panLang.Skip end.
End QIP.

Module Q4O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ Qaf Qaa QQ QZ Qap Qld QaFD QIP Qcw Qoj QbN QU Qav Qwe Qei.
Import asm.
Import Q7W.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Y2U:exp 64:=Cmp Equal(Var Local(strlit "eq")) (panLang.Const(n2w 0)).
Definition YbEj:=match YiA with Seq _(DecCall _ _ _ _ body)=>body|_=>panLang.Skip end.
End Q4O.

Module QaKD.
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
Import Qjy QO5 QyG.
Import Qep Qdu Qca.
Import Qld Qei Qfo QdF QoX Qah Qce.
Import QOw QAU Qjq QRN Qbg Qbl.
Import QbV QOU Qbw ProtectedGlobal Qa2 Qak.
Import Qad QOE Qwe Qbs Qav QZ Qae QgW QVu QnG Qbc QC3 QaI QJ QaJ.
Import lemmas.
Import extra.
Import Qa6G Qid.

Definition YWT:prog 64:=Seq
(Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")])
(Seq(Store(increment(strlit "a")(n2w 48))(Var Local(strlit "h")))
(Seq(Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])(panLang.Return(Const(n2w 0))))).
End QaKD.

Module Q5R.
Import Base Classical.
Import words alignment.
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
Import Qjy QO5 QyG.
Import Qep Qdu Qca.
Import Qld Qei Qfo QdF QoX Qah Qce.
Import QOw QAU Qjq QRN Qbg Qbl.
Import QbV QOU Qbw ProtectedGlobal Qa2 Qak.
Import Qad QOE Qwe Qbs Qav QZ Qae QgW QVu QnG Qbc QC3 QaI QJ QaJ.
Import lemmas.
Import extra.
Import Qa6G Qid.

Import QaKD QawJ Qbo QaFD Qac Qoj.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgDh {F}(s t:state 64 F)hp hash ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->
evaluate(YWT,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached YWT s(Yh guestFn_modify_state_commit)en /\
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\
Ya en(strlit "a")hp /\table_heap_frame s en hp(Yaa hp(n2w 56)) /\
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yl t=Yl fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold YWT in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydl q rest s _ _(YlT q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child YWT s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(Yagt s u(strlit "a")hp M H Al Fit Copy)as(Au & End & _ & Fm & HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ylc(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydl q rest u _ _(YlT q eq_refl)Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybc u _ _ _ Au)).
destruct(QaFD.Ybyy u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(Yaa hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yo;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yq in Bound by(pose proof(w2n_lt Yy);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydl q rest v _ _(YlT q eq_refl)Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(YcW v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(YoG _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(Ylc(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(Ya0K s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(YbD key _(Ybw key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yaa hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem Yj9U {F}(s t:state 64 F)hp hash ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->
evaluate(YWT,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached YWT s(Yh guestFn_modify_state_commit)en /\
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\
Ya en(strlit "a")hp /\table_heap_frame s en hp(Yaa hp(n2w 56)) /\
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yl t=Yl fin.
Proof.
intros M HP Al Fit Hash Run;destruct(YgDh s t hp hash ret M HP Al Fit Hash Run)
as(en & fin & v & At & Key & A & Heap & Names & E & Last & _).
exists en,fin,v;auto 12.
Qed.

Import Qty QiB Qax Qf9.
End Q5R.

Module QaLO.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH.
Import QGG Qdl QDy.
Import QazG QchI QaqP QaLe Qbe Qei Qag QaR Qba Qby Qah.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Import QaHq QFG QaIJ QbXm QP5 Qa6L Qb9q QCH QaXO QapY QEF QBQ QBf.
Import QcYx QcsL QaYL QaDA Qld QgW QbA Qap.
Import QcYy Qaa QG.
Import alignment.
Import QsS Qim QGG QVu QnA.
Import QaY Qbl Qbg QcYz Qbdd Qid QaC Qol Qln Qat.
Import lemmas.
Import QaFD Qam QcsM Qbnb Qbs Qbo Qiu Qac.
Theorem Ybv0 {F}(s t:state 64 F)hp tx hash codeptr n:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
Ya s(strlit "h")hash ->Ya s(strlit "code")codeptr ->Ya s(strlit "code_len")n ->
evaluate(YG0,s)=(None,t) ->
exists en fin val tab,reached YG0 s(Yh guestFn_jset)en /\
Ya en(strlit "t")tab /\Ya en(strlit "key")hash /\Ya en(strlit "value")hp /\
Yj en tx 48=Word tab /\table_heap_frame s en hp(Yaa hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(Yh guestFn_jset,en)=(Some(panSem.Return val),fin) /\Yl t=Yl fin /\forall a,w2n Yy<=w2n a ->memory en a=memory s a.
Proof.
intros Ms H Fit Ts Hs Code Len Run;pose proof(reached_root YG0 s)as At.
destruct(Yhj _ _ _ _ _ s t Run)as(args & p & ls & sh & val & z & last & Args & Look & Al & Stores & ->).
change(Some[ValWord(n2w 16)]=Some args)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by(exact(YIA _ _ _ _ _ s _ Run)).
assert(Ent:QJ.entry_call s(strlit "alloc")[Const(n2w 16)]p ls sh)by(exists[ValWord(n2w 16)];auto).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdK en z(n2w 16)val(proj1 Ms)eq_refl Al)as(base & P & Size & Hi & -> & Mem & G)end.
change(Yo s base)in P;unfold Yo in H,P;rewrite H in P;injection P as <-;specialize(Size Fit);change(w2n hp+16<=w2n(Yaa hp(n2w 16)))in Size.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Al eq_refl eq_refl))as Start.
lazymatch type of Stores with evaluate(_,?entry)=_=>set(b:=entry)in * end.
assert(Sl:Ya b(strlit "sl")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:Ya b(strlit "code")codeptr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Code).
assert(Nb:Ya b(strlit "code_len")n)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(Ya3 _ _ _ _ Stores)as(u & S0 & Tail);destruct(Ya3 _ _ _ _ Tail)as(v & S8 & Put).
destruct(QaFD.Ybyy b u(Var Local(strlit "sl"))(Var Local(strlit "code"))hp codeptr Sl Cb S0)as(Lu & Gu & W0).
assert(Su:Ya u(strlit "sl")hp)by(unfold Ya;rewrite Lu;exact Sl).
assert(Nu:Ya u(strlit "code_len")n)by(unfold Ya;rewrite Lu;exact Nb).
destruct(QaFD.Ybyy u v(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")) (hp+n2w 8)%w n(Ybc _ _ _ _ Su)Nu S8)as(Lv & Gv & W8).
pose proof(reached_child _ _ _ _ _ _ Start(seq_right_run _ _ _ _ S0))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ S8))as Visit.
assert(Global:globals v=globals s |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 16))))by(rewrite Gv,Gu;exact G).
assert(Ptr:Yo v(Yaa hp(n2w 16)))by(unfold Yo;rewrite Global,FLOOKUP_UPDATE;reflexivity).
pose proof(Qbl.YbN _ _ _ _ Visit)as D.
pose proof(Qbg.reached_byte_order _ _ _ _ Visit)as B.
assert(Keep:forall addr,w2n addr+8<=w2n hp \/scratchStart<=w2n addr ->memory v addr=memory s addr).
{ intros addr Bound;rewrite W8,W0;[exact(f_equal(fun m=>m addr)Mem)|intro Eq;subst addr;change(w2n Yy)with scratchStart in Hi;lia|intro Eq;subst addr;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Hi;lia);change(w2n Yy)with scratchStart in Hi;lia]. }
destruct(YcW v last None _ _ Put)as(pc & env & rt & value & fin & EntJ & Body & Last & _).
pose proof(reached_child _ _ _ _ _ _ Visit(called_run _ _ _ _ _ _ _ EntJ))as Enter.
pose proof(YN _ _(proj1 Ms)_ _ Visit)as Cv.
assert(Fs:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
pose proof EntJ as(vs & Av & Lk & _);pose proof(Yai v _ _ _ _ _ _ _ _ Cv Fs Lk)as ->.
destruct(Ygej v(strlit "jset")(Ya5B 48)[Var Local(strlit "h");Var Local(strlit "sl")]env rt Cv eq_refl EntJ)as(_ & tab & Tab & Tv).
assert(Hv:Ya v(strlit "h")hash).
{ unfold Ya;rewrite Lv,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hs. }
assert(Sv:Ya v(strlit "sl")hp)by(unfold Ya;rewrite Lv;exact Su).
change(extra.OPT_MMAP(eval v)[Ya5B 48;Var Local(strlit "h");Var Local(strlit "sl")]=Some vs)in Av.
cbn[extra.OPT_MMAP]in Av;rewrite Tv in Av;cbn[eval]in Av;rewrite Hv,Sv in Av;injection Av as <-.
unfold lookup_code in Lk;rewrite Cv,Fs in Lk;destruct(_&&_)%bool in Lk;[injection Lk as <- <-|discriminate Lk].
assert(TvName:FLOOKUP(globals v)(strlit "ts")=Some(ValWord tx))by(rewrite Global,FLOOKUP_UPDATE;exact Ts).
pose proof(YeGq v tx 48 tab TvName Tv)as Slot.
eexists;exists fin,value,tab;refine(conj Enter(conj Tab(conj eq_refl(conj eq_refl(conj(proj2 Slot)(conj _(conj _(conj Body(conj Last _))))))))).
- constructor;[exact H|exact Ptr|apply Ymq|lia| | |exact D|exact B|intros;apply Keep;auto];lazymatch goal with |- _=FLOOKUP(globals s)?k=>change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;reflexivity end.
- intros k Ne;change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;apply Keep;right;exact High.
Qed.

Theorem Yj9X {F}(s t:state 64 F)hp tx hash codeptr n:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
Ya s(strlit "h")hash ->Ya s(strlit "code")codeptr ->Ya s(strlit "code_len")n ->
evaluate(YG0,s)=(None,t) ->
exists en fin val tab,reached YG0 s(Yh guestFn_jset)en /\
Ya en(strlit "t")tab /\Ya en(strlit "key")hash /\Ya en(strlit "value")hp /\
Yj en tx 48=Word tab /\table_heap_frame s en hp(Yaa hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(Yh guestFn_jset,en)=(Some(panSem.Return val),fin) /\Yl t=Yl fin.
Proof.
intros M HP Max Ts Hash Code Len Run;destruct(Ybv0 s t hp tx hash codeptr n M HP Max Ts Hash Code Len Run)
as(en & fin & v & tab & V & T & K & N & Slot & Heap & Names & E & Last & _).
exists en,fin,v,tab;auto 12.
Qed.
End QaLO.

Module QaPd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ Qaf Qaa QQ QZ Qap Qld QaFD QIP Qcw Qoj QbN QU Qav Qwe Qei.
Import asm.
Import Q7W.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q4O Q5R QaLO Qbo Qac QY Qoj QU Qab Qae Qad QZ QaKD.
Open Scope N_scope.
Section Updates.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=YiA.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp /\alignment.aligned 3 hp /\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem Yb6p t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y2U YG0 panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]YbEj).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(Ydl g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root YiA s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(YpI _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s YG0 s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y2U YG0 panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(Yj9X s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back).
apply(Same fin u Back).
exact(Publish x fin v tab hp(Yn _ _ _ _ _ _ Site Visit)T K Val Slot
(Transfer s x _ _ M Fm ltac:(intros k[<-|[<-|[]]];apply G;discriminate)Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)
by(intros key K;unfold Ya;rewrite(Ylc(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ylc(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)
by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(Yj9U c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back).
eapply(Same fin);[exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (Yn _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Pc)Exec).
Qed.
End Updates.
End QaPd.

Module QaTa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi QgM Qcd QbI QaV Qm7 QVI Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qmy QhU QaG QmD Qag Qac QlG QN QJ Qk2 Qe0 Qaf.
Import lemmas.
Import QarM Qbm Qa9 QaI QaO QaT Qaqq Qm7 Qpp QtS Qcr.

Import QYx QbO QcA QiB QaN Qcu Qao QqG QfC Qf1 QaS Qdw Qax Qbi Qf9 Qis Qa3 Qab Qaa QJ.

Import QIr QcU QcT Qge QaD QTq Qas QZ QdI QW1 QaA QY Qbe QbC Qdp QaR.

Import QaVg Q83 QaCk QaPd QIP Qbo QaYK QaS9.
Local Abbreviation publish:=(Yh guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Example publish_frontier_checks:YjK[]publish=true /\YhO publish=true /\
excludes_site YlV Yl9 publish=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition YkjZ {F}(en:state 64 F)written second tx dst key:=
forall hp a d,Yo en hp ->YdC en hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yadu en dst /\Yb5 32 owns key /\
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
Ybt en log /\YbH bs tx log bo arr floor /\w2n log+YH<=w2n written /\
forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,
YV row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.




Import QaRP Q6t Qac QaDz.
End QaTa.

Module Q58.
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
Import Qjy QO5 QyG.
Import Qep Qdu Qca.
Import Qld Qei Qfo QdF QoX Qah Qce.
Import QOw QAU Qjq QRN Qbg Qbl.
Import QbV QOU Qbw ProtectedGlobal Qa2 Qak.
Import Qad QOE Qwe Qbs Qav QZ Qae QgW QVu QnG Qbc QC3 QaI QJ QaJ.
Import lemmas.
Import extra.
Import Qa0 Qff Qee Q3z QbY Qw3 Qrn QaL QazG Qar Qa4 Qbf Qcd QeE QbA.
Import QoF.
Import QIP Qac QbM.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key(preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Lemma Yb15 {F} (s t:state 64 F)src len dst st pad out n a:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
pose proof(w2n_lt a)as Room.
apply(YbmN s t src len dst st pad out n C St Pad D L As Ap ltac:(lia)ltac:(lia)Fit E(Yij a(memory s a))).
- unfold YxZ,Yh8,YnM;cbn[Yij cells];destruct Ro;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.

Theorem YgDi {F}(s t:state 64 F)hp n st pad frontier ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "code_len")n ->YbY s st pad frontier ->
evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(Yh guestFn_set_code)s YiA en /\
Ya en(strlit "h")hp /\Ya en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
Yo en(Yaa hp(n2w 32)) /\w2n hp+32<=w2n(Yaa hp(n2w 32))<=w2n Yy /\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(YiA,en)=(Some(panSem.Return ret),fin) /\Qac.Yl t=Qac.Yl fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdK en z(n2w 32)val(proj1 M)eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(Yo s p)in P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(Ydl q rest c last ret(YlT q eq_refl)Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:YbY c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold YbY;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(YcW c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(YN _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YNZ(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbD k _(@Ybw F k 6)deposit_hash_statement(All k K)c u None(YN _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yo;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(Yb15 c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YN _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yy);lia.
Qed.

Theorem YdMb {F}(s t:state 64 F)hp n st pad frontier ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "code_len")n ->YbY s st pad frontier ->
evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(Yh guestFn_set_code)s YiA en /\
Ya en(strlit "h")hp /\Ya en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
Yo en(Yaa hp(n2w 32)) /\w2n hp+32<=w2n(Yaa hp(n2w 32))<=w2n Yy /\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a) /\
evaluate(YiA,en)=(Some(panSem.Return ret),fin) /\Qac.Yl t=Qac.Yl fin.
Proof.
intros M HP Max Narg Layout Run.
destruct(YgDi s t hp n st pad frontier ret M HP Max Narg Layout Run)
as(en & fin & Hit & Hash & Len & Names & Ptr & Room & Keys & Dom & Byte & Mem & Updates & Last).
exists en,fin;refine(conj Hit(conj Hash(conj Len(conj Names(conj Ptr(conj Room(conj Keys(conj Dom(conj Byte(conj _(conj Updates Last))))))))))).
intros addr Low Bound;exact(Mem addr Low(or_introl Bound)).
Qed.
End Q58.

Module Q2p.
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
Import QT QN QJ Qax Qae QbY Qan QG Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbi Qjr QbY Qau QhQ Qpq Qjv.
Import Qiq QcL Qai Qaw QbG Qct Qf9.
Local Definition code_mark(p:prog 64):=match p with
|DecCall k _ f _(Seq(panLang.Call _ name _)_)=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256")
|_=>false end.
Example early_set_code_exclusion:forallb(YaE code_mark YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye8E {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site code_mark YIr a=true ->code_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_set_code_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Ylf4 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
code_mark p=true ->reached QG.entry_call s p u ->
YbY u Yc3 Yc2 YF.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ye8E Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ye8E Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ye8E YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge p u T3).
Qed.


Corollary Yabk {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s(Yh guestFn_set_code)u ->
YbY u Yc3 Yc2 YF.
Proof. intros M B Site;exact(Ylf4 s u(Yh guestFn_set_code)M B eq_refl Site). Qed.
End Q2p.

Module QaXT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.
Import QaNp Qbo QaS9 QaRP Qjb QVI.

Import QaTa QIP Q58 Q2p QbY Qan Qjr Qpq Qjv.
Local Abbreviation Yrq:=(Yh guestFn_set_code).
Definition code_family:=Eval vm_compute in grow_preparation 14[strlit "set_code"].
Definition code_member f:=existsb(fun k=>bool_decide(f=k))code_family.
Example code_avoids_evm:forallb(YaE Y4a code_member)(functions guestAst)=true /\excludes_site Y4a code_member Yrq=true.
Proof. vm_compute;split;reflexivity. Qed.
End QaXT.

Module QbOn.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaDz QaS9 Qwt Qab QQ QJ Qaf Qaa Qao Qd1 Qis Qqw Qag Qac Qbe Qcv QhN QaV Qcr QU QN QT Qbw Qa3.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only YeM bodyof.

Section Query.
Context {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Definition YeUW(allow:funname->bool):=
forall site f xs u b ls rt o t,allow f=true ->reached root en site u ->YJ site f xs ->
QJ.entry_call u f xs b ls rt ->P u ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->
Yaf o ->P t.
Theorem YkBt depth:
mapped en ->(forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
YeUW YblV ->YeUW(query_check depth).
Proof.
intros M Same Leaves;induction depth as[|depth IH];[exact Leaves|].
intros q f xs u b ls rt o t Ch At Here Ent Inv Ev Good.
destruct(Ygru depth f Ch)as[Leaf|Desc];[exact(Leaves q f xs u b ls rt o t Leaf At Here Ent Inv Ev Good)|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Ent)as Id;rewrite <-Id in Desc.
pose proof(YQa _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as Full.
set(e:=set_locals ls(dec_clock u))in *;assert(Me:mapped e)by exact Mu.
refine(YEG b e P Yk6(query_check depth)Me(fun x y _=>Same x y)_ _ Desc o t
(Same u e eq_refl eq_refl eq_refl Inv)Ev ltac:(destruct o;[exact Good|contradiction])).
- intros site Check x r z Path Live Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same x z(Ydf no_reads YgZ site Check x z r(YcV _ _ _ _(proj1 Me)Path)Run)D B Live).
- intros site g args Allow Call x body loc sh r z Path Live Enter Run Flow.
exact(IH site g args x body loc sh r z Allow(Yn _ _ _ _ _ _ Full(Yac _ _ _ _ Path))
Call Enter Live Run Flow).
Qed.
End Query.
End QbOn.

Module QbGx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagx Qat8 Qzv QDi Qbx Qaq Qa4 QZ QU QaB Qae QY Qar QJ Qaf QG QQ QrW Qauq Qis Qa3 Qdq QiM Qao0 QaV QN QT.
Import Qad Qao Q6t Qk2 Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Ydwz {F}(s t:state 64 F)written second hp tab:
Yh0 s written second ->Yo s hp ->w2n written<=w2n second ->
(tab=written \/tab=second) ->
(forall c,w2n written<=w2n c ->w2n c+8<=w2n hp ->memory t c=memory s c) ->
Ywy t tab=Ywy s tab.
Proof.
intros(h & a & d & H & A & Cap & G)P Order Which Keep.
unfold Yo in H,P;rewrite H in P;injection P as <-.
assert(Span:forall r,List.In r[auth_row written a;auth_row second d] ->w2n(Yv r)+88<=w2n h).
{ intros r I;exact(proj2(Yc1 s h r(Yv r)88(proj1(proj1 G r I))(or_introl(conj eq_refl eq_refl)))). }
assert(Range:w2n written<=w2n tab /\w2n tab+88<=w2n h).
{ destruct Which as[->| ->];split;try lia;[exact(Span _(or_introl eq_refl))|exact(Span _(or_intror(or_introl eq_refl)))]. }
apply YbT4;unfold Yj;apply Keep;
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.

Theorem YkAE {F}(start parent gate:state 64 F)site xs written second tab:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->
lreach Ycy parent Yjc gate ->Ya gate(strlit "written")written ->
FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->YJ site(strlit "recover_authority")xs ->
w2n written<=w2n second ->(tab=written \/tab=second) ->
forall u b ls rt o t,lreach Yjc gate site u ->Yh0 u written second ->
QJ.entry_call u(strlit "recover_authority")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yaf o ->
Ywy t tab=Ywy u tab.
Proof.
intros M Base Root Pre W Zero Here Order Which u b ls rt o t At Pair Ent E Good.
pose proof Pair as(hp & a & d & Ptr & _).
exact(Ydwz u t written second hp tab Pair Ptr Order Which
(YeX7 start parent gate site xs written second M Base Root Pre W Zero Here
u b ls rt o t hp At Ent Pair Ptr E Good)).
Qed.

Import Qb3b Qat7 Q6G Qagk Qqw Qd1 Qis Qbe Qag Qac Qcv QXd QYx QhN.

Theorem Yk5t {F}(start parent gate before chosen:state 64 F)written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->
lreach Ycy parent Yjc gate ->Ya gate(strlit "written")written ->
FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->lreach Yjc gate YB0 before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->Yh0 before written second ->
Ya before(strlit "authority")(n2w 0) ->evaluate(YB0,before)=(None,chosen) ->
Ya chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site f xs u b ls rt o t,(f=strlit "warm_address" \/f=strlit "validate_authorization_checks") ->
lreach YB0 before site u ->YJ site f xs ->Yh0 u written second ->
QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yaf o ->
Yh0 t written second /\Ywy t tab=Ywy u tab) ->
Yh0 chosen written second /\Ywy chosen tab<=w2n key.
Proof.
intros M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos Other.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose proof(path_mapped _ _ _ _ Mg(Yac _ _ _ _ Select))as Mb.
set(P:=fun x:state 64 F=>Yh0 x written second /\Ywy x tab=Ywy before tab).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq Dom Byte(Rows & End);split;[exact(YWj x y written second Order Eq Dom Byte Rows)|].
rewrite <-End;apply YbT4;unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Final:P chosen).
{ refine(YEG YB0 before P Yk6 Ycau Mb(fun x y _=>Same x y)_ _ selector_end_quote
None chosen(conj Pair eq_refl)Run Logic.I).
- intros q Leaf x o z Here Live Ev Good;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(Same x z(Ydf no_reads YgZ q Leaf x z o(YcV _ _ _ _(proj1 Mb)Here)Ev)D B Live).
- intros q f xs Write Here x b ls rt o z Path(Rows & End)Ent E Good.
unfold Ycau in Write;apply existsb_exists in Write as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|In].
+ pose proof(Yqt _ _ _ _ _ _ Select Path)as Full.
split;[|rewrite <-End;exact(YkAE start parent gate q xs written second tab M Base Root Pre W Zero Here
Order Which x b ls rt o z Full Rows Ent E Good)].
exact(YgPJ _ gate q xs written second Mg(eq_trans(YOq _ _ _ _ Gate)Base)Order
(YeX7 start parent gate q xs written second M Base Root Pre W Zero Here)x b ls rt o z Full Rows Ent E Good).
+ assert(Kind:g=strlit "warm_address" \/g=strlit "validate_authorization_checks")by(destruct In as[<-|[<-|[]]];auto).
destruct(Other q g xs x b ls rt o z Kind Path Here Rows Ent E Good)as(Rows' & Keep);exact(conj Rows'(eq_trans Keep End)). }
destruct Final as(Final & End);exact(conj Final(Yk5s before chosen written second tab key Mb Pair Which K0 Run K Pos End)).
Qed.
End QbGx.

Module QbOo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qagx Qzv QDi Qbx Qad Qao QJ Qaf QT QN Q6t QQ Qis Qa3 Qao1 QasM Qcr Qab QbW Qcb Qar QcV Qk2 Qa4 Qaq Qdk QaV Qiu Qqw QrW QU Qaa Qe0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YcQJ {F}(s t:state 64 F)hp top r:
Yay s hp r ->Yay t top r ->
Ywy t(Yv r)=Ywy s(Yv r).
Proof.
intros R T;unfold Ywy;rewrite(Yqh _ _ _(YaO _ _ _ R)),
(Yqh _ _ _(YaO _ _ _ T));reflexivity.
Qed.

Theorem YlJZ {F}(parent gate:state 64 F)written second site xs tab:
mapped parent ->lreach Ycy parent Yjc gate ->YaSF parent ->
Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->(tab=written \/tab=second) ->
YJ site(strlit "warm_address")xs ->
forall u b ls rt o t,lreach Yjc gate site u ->Yh0 u written second ->
QJ.entry_call u(strlit "warm_address")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->
Yaf o ->Yh0 t written second /\Ywy t tab=Ywy u tab.
Proof.
intros M Prefix Reg W S Which Here u b ls rt o t Path(hp & a & d & H & A & Cap & G)Ent E Good.
pose proof(Yac _ _ _ _(Yqt _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Ent)as Id.
change(b=Yh guestFn_warm_address)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
destruct(Reg site u xs _ ls rt At Here Ent)as(h & child & warm & Ptr & Max & Ev & Slot & Ready & Peers).
change(Yo u h)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ge:YdC e hp(Yr7 Yl3 written)[auth_row written a;auth_row second d]).
{ apply(YwA u e hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(Yhnz e t child warm hp written second a d o Mu Ev Slot Ready H A Cap Ge
(Peers gate written second a d Prefix Path W S G)E Good)as(top & Pt & Al & Size & New).
split;[exists top,a,d;auto|].
destruct Which as[->| ->].
- exact(YcQJ u t hp top _(proj1(proj1 G _(or_introl eq_refl)))(proj1(proj1 New _(or_introl eq_refl)))).
- exact(YcQJ u t hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))).
Qed.

Import SourceSemantics Parameters.
Import QG QbGx QXd Qagk Qdq QiM.
Theorem Yk5u {F}(start parent gate before chosen:state 64 F)written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->
lreach Ycy parent Yjc gate ->YaSF parent ->Ya gate(strlit "written")written ->
Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->lreach Yjc gate YB0 before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->Yh0 before written second ->
Ya before(strlit "authority")(n2w 0) ->evaluate(YB0,before)=(None,chosen) ->
Ya chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site xs u b ls rt o t,
lreach YB0 before site u ->YJ site(strlit "validate_authorization_checks")xs ->Yh0 u written second ->
QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yaf o ->
Yh0 t written second /\Ywy t tab=Ywy u tab) ->
Yh0 chosen written second /\Ywy chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Validate.
refine(Yk5t start parent gate before chosen written second tab key M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos _).
intros site f xs u b ls rt o t[->| ->]At Here Rows Ent E Good.
- exact(YlJZ parent gate written second site xs tab(path_mapped _ _ _ _ M Root)Pre Reg W S Which Here
u b ls rt o t(Yqt _ _ _ _ _ _ Select At)Rows Ent E Good).
- exact(Validate site xs u b ls rt o t At Here Rows Ent E Good).
Qed.
End QbOo.

Module QbSV.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qd1 Qbv Qdf Qh2 QJ Qaf Qao Qbr Qag QN Qa3 Qf2 QaV QCx.


Open Scope N_scope.
Import Qis QQ Qab Qaa Qbg.
Local Opaque evaluate Yi.


Import QakU.
Theorem YeIi {F} root(start:state 64 F)(P:state 64 F->Prop)mark leaf allow:
mapped start ->
(forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->ProofBatch0063.Qis.YvX root start P q) ->
(forall q f xs,mark q=false ->allow f=true ->YJ q f xs ->Yha root start P q f xs) ->
before_setter mark leaf allow root=true ->forall q t,P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u /\be u=be start /\P u /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y Eq(u & Mu & B & Pu & E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u & Mu & B & Pu & E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
intros q t Init Path Hit;pose proof(Yac _ _ _ _ Path)as Re.
apply(Get t(path_mapped _ _ _ _ M Re)(reached_byte_order _ _ _ _ Re)).
refine(YfuD mark leaf allow root start Lift Same _ _ root Check start q t(lr0 _ _) (Pack start M eq_refl Init)Path Hit).
- intros node Ok x r z At Live E Flow;pose proof(Yac _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z(YP _ _ _ _ E Mx)(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves node Ok x r z At(Get x Mx B Live)E Flow).
- intros node f xs Off Ok Here x body ls rt r z At Live En E Flow;pose proof(Yac _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))
(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls node f xs Off Ok Here x body ls rt r z At(Get x Mx B Live)En E Flow).
Qed.
End QbSV.

Module QbSW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.

Import QVI QbOn Qagx QbGx QbOo.
Lemma Ykl3 {F}(s t:state 64 F)f args body ls rt r written second tab:
mapped s ->w2n written<=w2n second ->(tab=written \/tab=second) ->YblV f=true ->
QJ.entry_call s f args body ls rt ->Ya7D body(set_locals ls(dec_clock s))written second ->
Yh0 s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
Ywy t tab=Ywy s tab.
Proof.
intros M Order Which Leaf Enter(Sets & Codes & Witness)Pair Run Good.
pose proof(entry_body _ _ _ _ _ _(proj1 M)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in *.
pose proof Pair as(hp & a & d & H & A & Cap & G).
assert(Ge:YdC e hp(Yr7 Yl3 written)[auth_row written a;auth_row second d]).
{ apply(YwA s e hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
assert(Fixed:forall top,YdC t top(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
Ywy t tab=Ywy s tab).
{ intros top New;destruct Which as[->| ->].
- exact(YcQJ s t hp top _(proj1(proj1 G _(or_introl eq_refl)))(proj1(proj1 New _(or_introl eq_refl)))).
- exact(YcQJ s t hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))). }
unfold YblV in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(YbP 8 f Reader _ _ _ _ Look e t r(proj1 M)Run)as Data.
apply YbT4;unfold Yj;rewrite(f_equal fst Data:memory t=memory e);reflexivity.
- apply bool_decide_spec in Empty;subst f;rewrite YfmV in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
+ refine(Ydwz s t written second hp tab Pair H Order Which _).
intros c L U;exact(YXs e t hp rv M H Cap Run c ltac:(lia)).
+ change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YamM(strlit "EvmErr")err _ _ Run)as(label & ex & v & At & -> & _).
pose proof(YaT Y4a Yos dispatch_nonfee_closed(Yh guestFn_acct_empty)e(Raise(strlit "EvmErr")ex)v(proj1 M)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
- unfold YeUV in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+ apply bool_decide_spec in Setter;subst f;rewrite Yf8v in Id;subst body.
destruct(Yg5c s t args _ ls rt r written second hp a d M Order H A Cap G Enter(Sets e(reached_root _ _))Run Good)
as(top & _ & _ & _ & New);exact(Fixed top New).
+ apply bool_decide_spec in Code;subst f;rewrite YcRT in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
* destruct(Yeit e t hp written second a d rv M Order H A Cap Ge(Codes e hp a d(reached_root _ _)H Ge)Run)
as(top & _ & _ & _ & New);exact(Fixed top New).
* change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YamM(strlit "EvmErr")err _ _ Run)as(label & ex & v & At & -> & _).
pose proof(YaT Y4a Yos dispatch_nonfee_closed(Yh guestFn_get_code)e(Raise(strlit "EvmErr")ex)v(proj1 M)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
+ apply bool_decide_spec in Ws;subst f;rewrite YhsC in Id;subst body.
refine(Ydwz s t written second hp tab Pair H Order Which _).
intros c L U;exact(Witness e t hp c r(reached_root _ _)(ex_intro _ hp(ex_intro _ a(ex_intro _ d(conj H(conj A(conj Cap Ge))))))H L U Run Good).
Qed.

Import QaS9.
Theorem YeUU {F} root(en t:state 64 F)written second tab depth r:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->(tab=written \/tab=second) ->
YeM Yk6(query_check depth)root=true ->Ya7D root en written second ->
Yh0 en written second ->evaluate(root,en)=(r,t) ->Yaf r ->
Yh0 t written second /\Ywy t tab=Ywy en tab.
Proof.
intros M Base Order Which Check Layout Pair Run Good.
set(P:=fun x:state 64 F=>Yh0 x written second /\Ywy x tab=Ywy en tab).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows & End);split;[exact(YWj x y written second Order Data Dom Byte Rows)|].
rewrite <-End;apply YbT4;unfold Yj;now rewrite(f_equal fst Data:memory y=memory x). }
assert(Leaves:YeUW root en P YblV).
{ intros q f xs u b ls rt o z Leaf At Here Ent(Rows & End)E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(YQa _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as V.
assert(Sub:Ya7D b(set_locals ls(dec_clock u))written second).
{ destruct Layout as(Sets & Codes & Witness);split;[|split].
- intros x X;exact(Sets _(Yn _ _ _ _ _ _ V X)).
- intros x h a d X;exact(Codes _ h a d(Yn _ _ _ _ _ _ V X)).
- intros x y h c o' X;exact(Witness _ y h c o'(Yn _ _ _ _ _ _ V X)). }
split;[exact(YgJl u z f xs b ls rt o written second Mu(eq_trans(YOq _ _ _ _ At)Base)
Order Leaf Ent Sub Rows E Flow)|].
exact(eq_trans(Ykl3 u z f xs b ls rt o written second tab Mu Order Which Leaf Ent Sub Rows E Flow)End). }
refine(YEG root en P Yk6(query_check depth)M(fun x y _=>Same x y)_ _ Check r t
(conj Pair eq_refl)Run ltac:(destruct r;[exact Good|contradiction])).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(Ydf no_reads YgZ q Leaf x z o(YcV _ _ _ _(proj1 M)Path)E)D B Live).
- intros q f xs Allow Here x b ls rt o z Path Live Ent E Flow.
exact(YkBt root en P depth M Same Leaves q f xs x b ls rt o z Allow
(Yac _ _ _ _ Path)Here Ent Live E Flow).
Qed.

Example validate_end_quote:YeM Yk6(query_check 5)(Yh guestFn_validate_authorization_checks)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qagk QbGw Qs1 QbK QvL Qaw.
Theorem YkEs {F}(start parent gate before chosen:state 64 F)written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->
lreach Ycy parent Yjc gate ->YaSF parent ->Ya gate(strlit "written")written ->
Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->lreach Yjc gate YB0 before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->Yh0 before written second ->
Ya before(strlit "authority")(n2w 0) ->evaluate(YB0,before)=(None,chosen) ->
Ya chosen(strlit "authority")key ->key<>n2w 0 ->
(forall k,List.In k YyV ->Yhq start k) ->
(forall v,reached Ycy parent Yvd v ->Y7 v) ->
(forall site xs u b ls rt,lreach YB0 before site u ->YJ site(strlit "validate_authorization_checks")xs ->
QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
Yb8z b(set_locals ls(dec_clock u))written second) ->
Yh0 chosen written second /\Ywy chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Constants Arena Validate.
refine(Yk5u start parent gate before chosen written second tab key M Base Root Pre Reg W S Zero Select
Order Which Pair K0 Run K Pos _).
intros site xs u b ls rt o t Path Here Rows Ent E Good.
pose proof(Yac _ _ _ _(Yqt _ _ _ _ _ _ Select Path))as At.
pose proof(YQa _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as V.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)At))as U.
pose proof(entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ U)Ent)as Id.
pose proof(YcwY start parent gate _ written second(strlit "validate_authorization_checks")b M Base Root Constants Arena Pre W V
ltac:(change(account_query(strlit "validate_authorization_checks")=true);vm_compute;reflexivity)Id
(Validate site xs u b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "validate_authorization_checks")=Yh guestFn_validate_authorization_checks)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
exact(YeUU _(set_locals ls(dec_clock u))t written second tab 5 o(path_mapped _ _ _ _ M U)
(eq_trans(YOq _ _ _ _ U)Base)Order Which validate_end_quote Layout
(YWj u _ written second Order eq_refl eq_refl eq_refl Rows)E Good).
Qed.
End QbSW.

Module QbSX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.

Import Qaur QbGx Qagx.
Theorem YesS {F}(en gate:state 64 F)ev written second tab site f xs:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach Ycy en Yjc gate ->
w2n written<=w2n second ->(tab=written \/tab=second) ->Yps f=true ->
forall u b ls rt r t,lreach Yjc gate site u ->Yh0 u written second ->
QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->
Yh0 t written second /\Ywy t tab=Ywy u tab.
Proof.
intros M Ev Low Room Prefix Order Which Fee u b ls rt r t Path Pair Enter Run.
pose proof(Yac _ _ _ _(Yqt _ _ _ _ _ _ Prefix Path))as At.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 M)delegation_keeps_active At))as G.
assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(Yzm _ _ charge_heap_check _ _ _ _ _ _ C Enter Member)as Stable.
pose proof(Yao _ _ charge_heap_check(_,set_locals ls(dec_clock u))C Stable _ _ Run)as HPtr.
pose proof Pair as(hp & a & d & Ptr & Al & Max & _).
assert(Top:Yo t hp)by(unfold Yo;rewrite HPtr;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Keep:forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell).
{ intros cell _ Below.
assert(Away:forall i,List.In i[64;72;184;192] ->cell<>(ev+n2w i)%w).
{ intros i In Eq;assert(Small:i<280)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
subst cell;rewrite Yq in Below by lia;change(w2n hp<=scratchStart)in Max;lia. }
pose proof(YSz u f xs b ls rt ev cell C(eq_trans G Ev)Away Fee Enter)as Safe.
exact(YgH b(set_locals ls(dec_clock u))cell C Safe(_,set_locals ls(dec_clock u))(reached_root _ _)(checked_callee u f xs b ls rt C Enter)_ _ Run). }
split;[exact(Yvn u t written second hp hp Pair Ptr Top Al ltac:(lia)D B Keep Order)|
exact(Ydwz u t written second hp tab Pair Ptr Order Which Keep)].
Qed.
End QbSX.

Module Qcij.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.

Import QVI QbOn Qagx QbGx QbOo.

Import QbSV QbSW Qagk QakU QbSX QbGw Qs1 QbK QvL Qaw.
Example account_exists_end_quote:YeM Yk6(query_check 5)(Yh guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yhsy {F}(start parent gate chosen u:state 64 F)ev written second site(key:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach Ycy parent Yjc gate ->Ya gate(strlit "written")written ->
lreach Yjc gate YiC chosen ->w2n written<=w2n second ->
Yh0 chosen written second ->Ywy chosen written<=w2n key ->
lreach YiC chosen site u ->Ybgc(strlit "written")site=true ->
(forall k,List.In k YyV ->Yhq start k) ->
(forall v,reached Ycy parent Yvd v ->Y7 v) ->
(forall q xs x b ls rt,lreach YiC chosen q x ->YJ q(strlit "account_exists")xs ->
QJ.entry_call x(strlit "account_exists")xs b ls rt ->Yb8z b(set_locals ls(dec_clock x))written second) ->
Yh0 u written second /\Ywy u written<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W Suffix Order Pair Bound Site Hit Constants Arena Reg.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as Gate.
pose proof(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>Yh0 x written second /\Ywy x written<=w2n key).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows & End);split;[exact(YWj x y written second Order Data Dom Byte Rows)|].
assert(Keep:Ywy y written=Ywy x written).
{ apply YbT4;unfold Yj;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(YeIi YiC chosen P(Ybgc(strlit "written"))Yk6 YcIS
Mc(fun x y _=>Same x y)_ _(proj1 authority_setter_prefixes)site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(Ydf no_reads YgZ q Leaf x z o(YcV _ _ _ _(proj1 Mc)Path)E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path(Rows & End)Ent E Good.
pose proof(Yqt _ _ _ _ _ _ Suffix Path)as Full.
pose proof(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Full))as ToX.
pose proof(path_mapped _ _ _ _ M ToX)as Mx.
destruct(Yps f)eqn:Fee.
+ destruct(YesS parent gate ev written second written q f xs(path_mapped _ _ _ _ M Root)Ev EvLo EvHi
Prefix Order(or_introl eq_refl)Fee x b ls rt o z Full Rows Ent E)as(Pz & Keep);split;[exact Pz|now rewrite Keep].
+ destruct(arithmetic_reader 8 f)eqn:Read.
* destruct Ent as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(YbP 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o(proj1 Mx)E)D B(conj Rows End)).
* assert(Name:f=strlit "account_exists").
{ unfold YcIS in Ok;apply existsb_exists in Ok as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];try reflexivity;vm_compute in Fee,Read;congruence. }
subst f;pose proof(entry_body _ _ _ _ _ _(proj1 Mx)Ent)as Id.
pose proof(YQa _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Full)Here Ent _ _(reached_root _ _))as V.
pose proof(YcwY start parent gate _ written second(strlit "account_exists")b M Base Root Constants Arena Prefix W V
ltac:(vm_compute;reflexivity)Id(Reg q xs x b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "account_exists")=Yh guestFn_account_exists)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
destruct(YeUU _(set_locals ls(dec_clock x))z written second written 5 o Mx(eq_trans(YOq _ _ _ _ ToX)Base)
Order(or_introl eq_refl)account_exists_end_quote Layout(YWj x _ written second Order eq_refl eq_refl eq_refl Rows)E Good)
as(Pz & Keep);split;[exact Pz|rewrite Keep;exact End].
Qed.
End Qcij.

Module Qb3c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.

Import QVI QbOn Qagx QbGx QbOo.

Import QbSV QbSW Qagk QakU QbSX QbGw Qs1 QbK QvL Qaw.

Import QXd QLQ Qcij.
Lemma YlGY {F} root(gate before chosen:state 64 F)key:
lreach root gate YYI before ->evaluate(YB0,before)=(None,chosen) ->
Ya chosen(strlit "authority")key ->key<>n2w 0 ->
lreach root gate YB0 before /\lreach root gate YiC chosen.
Proof.
intros P Run K NZ;destruct selection_shapes as(_ & _ & _ & _ & Shape & _);rewrite Shape in P.
split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|].
pose proof(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(Guard:eval chosen YapG=Some(ValWord(n2w 1))).
{ cbn[YapG eval];rewrite K;change(Some(ValWord(if negb(bool_decide(key=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
Qed.

Definition YcXd {F}(gate:state 64 F)written second:=
forall q f xs u b ls rt,lreach Yjc gate q u ->account_query f=true ->YJ q f xs ->
QJ.entry_call u f xs b ls rt ->Yb8z b(set_locals ls(dec_clock u))written second.
End Qb3c.

Module QbGy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Qat8 Q6G QasV QagN QasM Qao1.
Import QaAT QaDz QaS9 QaLi QaHZ Qayy Qwt QbK Qs1 QvL Qaw QcI Qdg QaGb.
Import QbGw QaYK QaRP QaXT QaTa QIP QaGX Qb3c Qajs Qh3.
Definition YcwX F:=prog 64 ->state 64 F ->word 64 ->word 64 ->Prop.
Definition Yglv F:=prog 64 ->state 64 F ->prog 64 ->list(exp 64) ->word 64 ->word 64 ->Prop.
Definition Yd7J {F}(query:YcwX F)root(gate:state 64 F)site f xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u f xs b ls rt ->
let e:=set_locals ls(dec_clock u)in
query b e written second.

Definition YkrF {F}:=Yd7J(@Yb8z F).

Local Opaque arithmetic_reader arithmetic_read_only YeM guestAst Yi.
Lemma YhZn f:account_query f=true ->query_check 5 f=true.
Proof.
intros Q;unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq).
apply bool_decide_spec in Eq;subst f.
pose proof YeUX as C;rewrite forallb_forall in C.
apply C;now apply in_map.
Qed.

Definition YbuR F:=state 64 F ->word 64 ->Prop ->Prop.
Definition YiuC {F}:YbuR F:=fun _ _ claim=>claim.
Definition Ygsm {F}(guard:YbuR F)(query:YcwX F)root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "increment_nonce")xs b ls rt ->
let e:=set_locals ls(dec_clock u)in
(forall x,reached b e(Yh guestFn_get_account)x ->query(Yh guestFn_get_account)x written second) /\
(forall x,reached b e(Yh guestFn_modify_state_commit)x ->guard x written(Ybpr x written second)).

Definition Ykj4 {F}(guard:YbuR F)(query:YcwX F)root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let e:=set_locals ls(dec_clock u)in
exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall v x tab hash,reached b e YiA v ->Ya v(strlit "h")hash ->
reached YiA v(Yh guestFn_jset)x ->Ya x(strlit "key")hash ->
Yj x tx 48=Word tab ->guard x written(YkjZ x written second tx tab hash)) /\
(forall x,reached b e(Yh guestFn_get_account)x ->query(Yh guestFn_get_account)x written second) /\
(forall x,reached b e(Yh guestFn_modify_state_commit)x ->guard x written(Ybpr x written second)).





Lemma Yc5k f:Ya2d f=true ->Yps f=false ->account_query f=false ->
f<>strlit "warm_address" ->bool_decide(f=strlit "get_code")=false ->bool_decide(f=strlit "htab_set")=false ->
bool_decide(f=strlit "recover_authority")=false ->bool_decide(f=strlit "increment_nonce")=false ->f=strlit "set_code".
Proof.
intros W;unfold Ya2d in W;apply existsb_exists in W as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
repeat destruct K as[<-|K];try contradiction;vm_compute;intuition congruence.
Qed.

Definition YlSS {F}(guard:YbuR F)(lookup:Yglv F)(query:YcwX F)(en:state 64 F):=forall gate written second,
lreach Ycy en Yjc gate ->w2n written+88<=w2n second ->
Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
forall site f xs,Ya2d f=true ->Yps f=false ->YJ site f xs ->
f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code")then lookup Yjc gate site xs written second
else if bool_decide(f=strlit "htab_set")then True
else if bool_decide(f=strlit "recover_authority")then True
else if account_query f then Yd7J query Yjc gate site f xs written second
else if bool_decide(f=strlit "increment_nonce")then Ygsm guard query Yjc gate site xs written second
else Ykj4 guard query Yjc gate site xs written second.




Example no_loop_get_account:allcalls(strlit "get_account")Yjc=[].
Proof. vm_compute;reflexivity. Qed.
End QbGy.

Module QbC3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbR Qah Qax QaU Qct Qba Qbk QQ Qaf QJ Qaa QG Qby QcG Qez Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.


Import Qamc QahX QSP QKu Qacp QaAT Qzv QDi Q6t Qiu QagN QrW QJn Qf8 QaR QaD QeH QcI Qdg Qau Qaj Qaz Qch Qb4 Qc8 Qs2 Qa3 Qct QQ Qa6 QaA Qaq Qar Qas.
Import QaEe QU QdP Qae Qao.
Local Opaque evaluate Yi guestAst Ye0 Ya29.
Import QaNr QdI QcU QaTa QaRP QbC QW1 Qix QIq QhX QaCk Qdp QaG QaL.
Lemma YeAN {F}(start en gate u:state 64 F)written p log:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->
lreach Ycy en Yjc gate ->Ya gate(strlit "written")written ->
reached Yjc gate p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->
Ybt u log /\w2n log+YH<=w2n written.
Proof.
intros M Base Root Prefix W Here J.
destruct(YfkK start en gate written M Base Root Prefix W)as(st & key & j & Visit & Path & _ & Initial & _ & Old).
pose proof(Yn _ _ _ _ _ _ Path Here)as Full.
assert(Keep:forall k,Y3l k ->FLOOKUP(globals u)k=FLOOKUP(globals st)k).
{ intros k[Stable All];exact(proj2(Yam _ _ All _ _ _ _(YN _ _(proj1 M)_ _ Visit)Stable Full)). }
destruct journal_globals_fixed as(Journal & Capacity).
rewrite(Keep _ Journal),Initial in J;injection J as <-.
destruct(YBd start st M Base Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
split;[unfold Ybt;rewrite(Keep _ Journal),(Keep _ Capacity);auto|exact Old].
Qed.

Lemma Ygg4 {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
forall hp a d,Yo u hp ->YdC u hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
Ybr u bs pl rows n bo arr tx log buf ws dir floor msg fence first(Ymx owns[auth_row written a;auth_row second d])
packet(w2n stop-w2n packet).
Proof.
intros Layout hp a d Ptr Pair;split.
- exact(YaB8 u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- destruct Layout as(h & aa & dd & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
destruct Scan as(T & h0 & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & ((Packet & _) & _) & IX).
exists h0,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.

Lemma YfWB size(owns:word 64->N->Prop)peers key:
Yb5 size owns key ->Yb5 size(Ymx owns peers)key.
Proof.
intros(Fit & Words);split;[exact Fit|intros c At].
destruct(Words c At)as(b & n & O & Cell);exists b,n;split;[left;exact O|exact Cell].
Qed.

Theorem YjqB {F}(start en gate u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->
lreach Ycy en Yjc gate ->Ya gate(strlit "written")written ->
reached Yjc gate(Yh guestFn_modify_state_commit)u ->
YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
QW1.commit_rows u tx fence ->Ya u(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->YbH bs tx log bo arr floor ->
Ybpr u written second.
Proof.
intros M Base Root Prefix W At Layout Rows Key Owned Regions Room J Geometry hp a d Ptr Pair.
destruct(YeAN start en gate u written _ log M Base Root Prefix W At J)as(Names & Old).
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,msg,fence,first,packet,stop,(Ymx owns[auth_row written a;auth_row second d]),key.
split;[exact(Ygg4 u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exact Rows|split;[exact Key|split;[apply YfWB;exact Owned|]]].
split;[intros b len R;left;exact(Regions b len R)|split;[exact Room|split;[exact Names|split;[exact Geometry|split;[exact Old|]]]]].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.




Theorem YjqO {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
forall hp a d,Yo u hp ->YdC u hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
Ycys u written second a d.
Proof.
intros Layout Regions hp a d Ptr Pair.
exists bs,tx,msg,fence,first,(Ymx owns[auth_row written a;auth_row second d]).
split;[exact(YaB8 u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exists 64;split;[lia|left;apply Regions;left;apply Qf8.active_key_region]|].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
End QbC3.

Module QbGz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Qat8 Q6G QasV QagN QasM Qao1.
Import QaAT QaDz QaS9 QaLi QaHZ Qayy Qwt QbK Qs1 QvL Qaw QcI Qdg QaGb.
Import QbGw QaYK QaRP QaXT QaTa QIP QaGX Qb3c Qajs Qh3.
Import QbGy QaNr Qm7.
Definition YglK {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "get_code")xs b ls rt ->
forall hp a d,Yo u hp ->YdC u hp(Yr7 Yl3 written)
[auth_row written a;auth_row second d] ->Ycys(set_locals ls(dec_clock u))written second a d.
Definition Yc3i {F} b(e:state 64 F)written second:=
(forall v,reached b e(Yh guestFn_htab_set)v ->YbMV v written second) /\
(forall v hp a d,reached b e(Yh guestFn_get_code)v ->Yo v hp ->
YdC v hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->Ycys v written second a d).
Import QbC3 QdI QaD.
Definition YeAK {F}(s:state 64 F)(written:word 64):=
forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Ybt s log /\ w2n log+YH<=w2n written.
Definition YeKC {F}:YbuR F:=fun s written claim=>YeAK s written ->claim.
Definition Yj9w {F}:=YlSS(@YeKC F) (@YglK F)(@Yc3i F).
Local Opaque evaluate arithmetic_reader bodyof guestAst Yi.
End QbGz.

Module QbXL.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qtr QdP Qd9 Qbd Qab QWI Qag Qbe QJ Qaf QN QT Qa3 Qcr Qnf QLH Qdl Qam QdV Qr1 Qaa QQ Qbc Qad QaC Qat QbI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.

Import QlG Qb9Z Qar QoG Qbh5 Qao Q1r QaR Qk2 Qad QlZ QaG QaT Qbm Qx0 QbR Qmy QZ Qaq Qak QY QaI Qab QaO QU Qae QbX Qbo Qa9 QTq Qas QbC.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qht QOr QdL Qaz Qiu QDi Qbx QcV Qzv QEc Qaio QaNr QaAT QagN.

Import SourceSemantics Parameters.
Import QcsJ Qba Qbk Qah QG Q6t Qau Qaj QrW QaoD Qaz Qby.

Import QcF6 QcF7 QaDz Qcr Qbly QbGz QsS.

Definition YgJo {F} root(e:state 64 F)written second:=
(forall g u,In g Yauq ->reached root e(bodyof g)u ->YbMV u written second) /\
(forall u hp a d,reached root e getcode u ->Yo u hp ->
YdC u hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->Ycys u written second a d).

Lemma Ykl4 {F}(s:state 64 F)ls written second:
YbMV s written second ->YbMV(set_locals ls(dec_clock s))written second.
Proof.
intros Rows hp a d H Group;set(e:=set_locals ls(dec_clock s))in *.
assert(G0:YdC s hp(Yr7 Yl3 written)[auth_row written a;auth_row second d]).
{ apply(YwA e s hp hp _ _ Group(N.le_refl _)eq_refl eq_refl);reflexivity. }
destruct(Rows hp a d H G0)as(bs & tx & msg & fence & first & owns & Tables & Cover).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
pose proof Tables as(top & os & fs & ws & P & Al & Cap & _).
apply(YEO s e bs tx msg fence first top top owns Tables P P Al ltac:(lia));reflexivity.
Qed.

Theorem YkwR input ctxt s0 k en gate written second f e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->lreach Ycy en Yjc gate ->Ya gate(strlit "written")written ->
w2n written<=w2n second ->reached Yjc gate(bodyof f)e ->account_query f=true ->
YgJo(bodyof f)e written second ->Yc3i(bodyof f)e written second.
Proof.
intros D start Root Pre W Order Visit Q(Accounts & Codes);split;[|exact Codes].
assert(C:code e=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)Visit))).
intros v Hit;destruct(Ykmf f e v Q C Hit)as(q & u & xs & ls & (At & Here & ->) & [Acct|Code]).
- destruct Acct as(g & Name & Entry);exact(Ykl4 u ls written second(Accounts g u Name Entry)).
- destruct Code as(getter & Enter & Path).
refine(Yh5A input ctxt s0 k en gate written second getter q u xs ls D Root Pre W Order
(Yn _ _ _ _ _ _ Visit Enter)Path Here _).
intros hp a d H G;exact(Codes getter hp a d Enter H G).
Qed.
End QbXL.

Module QbOp.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qtr QdP Qd9 Qbd Qab QWI Qag Qbe QJ Qaf QN QT Qa3 Qcr Qnf QLH Qdl Qam QdV Qr1 Qaa QQ Qbc Qad QaC Qat QbI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.

Import QlG Qb9Z Qar QoG Qbh5 Qao Q1r QaR Qk2 Qad QlZ QaG QaT Qbm Qx0 QbR Qmy QZ Qaq Qak QY QaI Qab QaO QU Qae QbX Qbo Qa9 QTq Qas QbC.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qht QOr QdL Qaz Qiu QDi Qbx QcV Qzv QEc Qaio QaNr QaAT QagN.

Import SourceSemantics Parameters.
Import QcsJ Qba Qbk Qah QG Q6t Qau Qaj QrW QaoD Qaz Qby.

Import QcF6 QcF7 QaDz Qcr Qbly QbGz QsS.

Import QbXL Qwt QbGy Qaur Q5V Qao1 QbC3 Qes Qas QaA QaG.
Definition Yf2Z {F}(en:state 64 F):=forall gate written second,
lreach Ycy en Yjc gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->
Ya gate(strlit "set_for")second ->YgJo Yjc gate written second.
End QbOp.

Module QcsN.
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
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QnG Qee Qbc.
Import Qb2i Q4S QcJ QiG QuS Qa0 QaC.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,
Ya s(strlit "out_size")size /\(size=n2w 0 \/exists base off,
eval s(Ya7(strlit "ev")24)=Some(ValWord base) /\Ya s(strlit "out_start")off /\
w2n(base+off)%w+w2n size<=w2n rec).
Lemma copied_message_output {F}(s t:state 64 F)ev rec tail:
code s=Yi ->Yi9 ev rec tail ->output_window s rec ->
evaluate(YrJ,s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo(size & Size & Window)Run.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");Ykx 128]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args.
destruct(eval s(Ykx 128))as[loaded|]eqn:Read;[|discriminate Args].
destruct(Yhm _ _ _ Read)as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min")with(YbPw true)in Look.
pose proof(YbZ9 true size len _ _ _(dec_clock s)z val Look Call)as ->.
unfold lookup_code in Look;rewrite Ycas in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@YBX F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yh guestFn_min)eq_refl(set_locals ls(dec_clock s))z _ C Call)as Same.
set(actual:=YVb true size len)in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z))in *.
assert(Mem:memory st=memory s)by exact(f_equal(@memory 64 F)Same).
assert(Fr:Yl st=Yl s)by exact Same.
assert(A:Ya st(strlit "actual")actual)by(unfold Ya,st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual<=w2n size)by(unfold actual;rewrite Ya9i;apply N.le_min_l).
rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;rewrite A in Body;cbn[ValWord word_cmp]in Body.
destruct(decide(actual=n2w 0))as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as <-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false)by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base & off & Base & Off & W)].
+ rewrite Z in Bound;change(w2n actual<=0)in Bound;exfalso;apply NZ;rewrite <-(n2w_w2n actual);f_equal;lia.
+ assert(Here:Ya st(strlit "out_start")off)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(Ya7(strlit "ev")24)=Some(ValWord base))by(change(eval(Yl st)(Ya7(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=Yi)by(change(code(Yl st)=Yi);rewrite Fr;exact C).
pose proof(Yapq st(Ya7(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Here)as Dst.
intros a I;change(memory u a=memory s a);rewrite <-Mem.
apply(YkM5 st u ev rec tail _(Ya7(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w(w2n actual)Cs Geo Dst);[rewrite n2w_w2n;exact A|lia|exact Body|exact I].
Qed.
End QcsN.

Module QOn.
Import QCz.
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
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QnG Qee Qbc.
Import Qb2i Qa0 QaC.
Import QcsN QuS Q6X Q4S QcJ QiG Qac.
Import Qd9 QdP QDK Qa3.
 
Definition copy_call:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")
[Op asm.Add[Ya7(strlit "ev")24;Var Local(strlit "out_start")];Ya7(strlit "ev")144;Var Local(strlit "actual")].
Lemma cc_eq:YrJ=DecCall(strlit "actual")One(strlit "min")[Var Local(strlit "out_size");Ykx 128]
(If(Cmp NotEqual(Var Local(strlit "actual"))(panLang.Const(n2w 0)))copy_call panLang.Skip).
Proof. reflexivity. Qed.

Lemma Yeh2 {F}(s u:state 64 F)q args size:
code s=Yi ->Ya s(strlit "out_size")size ->
lreach YrJ s q u ->YJ q(strlit "memcpy")args ->
forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->
exists len,eval s(Ykx 128)=Some(ValWord len) /\
w2n n=N.min(w2n size)(w2n len) /\0<w2n n /\
forall base off,eval s(Ya7(strlit "ev")24)=Some(ValWord base) ->
Ya s(strlit "out_start")off ->d=(base+off)%w.
Proof.
intros C Size R Here.
rewrite cc_eq in R.
destruct(Ynb _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & val & z & En & Call & Sh & R1)];[notsite Here|].
pose proof En as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args.
destruct(eval s(Ykx 128))as[loaded|]eqn:Read;[|discriminate Args].
destruct(Yhm _ _ _ Read)as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min")with(YbPw true)in Look.
pose proof(YbZ9 true size len _ _ _(dec_clock s)z val Look Call)as ->.
unfold lookup_code in Look;rewrite Ycas in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@YBX F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yh guestFn_min)eq_refl(set_locals ls(dec_clock s))z _ C Call)as Same.
set(actual:=YVb true size len)in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z))in *.
assert(Fr:Yl st=Yl s)by exact Same.
assert(A:FLOOKUP(locals st)(strlit "actual")=Some(ValWord actual))by(unfold st;exact(Yni _ _ _)).
assert(Bound:w2n actual=N.min(w2n size)(w2n len))by(unfold actual;rewrite Ya9i;reflexivity).
destruct(Yar0 _ _ _ _ _ _ R1)as[(-> & _)|(gw & Gw & Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YLq in Rb;[subst q;notsite Here|intros rr ww LL;inversion LL]. }
change(lreach copy_call st q u)in Rb;unfold copy_call in Rb;apply YGB in Rb;destruct Rb as(-> & ->).
cbn[YJ]in Here;destruct Here as[_ <-].
intros d src n Av;destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1 & _ & A3).
cbn[eval]in A3;rewrite A in A3;injection A3 as <-.
exists len;split;[reflexivity|split;[exact Bound|split]].
- destruct(N.eq_dec(w2n actual)0)as[Zero|Pos];[|lia].
assert(A0:actual=n2w 0)by(rewrite <-(n2w_w2n actual),Zero;reflexivity).
cbn[eval]in Gw;rewrite A,A0 in Gw;vm_compute in Gw;injection Gw as <-;vm_compute in Nz;discriminate Nz.
- intros base off Base Off.
assert(Ho:Ya st(strlit "out_start")off)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(Ya7(strlit "ev")24)=Some(ValWord base))by(change(eval(Yl st)(Ya7(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
pose proof(Yapq st(Ya7(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Ho)as Dst;rewrite Dst in A1;now injection A1.
Qed.

Theorem Yh2F {F}(s u:state 64 F)q f args rec:code s=Yi ->output_window s rec ->
lreach YrJ s q u ->YJ q f args ->bulk_f f=true ->Yfx9 u f args rec.
Proof.
intros C(size & Size & Window)R Here Bf.
destruct(YeeV f Bf)as[->| ->];[exfalso;pose proof(Yfo _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(Yeh2 s u q args size C Size R Here d src n Av)as(len & _ & Min & Pos & Dst).
destruct Window as[->|(base & off & Base & Off & Bound)].
- change(w2n(n2w 0:word 64))with 0 in Min;lia.
- rewrite(Dst base off Base Off);lia.
Qed.
Ltac skipseq P R Here:=let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[?Rl|(?w & ?Ew & P' & R')]];
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _ |- _=>pose proof(Yfo _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];
clear P R;rename P' into P;rename R' into R.
Import Qqk QwA Qm5.
Local Opaque evaluate Yi guestAst.
Lemma Yh2W {F} (ds s:state 64 F):
evaluate(If(Cmp NotEqual(Ykx 160)(panLang.Const(n2w 0)))Yji YkE,ds)=(None,s) ->
exists arm,(arm=Yji \/ arm=YkE) /\evaluate(arm,ds)=(None,s).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval ds _)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))in Run;eauto.
Qed.

Lemma YXH {F} key e(s t:state 64 F):
evaluate(Assign Global key e,s)=(None,t) -> memory t=memory s /\ locals t=locals s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run;[|discriminate];destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-;split;reflexivity|discriminate].
Qed.
Lemma YcBI {F} (s mid:state 64 F)w:
eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=false ->evaluate(Yco,s)=(None,mid) ->mid=s.
Proof.
intros Test Message Run;apply Bool.negb_false_iff in Message;apply bool_decide_spec in Message;subst w.
set(yes:=match Yco with If _ a _=>a|_=>panLang.Skip end).
pose proof(YaHL _ yes panLang.Skip s mid None Test Run)as Skip.
rewrite evaluate_eqn in Skip;injection Skip as <-;reflexivity.
Qed.
Lemma Ya0H {F}(en:state 64 F)actual ch value rec parent:
eval en(Var Global(strlit "cur_cont"))=Some actual ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yj en rec 0=panSem.Word parent ->
eval(set_var(strlit "child")ch(set_var(strlit "rec")actual en))(YdPq 0)=Some value ->value=ValWord parent.
Proof.
intros R Cur Cell Read;change(FLOOKUP(globals en)(strlit "cur_cont")=Some actual)in R;rewrite Cur in R;injection R as <-.
lazymatch type of Read with eval ?st _ = _ => apply(YDy st rec 0 parent value);[|exact Cell|exact Read]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ya0G {F}(sn mid ds:state 64 F)e parent:
Ya sn(strlit "parent")parent ->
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
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _ |- _=>pose proof(Yfo _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];
clear P R;rename P' into P;rename R' into R.
Lemma Yetv {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "memcpy")args ->
exists ds arm s,lreach(Yh guestFn_finish_child)e YdO ds /\
memory ds=memory e /\(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\(arm=Yji \/arm=YkE) /\ evaluate(arm,ds)=(None,s) /\
lreach(Yh guestFn_finish_child)e YrJ s /\lreach YrJ s q u.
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
{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rl2 Here)as I;vm_compute in I;exact I. }
lazymatch type of Arm with evaluate(_,?ds)=_ =>
destruct(Yh2W ds w3z Arm)as(arm & Which & Run);
exists ds,arm,w3z;split;[exact P|split;[|split;[|exact(conj Which(conj Run(conj P3 R3)))]]]end.
all:destruct(YXH _ _ _ _ SetRec)as(Mrec & Lrec).
all:destruct(YXH _ _ _ _ SetEv)as(Mev & Lev).

all:pose proof(Ylc(strlit "kind")Yco eq_refl _ _ None Create Logic.I)as K.
all:cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
all:lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(YcBI sn mid gwz Test Message Create)as Same end.
- now rewrite Mrec,Mev,Same.
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Ya0G _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Ya0H e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.

Lemma YiKO {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "memcpy")args ->
exists ds arm s,lreach(Yh guestFn_finish_child)e YdO ds /\
memory ds=memory e /\ (arm=Yji \/arm=YkE) /\ evaluate(arm,ds)=(None,s) /\
lreach(Yh guestFn_finish_child)e YrJ s /\lreach YrJ s q u.
Proof.
intros Site Here;destruct(Yetv e u q args Site Here)
as(ds & arm & s & D & Mem & _ & Which & Run & Scope & Copy);exists ds,arm,s;auto 8.
Qed.

Lemma YiLF {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "memcpy")args ->
exists s,lreach(Yh guestFn_finish_child)e YrJ s /\lreach YrJ s q u.
Proof.
intros Site Here;destruct(YiKO e u q args Site Here)
as(ds & arm & s & _ & _ & _ & _ & Scope & Copy);now exists s.
Qed.
 



Import Parameters.
Import QQ9 QP1.
End QOn.

Module QRb.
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
Import QOn QwM Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma call_leaf {F} o f xs(s u:state 64 F)q:lreach(panLang.Call o f xs)s q u ->
match o with Some(_,Some _)=>False|_=>True end ->q=panLang.Call o f xs /\u=s.
Proof.
intros R H;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & _)];[exact E|exfalso].
inversion L;subst;exact H.
Qed.
Lemma Yaf4 {F} key ex(s t:state 64 F):evaluate(Assign Global key ex,s)=(None,t) ->
(exists v,eval s ex=Some v /\FLOOKUP(globals t)key=Some v) /\(forall k,k<>key ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s ex)as[v|]eqn:V in Run;[|discriminate].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate].
split;[exists v;split;[exact V|cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]]|].
intros k N;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst;contradiction|reflexivity].
Qed.

Definition Ygpa {F}(ds u:state 64 F):=
(exists a b c,evaluate(Yht,ds)=(None,a) /\evaluate(YS6,a)=(None,b) /\
evaluate(Yo2,b)=(None,c) /\evaluate(Yn7,c)=(None,u)) \/
(exists a,evaluate(Yc0,ds)=(None,a) /\evaluate(Yn7,a)=(None,u)).

Lemma YcQr {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(Yh guestFn_finish_child)e YdO ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
Ygpa ds u.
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
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Ygpa.
+ left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(b & Eb & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|[Rx|(c & Ec & Pa3 & Ra3)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> & _)|[Rx|(x & Ex & Pa4 & Ra4)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_ & ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
+ right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(x & Ex & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra2 Logic.I)as(_ & ->).
exists a;split;[exact Ea|exact Ex].
Qed.

Import Qab Qaa.
Lemma Ya7i {F}(s t:state 64 F)ev:memory t=memory s ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->Yge s ev ->Yge t ev.
Proof.
intros Mem Fp Sp(base & sp & cap & fp & top & C8 & C16 & C232 & Rest).
exists base,sp,cap,fp,top;unfold Yj in *;rewrite Mem,Fp,Sp;auto.
Qed.

 





Theorem YjG0 {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->Yge e parent ->
Yqx e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
YD u parent /\Yge u parent /\YbBo u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(YcQr e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yge ds parent)
by(apply(Ya7i e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:Yqx ds parent prev)by exact(YaKq e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YbYT ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W & K).
destruct(YcwL ds u parent Pds' W K)as(Pu & Wu).
exact(conj(YHb _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(Ye1D ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
destruct(YcwL ds u parent Pds' W K)as(Pu & Wu).
exact(conj(YHb _ _ _ K Evds)(conj Pu Wu)).
Qed.

Theorem YjGZ {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->Yge e parent ->
Yqx e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
YD ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
YD ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
YD u parent /\Yge u parent /\YbBo u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(YcQr e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yge ds parent)
by(apply(Ya7i e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:Yqx ds parent prev)by exact(YaKq e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YbYT ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Evds Kf Ea)Acc Ex)as(W & K).
destruct(YcwL ds u parent Pds' W K)as(Pu & Wu).
exact(conj(YHb _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Evds Kf Ea)as(Pa & hp' & Hp' & Hpl').
destruct(Ye1D ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
destruct(YcwL ds u parent Pds' W K)as(Pu & Wu).
exact(conj(YHb _ _ _ K Evds)(conj Pu Wu)).
Qed.
End QRb.

Module QQv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qv2 QR7 QQm QG7 QMn QZe QPa QIp Qbv Qbr QaV QaE QbF QU QN QT QJ Qaf Qab QQ Qni QdO Qah QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qc5 Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
 
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
 
Import QBT Qao.
 
Fixpoint lsub(p:prog 64):list(prog 64):=p::match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>lsub b
| Seq a b|If _ a b=>lsub a++lsub b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>lsub h
| _=>[]end.
Lemma YjAH:forall root p,List.In p(lsub root) ->forall r,List.In r(lsub p) ->List.In r(lsub root).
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
Lemma YdyE p:List.In p(lsub p).
Proof. destruct p;left;reflexivity. Qed.
Lemma lchild_sub {F} p(s:state 64 F)q u:lchild p s q u ->List.In q(lsub p).
Proof.
intros L;destruct L;cbn[lsub];first[left;reflexivity|right;
first[exact(YdyE _)|apply in_or_app;left;exact(YdyE _)|apply in_or_app;right;exact(YdyE _)
|destruct(negb _);apply in_or_app;[left|right];exact(YdyE _)]].
Qed.
Lemma lreach_sub {F} root(start u:state 64 F)q:lreach root start q u ->List.In q(lsub root).
Proof.
intros R;induction R as[|p s q u R IH L];[destruct root;left;reflexivity|].
exact(YjAH root p IH q(lchild_sub p s q u L)).
Qed.
Definition YfzJ(p:prog 64):bool:=match p with
| panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "frame_exception") |_=>false end.
Example finish_no_exception_call:forallb(fun p=>negb(YfzJ p))(lsub(Yh guestFn_finish_child))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbGO {F}(fin u:state 64 F)q args:
lreach(Yh guestFn_finish_child)fin q u ->YJ q(strlit "frame_exception")args ->False.
Proof.
intros R H;pose proof(lreach_sub _ _ _ _ R)as I.
pose proof finish_no_exception_call as All;rewrite forallb_forall in All;specialize(All q I).
destruct q;cbn[YJ]in H;try contradiction;destruct H as[-> _];cbn[YfzJ]in All;
rewrite(proj2(bool_decide_spec _)eq_refl)in All;discriminate All.
Qed.
End QQv.

Module QS7.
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
Import QOn QwM QRb QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Fixpoint psize(p:prog 64):N:=match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>1+psize b
| Seq a b|If _ a b=>1+psize a+psize b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>1+psize h
| _=>1 end.
Lemma YeH6:forall p r,List.In r(lsub p) ->psize r<=psize p.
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
Lemma Yar8 {F} X(s u:state 64 F)q:N.ltb(psize X)(psize q)=true ->~lreach X s q u.
Proof. intros L R;apply N.ltb_lt in L;pose proof(YeH6 X q(lreach_sub X s u q R));lia. Qed.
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
[exfalso;szdiff E|exfalso;refine(Yar8 _ _ _ _ _ Rl);vm_compute;reflexivity|];
destruct(tseq _ _ _ _ _ _ _ P R2)as[(E' & _)|[Rl|(w' & E' & _ & Rb)]];
[exfalso;szdiff E'|exfalso;refine(Yar8 _ _ _ _ _ Rl);vm_compute;reflexivity|];
rewrite E in E';injection E' as Hw;subst w';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.

Theorem Ybd7 {F}(e d1 d2:state 64 F):
lreach(Yh guestFn_finish_child)e YdO d1 ->lreach(Yh guestFn_finish_child)e YdO d2 ->d1=d2.
Proof.
intros R1 R2.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R1,R2;cbn[guestFn_finish_child body]in R1,R2.
match type of R1 with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 dstep P R1 R2.
do 3 sstep P R1 R2.
destruct(tseq _ _ _ _ _ _ _ P R1)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(Yar8 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yar8 _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(tseq _ _ _ _ _ _ _ P R2)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[reflexivity|exfalso;refine(Yar8 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yar8 _ _ _ _ _ Rr);vm_compute;reflexivity].
Qed.

 
Lemma YiLc {F}(e s:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q s ->YJ q(strlit "min")args ->
exists ds,lreach(Yh guestFn_finish_child)e YdO ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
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
{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(YXH _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(YXH _ _ _ _ SetEv)as(Mev & Lev).
pose proof(Ylc(strlit "kind")Yco eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(YcBI sn mid gwz Test Message Create)as Same end.
destruct(Yaf4 _ _ _ _ SetRec)as((cv & Cv & Cc) & Krec).
destruct(Yaf4 _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Ya0G _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Ya0H e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- destruct(Yhm _ _ _ Cv)as(cw & ->);exists cw;exact Cc.
Qed.
Corollary YfX8 {F}(e s:state 64 F):
lreach(Yh guestFn_finish_child)e YrJ s ->
exists ds,lreach(Yh guestFn_finish_child)e YdO ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof. intros R;refine(YiLc e s _ _ R _);rewrite cc_eq;split;reflexivity. Qed.

 





Theorem YkZb {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->Yj fin rec0 0=panSem.Word parent0 ->
YG parent0 ->Yge fin parent0 ->
Yqx fin parent0 prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->
Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent0 /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
forall ds arm s len parent rec,lreach(Yh guestFn_finish_child)fin YdO ds ->
memory ds=memory fin ->YD ds parent ->
(arm=Yji \/ arm=YkE) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)fin YrJ s ->
eval s(Ykx 128)=Some(ValWord len) ->0<w2n len ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(Y8(memory fin)rec 80) ->
Yj s parent 24=Yj ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(YfX8 fin s Scope)as(d & Pd & _ & EvF & Kf & cw & Cw).
pose proof(Ybd7 fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold YD in A;rewrite Ev0 in A;injection A as <-.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Dispatch))as Ms.
assert(Pds:Yge ds parent0)
by(apply(Ya7i fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:Yqx ds parent0 prev)by exact(YaKq fin ds parent0 prev Mem Room).
assert(St:Ya0 ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd)Pds))).
destruct Which as[->| ->].
- exact(YesD ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap
(fun a Ra=>Roll ds a Dispatch Mem Ra)Run 24 ltac:(unfold Ymm;auto)).
- exact(Ye1o ds s parent0 cw prev Ms Fr St Roomd Low Gap
(fun a Ra=>Merge ds a Dispatch Mem Ra)Run 24 ltac:(unfold Ymm;auto)).
Qed.

Theorem YkZa {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->Yj fin rec0 0=panSem.Word parent0 ->
YG parent0 ->Yge fin parent0 ->
Yqx fin parent0 prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->
Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
YD ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
YD ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent0 /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
forall ds arm s len parent rec,lreach(Yh guestFn_finish_child)fin YdO ds ->
memory ds=memory fin ->YD ds parent ->
(arm=Yji \/ arm=YkE) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)fin YrJ s ->
eval s(Ykx 128)=Some(ValWord len) ->0<w2n len ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(Y8(memory fin)rec 80) ->
Yj s parent 24=Yj ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(YfX8 fin s Scope)as(d & Pd & _ & EvF & Kf & cw & Cw).
pose proof(Ybd7 fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold YD in A;rewrite Ev0 in A;injection A as <-.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Dispatch))as Ms.
assert(Pds:Yge ds parent0)
by(apply(Ya7i fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:Yqx ds parent0 prev)by exact(YaKq fin ds parent0 prev Mem Room).
assert(St:Ya0 ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd)Pds))).
destruct Which as[->| ->].
- exact(YesD ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap
(fun a Ra=>Roll ds a Dispatch Mem Ev0 Kf Ra)Run 24 ltac:(unfold Ymm;auto)).
- exact(Ye1o ds s parent0 cw prev Ms Fr St Roomd Low Gap
(fun a Ra=>Merge ds a Dispatch Mem Ev0 Kf Ra)Run 24 ltac:(unfold Ymm;auto)).
Qed.
End QS7.

Module QmL.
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
Import QOn QwM QRb QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet.
Open Scope N_scope.
Import QS7 QgW QAo Q9y QC3 QTh QKb Qav Qay QaH Qcd Qar Qjo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Ltac d1 P R:=let P1:=fresh "P" in let R1:=fresh "R" in let v:=fresh "v" in let E:=fresh "Ev" in let E0:=fresh "E" in
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(E0 & _)|(v & E & P1 & R1)];[exfalso;szdiff E0|];clear P R;rename P1 into P;rename R1 into R.
Ltac s1 P R E:=let P1:=fresh "P" in let R1:=fresh "R" in let w:=fresh "w" in let E0:=fresh "E" in let Rl:=fresh "Rl" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(E0 & _)|[Rl|(w & E & P1 & R1)]];
[exfalso;szdiff E0|exfalso;refine(Yar8 _ _ _ _ _ Rl);vm_compute;reflexivity|];clear P R;rename P1 into P;rename R1 into R.
Lemma YRP {F}(e ds:state 64 F):lreach(Yh guestFn_finish_child)e YdO ds ->
FLOOKUP(locals ds)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(Yar8 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yar8 _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(YXH _ _ _ _ SetRec)as(_ & Lrec);destruct(YXH _ _ _ _ SetEv)as(_ & Lev).
rewrite Lrec,Lev,(Ylc(strlit "child")Yco eq_refl _ _ None Create Logic.I).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.

 
Definition Ypb {F}(s:state 64 F)(child:word 64):=
(YHl(memory s)child 168 264 /\YHl(memory s)child 176 272) \/
exists hp a b,YeH s hp child a b /\w2n hp<=w2n child.
Lemma YdTs {F}(s t:state 64 F)(child parent:word 64):
mapped s ->Ya s(strlit "child")child ->YG child ->YG parent ->w2n child<=w2n parent ->
Ypb s child ->evaluate(Yht,s)=(None,t) ->parent_fields s t parent.
Proof.
intros M Ch Fc Fp Le[(A & B)|(hp & a & b & (Ac & St & A20 & S52 & AR & SR & Away & _) & Floor)]E.
- destruct(YaQ YI Yht s)as(k & W).
destruct(YcEz s t child k M Ch A B E W)as(_ & Mem & _).
intros i _;unfold Yj;apply Mem.
- exact(YkTz s t child hp a b parent M Ch Floor Fc Fp Le Ac St A20 S52 AR SR Away E).
Qed.
Lemma Y6w {F}(s t:state 64 F)child:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
Ypb s child ->Ypb t child.
Proof.
intros Mem Dom Byte[(A & B)|(hp & a & b & R & Floor)];[left;rewrite Mem;exact(conj A B)|right].
exists hp,a,b;exact(conj(Yb9E s t hp child a b Mem Dom Byte R)Floor).
Qed.

 



Import SourceSemantics.
Import Qr1 Qac QuB.
 
Lemma YiwM {F}(fin:state 64 F)(ev parent:word 64):
mapped fin ->YD fin ev ->YG ev ->YG parent ->w2n ev<=w2n parent ->Ypb fin ev ->
forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
YD ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent.
Proof.
intros M Ev Fc Fp Le Ready ds a D Mem _ _ Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ D))as Md.
assert(Ch:Ya ds(strlit "child")ev)by(unfold Ya;rewrite(YRP fin ds D);exact Ev).
assert(Rd:Ypb ds ev).
{ apply(Y6w fin ds ev Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Yac _ _ _ _ D))|exact Ready]. }
exact(YdTs ds a ev parent Md Ch Fc Fp Le Rd Run).
Qed.



 
Definition YKA:=match drop_declarations 11(Yh guestFn_finish_child)with Seq _ r=>r|_=>panLang.Skip end.
Lemma Yctg {F} X(s u:state 64 F)q:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=false ->~lreach X s q u.
Proof.
intros H R;pose proof(lreach_sub X s u q R)as I.
assert(T:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=true)by(apply existsb_exists;exists q;split;[exact I|apply N.eqb_refl]).
congruence.
Qed.
Lemma YjqY {F} p(s:state 64 F)r w:lchild p s r w ->(exists g b,p=While g b) \/psize r<psize p.
Proof. intros L;destruct L;first[left;do 2 eexists;reflexivity|right;cbn[psize];try destruct(negb _);lia]. Qed.
Lemma Ya59 {F} p(s u:state 64 F):(forall g b,p<>While g b) ->lreach p s p u ->u=s.
Proof.
intros NW R;destruct(lreach_first _ _ _ _ R)as[(_ & ->)|(r & w & L & R')];[reflexivity|exfalso].
destruct(YjqY _ _ _ _ L)as[(g & b & E)|Lt];[exact(NW g b E)|].
pose proof(YeH6 r p(lreach_sub r w u p R'));lia.
Qed.
Lemma YfKQ {F}(e sn mid:state 64 F):
lreach(Yh guestFn_finish_child)e Yco sn ->evaluate(Yco,sn)=(None,mid) ->
lreach(Yh guestFn_finish_child)e YKA mid.
Proof.
intros R Run.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,Yco<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Ya59 _ _ _ NW Rl)as ->.
exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run)).
- exfalso;refine(Yctg _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.

 
Lemma YfQY {F}(e ds:state 64 F):lreach(Yh guestFn_finish_child)e YdO ds ->
exists sn mid,lreach(Yh guestFn_finish_child)e Yco sn /\Yl sn=Yl e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Yco,sn)=(None,mid) /\
memory ds=memory mid /\locals ds=locals mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)).
Proof.
intros R.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(Yar8 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yar8 _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(YXH _ _ _ _ SetRec)as(Mrec & Lrec);destruct(YXH _ _ _ _ SetEv)as(Mev & Lev).
pose proof(Ylc(strlit "parent")Yco eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid)=>exists sn,mid end.
split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[now rewrite Mrec,Mev|split;[now rewrite Lrec,Lev|]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Ya0G _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Ya0H e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.

 
Lemma Yiiv {F}(fin:state 64 F)(rec ev parent:word 64):
mapped fin ->YD fin ev ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yj fin rec 0=panSem.Word parent ->
YG ev ->YG parent ->w2n ev<=w2n parent ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
evaluate(Yco,sn)=(None,mid) ->Ypb mid ev) ->
forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent.
Proof.
intros M Ev Cur Word Fc Fp Le Ready ds v a D Run.
destruct(YfQY fin ds D)as(sn & mid & Lsn & Frame & Ch & Cr & Mem & Loc & _).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ D))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:Ya(set_var(strlit "empty")v ds)(strlit "child")ev).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YRP fin ds D);exact Ev. }
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Frame;exact(proj1 M)).
assert(Rx:Ypb(set_var(strlit "empty")v ds)ev).
{ apply(Y6w mid _ ev).
- exact Mem.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(Yl sn)=ordinaryDomain);rewrite Frame;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(YP _ _ _ _ Cr Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(Yac _ _ _ _ D)),(evaluated_byte_order _ _ _ _ Cr).
change(be fin=be(Yl sn));rewrite Frame;reflexivity.
- exact(Ready sn mid Lsn Frame Cr). }
exact(YdTs _ a ev parent Mx Chx Fc Fp Le Rx Run).
Qed.
End QmL.

Module Qbcc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import QaoD QacU QmL QY QZ Qac QLN QcA Qdw QiB QcS.
Definition Yebs {F}(en:state 64 F):=exists msg key hp,
eval en Y7g=Some(ValWord msg) /\Yo en hp /\w2n msg+176<=w2n hp /\
sourceBase<=w2n key /\w2n key+27<=w2n hp /\Yj en msg 32=Word key.

Lemma YkzE {F}(s:state 64 F)msg key value:
Ya s(strlit "msg")msg ->Yj s msg 32=Word key ->eval s YaxR=Some value ->value=ValWord key.
Proof.
intros M Cell E.
change(match eval s(increment(strlit "msg")(n2w 32))with
|Some(Val(Word a))=>mem_load One a(memaddrs s)(memory s)(structs s)|_=>None end=Some value)in E.
rewrite(Ybc _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _)in E;try discriminate E.
change(memory s(msg+n2w 32)%w=Word key)in Cell;rewrite Cell in E;injection E as <-;reflexivity.
Qed.

Theorem Yga2 input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->Yebs en ->Yc4z en.
Proof.
intros D start Root(msg & key & hp & Read & Hp & Room & Low & High & Slot)u tab value R Named Actual.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(lr0 Ycy en)as P.
rewrite written_prefix_shape in R.
change(lreach Ycy en(Dec(strlit "msg")One Y7g
(Dec(strlit "te")One(YbnI 8)(Dec(strlit "benv")One(YbnI 0)
(DecCall(strlit "written")One(strlit "htab_new")Y9O Yazt))))en)in P.
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(Bad & _)|(v & V & P1 & R1)];[discriminate Bad|rewrite Read in V;injection V as <-].
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[(Bad & _)|(te & T & P2 & R2)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad & _)|(ben & Bn & P3 & R3)];[discriminate Bad|].
set(caller:=set_var(strlit "benv")ben(set_var(strlit "te")te(set_var(strlit "msg")(ValWord msg)en)))in *.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(Bad & _)|(body & ls & rt & rv & fin & Enter & Run & _ & P4 & R4)];[discriminate Bad|].
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ P3))as At.
destruct constructor_heap_checks as(W & I & F).
destruct(Ya0j start caller Ya29(DecCall(strlit "written")One(strlit "htab_new")Y9O Yazt)
M(Yad _ _ _ D)W I eq_refl eq_refl F eq_refl At)as(h & Ptr & Base & Limit & Align).
change(Yo en h)in Ptr;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(YbCv caller body ls rt(proj1 Me)Enter)as(-> & KL & Cap).
destruct(Y4k(set_locals ls(dec_clock caller))fin hp 20 24 4 rv Me Hp Base Limit Align
ltac:(vm_compute;reflexivity)KL Cap Run)as(-> & stop & New).
set(gate:=set_var(strlit "written")(ValWord hp)(set_locals(locals caller)fin))in *.
assert(Cell:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
pose proof(Yafw(set_locals ls(dec_clock caller))fin hp _ Me Hp Limit Run _ Cell)as Kept.
assert(Written:Ya gate(strlit "written")hp)by apply Yr9.
rewrite written_first_site in P4,R4.
destruct(tseq _ _ _ _ _ _ _ P4 R4)as[(Bad & _)|[Inside|(z & Insert & P5 & R5)]].
- discriminate Bad.
- destruct(lreach_first _ _ _ _ Inside)as[(Bad & _)|(? & ? & L & _)];[discriminate Bad|inversion L].
- destruct(YcQG _ _ _ _ _(path_mapped _ _ _ _ Me(Yac _ _ _ _ P4))Written New Insert)
as(_ & Loc & _ & _ & Old).
rewrite recipient_prefix_shape in P5,R5.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P5 R5)as[(Bad & _)|(rd & rl & rr & val & mid & Call & Zero & _ & P6 & R6)];[discriminate Bad|].
pose proof(Ya59(Seq Yaw5 YaFC)_ _ ltac:(intros;discriminate)R6)as ->.
destruct Call as(vs & Args & Look & _);rewrite(YcV _ _ _ _(proj1 Me)P5)in Look.
pose proof(YbP 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look
(set_locals rl(dec_clock z))mid _(YcV _ _ _ _(proj1 Me)P5)Zero)as Data.
set(cond:=set_var(strlit "vz")val(set_locals(locals z)mid))in *.
assert(Names:forall n,n<>strlit "vz" ->FLOOKUP(locals cond)n=FLOOKUP(locals gate)n).
{ intros n Ne;unfold cond;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
unfold Ya in Named;rewrite Names in Named by discriminate;rewrite Written in Named;injection Named as <-.
assert(Msg:Ya cond(strlit "msg")msg).
{ unfold Ya;rewrite Names by discriminate;unfold gate,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mem:Yj cond msg 32=Yj z msg 32)by exact(f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Data)).
assert(GateCell:Yj gate msg 32=Yj en msg 32)by exact Kept.
assert(Final:Yj cond msg 32=Word key)by(exact(eq_trans Mem(eq_trans(Old _(or_introl Cell))(eq_trans GateCell Slot)))).
exists key;exact(conj(YkzE cond msg key value Msg Final Actual)(conj Low High)).
Qed.

Import QyY QaR.
End Qbcc.

Module QbOq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbzq Qbey QbSS QamL Qaog QrW QaWR Qc5 Ql1 SiteEm Qa3 Qcr QJ Qao Qaf QG QQ QT QN Qab QlZ QdP.
Open Scope N_scope.
Local Opaque evaluate.

Import Qbt3 Qb9U Qbdd Qbnb Qch Qax Qam Qiw Qaa.
Definition delete_call(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "jdel")
|_=>false end.
Example delegated_destroy_check:
forallb(fun p=>negb(delete_call p))(subs Ycy)=true /\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||
forallb(fun p=>negb(delete_call p))(subs(bodyof g)))YNw=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YfNd {F} mark(en s:state 64 F)site:
forallb(fun p=>negb(mark p))(subs Ycy)=true ->
forallb(fun g=>bool_decide(g=strlit "destroy_storage") || forallb(fun p=>negb(mark p))(subs(bodyof g)))YNw=true ->
code en=Yi ->reached Ycy en site s ->mark site=true ->
exists u,reached Ycy en(Yh guestFn_destroy_storage)u /\ lreach(Yh guestFn_destroy_storage)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A & B & _).
pose(YaoY:=fun f I=>YqT f YNw(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>YqT f YNw(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YNI _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YNw).
{ destruct(YaDn Ycy en YNw C YaoY child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(YaoY g(YI6 _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YI6 _ _ _ _ Ip Here)). }
pose proof(YbQ _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YN _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;subst g;
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.

Theorem Yioy {F}(en s:state 64 F)site:
code en=Yi ->reached Ycy en site s ->delete_call site=true ->
exists u,reached Ycy en(Yh guestFn_destroy_storage)u /\ lreach(Yh guestFn_destroy_storage)u site s.
Proof. exact(YfNd delete_call en s site(proj1 delegated_destroy_check)(proj2 delegated_destroy_check)). Qed.

Theorem Yioz {F}(en z:state 64 F):
code en=Yi ->reached Ycy en(YJU true)z ->
exists writer,reached Ycy en(Yh guestFn_destroy_storage)writer /\
reached(Yh guestFn_destroy_storage)writer(YJU true)z.
Proof.
intros C At;destruct journal_origin_checks as(Names & Parents & _).
destruct(Ygb Ycqf(fun _=>false)Qbdd.journal_name Names Parents
Ycy en z(YJU true)C eq_refl eq_refl At eq_refl)
as(p & s & Prior & _ & [Bad|(f & xs & ls & rt & N & Here & Enter & ->)]);[discriminate Bad|].
assert(Name:f=strlit "jdel").
{ unfold Qbdd.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[|reflexivity].
pose proof Enter as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _ Prior)(jname_declaration false)Look)as Bad;discriminate Bad. }
subst f;assert(D:delete_call p=true)by(destruct p;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(Yioy en s p C Prior D)as(w & W & L).
exists w;split;[exact W|exact(YeP _ w p s _ xs _ ls rt(Yac _ _ _ _ L)Here Enter)].
Qed.
End QbOq.

Module QdrB.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QxQ QU QaL QQ Qat Qab QJ Qjo Qbf QaG QN Qar QG Qad Qa4 Qae.

Open Scope N_scope.
Local Opaque evaluate.

Theorem YkPR {F}(s t:state 64 F)hp row ret a:
Ybb s hp row ->w2n hp<=w2n Yy ->code s=Yi ->
Ya s(strlit "t")(Yv row) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Ready Hi Code Tab Run Above.
apply(Yu7 s t row hp ret Ready Code Tab Run a).
destruct Ready as(Base & Width & Stride & Arrays).
intros(b & n & Segment & Cell & CellEnd).
destruct(Ycu s hp _ _ _ _ Arrays Base Stride b n Segment)
as(_ & _ & End).
change scratchStart with(w2n Yy)in Above;lia.
Qed.
End QdrB.

Module Qbwv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QY QT QP5 QaqP QU QaD QQ Qab Qac QJ QxQ QaGw QaG QdrB QQ3 QN Qar QaO QaT Qae.

Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Abbreviation table_del := (Yh guestFn_htab_del).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem Yczu {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run High.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & _).
destruct(YZb en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;exact(YJ9 s t hp row key(n2w 1)ret Ready Hp Hi
(path_mapped _ _ _ _ Map Visit)T K V Run a High).
Qed.

Theorem Yczt {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run High.
destruct(YVF en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(YgZ0 clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep)].
- exact(f_equal(fun data=>fst data a)Early).
- assert(AtField:Yj inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(Yx9 inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YkPR inside last hp row v a Ready Hi
(proj1(path_mapped _ _ _ _ Map Seen))Table Eval High).
exact(Keep a High).
Qed.
End Qbwv.

Module QcF9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaA QY QT QP5 QaqP QU QaD QQ Qab Qac QJ Qjo Qmy QaGw QaG QzM QQ3 Qaq Qar QaO Qad QaT.

Open Scope N_scope.

Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation table_set:=(Yh guestFn_htab_set).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma Ygpn(msg fence first a:word 64):
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
YA msg 176 a ->YA fence(w2n first-w2n fence)a.
Proof. unfold YA;lia. Qed.

Theorem YkPE {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
YA msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(YZb en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
assert(Own:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Low:88<=w2n fence)
by(exact(proj1(Bounds _ _ Own))).
exact(YjU s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run fence(w2n first-w2n fence)a
Low ltac:(lia)ltac:(lia)((proj1(YeZ _ _))Apart _ _ Own)
(Ygpn msg fence first a Fence Msg Cell)).
Qed.

Theorem YkPC {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
YA msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _).
destruct(YVF en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(Yayf clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & Domain & Byte & Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:Yj inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(Yx9 inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.
assert(Own:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Disjoint:Yat(fun b len=>b=fence /\len=w2n first-w2n fence)row).
{ intros b len b' len' [-> ->]Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(Yu7 inside last row next v Ready(proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(YazG row fence(w2n first-w2n fence)a Disjoint(Ygpn msg fence first a Fence Msg Cell))).
unfold YA in Cell;apply Writes;[left;lia|lia].
Qed.
End QcF9.

Module QcGa.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU QZ QaI QQ Qgr QeR Qac Qmy Qbf QaG QHK Qaq Qar QaO Qsz Qad Qa4 Qcd Qae.

Open Scope N_scope.

Theorem Ye3R {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
Yj s(owner_record owner bs tx msg)(record_offset spec)=Word(Yv selected) ->
YaM s hp selected ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YLE s hp selected key ->
YbS s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
Yaj s base off(Yv row) ->YaM s hp row ->
Yat owns row ->Yat(YV row)selected) ->
mapped s ->Ya s(strlit "t")(Yv selected) ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\YbS t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(Yb9U s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)
as(stop & target & Next & Span & Addr & Width & Done & Tables & Keep).
split;[exact Tables|].
pose proof R as(h & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp stop
R Indexes Heap Next(proj1 Span)Domain Byte _ _ _).
- unfold Yj;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents B Wide b len Seg)
as(Low & Len & Top).
exact(YjU s t hp selected key value ret(proj1 Selected)Heap Limit Map Tab K V Run
b len cell Low Len Top
((proj1(YeZ _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.

Theorem YkXI {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
Yj s(owner_record owner bs tx msg)(record_offset spec)=Word(Yv selected) ->
YaM s hp selected ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YIV(Yv selected)(array_order(table_arrays_at selected))
(YcT(table_arrays_at selected))key hp(Yas selected) ->
YbS s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
Yaj s base off(Yv row) ->YaM s hp row ->
Yat owns row ->Yat(YV row)selected) ->
mapped s ->Ya s(strlit "t")(Yv selected) ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\YbS t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
exact(Ye3R s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit(or_introl Key)Indexes Apart Map Tab K V Run).
Qed.
End QcGa.

Module QbOr.
Import Base.
Import words.
Import finite_map.
Import list.
Import panSem pan_commonProps.
Import QaA Qbb QY QaI Qa9 QbW QaG Qar QaO Qad QaT Qcd.

Open Scope N_scope.

Local Lemma row_at_index {A B:Type}(P:A->B->Prop)xs ys x:
List.Forall2 P xs ys ->List.In x xs ->
exists i y,List.nth_error xs i=Some x /\List.nth_error ys i=Some y /\P x y.
Proof.
intros Bound;induction Bound as[|a b xs ys Rel More IH];[contradiction|].
intros[<-|Member].
- exists O,b;auto.
- destruct(IH Member)as(i & y & Left & Right & Good);exists(S i),y;auto.
Qed.

Theorem Ybyn {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec changed:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->List.In spec tx_rows ->record_offset spec<>8 ->
Yj s tx(record_offset spec)=Word(Yv changed) ->Ybb s hp changed ->
forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
Yaj s base off(Yv row) ->YaM s hp row ->
Yat(YV row)changed.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Heap Member Different Field Ready base off row Read Slot Live.
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
set(members:=(old++fresh)++warm)in *.
assert(Chosen:forall base spec row,YaP s base spec row ->List.In row members ->
forall expected,Ybb s hp expected ->
Yj s base(record_offset spec)=Word(Yv expected) ->row=expected).
{ intros base0 spec0 item Bind In Expected Rdy Cell.
destruct Bind as((_ & Value) & _ & _).
apply(Ya6 s hp hp item Expected(proj1(proj1 Group item In))Rdy).
congruence. }
destruct(row_at_index _ _ _ _ Tx Member)as(i & selected & AtSpec & AtSel & Binding).
assert(InSel:List.In selected members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtSel. }
pose proof(Chosen tx spec selected Binding InSel changed Ready Field)as ->.
assert(TxAddr:List.In(Yv changed)(map Yv fresh)).
{ apply in_map;eapply List.nth_error_In;exact AtSel. }
unfold members in Unique;rewrite !map_app in Unique.
apply NoDup_app_remove_r in Unique as Outer.
assert(TxND:List.NoDup(map Yv fresh))by(now apply NoDup_app_remove_l in Outer).
pose proof(NoDup_app_disj(map Yv old) (map Yv fresh)Outer)as Between.
destruct Read as[(-> & ->)|(-> & ->)].
- assert(MemberBlock:List.In YaC(block_rows++[YaC]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_at_index _ _ _ YaC Block MemberBlock)
as(j & peer & _ & AtPeer & Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen bs YaC peer Bind InPeer row(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
apply(Between(Yv row));[apply in_map;eapply List.nth_error_In;exact AtPeer|now rewrite <-Eq].
- destruct(row_at_index _ _ _(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))
as(j & peer & AtRead & AtPeer & Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen tx(Build_record_table 8 20 24 32)peer Bind InPeer row
(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
assert(AtAddress:List.nth_error(map Yv fresh)i=Some(Yv changed)).
{ rewrite List.nth_error_map,AtSel;reflexivity. }
assert(AtReadAddress:List.nth_error(map Yv fresh)j=Some(Yv row)).
{ rewrite List.nth_error_map,AtPeer;reflexivity. }
assert(InRange:(i<length(map Yv fresh))%nat).
{ apply List.nth_error_Some;rewrite AtAddress;discriminate. }
assert(Same:i=j)by(apply(proj1(List.NoDup_nth_error _)TxND i j InRange);congruence).
subst j;rewrite AtSpec in AtRead;injection AtRead as ->;apply Different;reflexivity.
Qed.
End QbOr.

Module QbC4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qf8 QY QT QaqP QU Qdl QZ QaI QQ Qa6 Qgr Qab QeR QJ QaG QcGa Q39 QQ3 QbOr QN Qaq Qar Qaz Qby QaO Qsz Qad Qa4 QaT Qcd Qae.

Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem YgWL {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbS s bs tx ->reached clear_storage en table_set s ->
(forall hp row key,Yo s hp ->Yj s tx 24=Word(Yv row) ->
Ybb s hp row ->Ya s(strlit "key")key ->YaM s hp row /\
YIV(Yv row)(array_order(table_arrays_at row))
(YcT(table_arrays_at row))key hp(Yas row)) ->
evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx.
Proof.
intros R Map Tables Reads Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YZb en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
assert(Member:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables Member Field)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field Ready K)as(Row & Query).
refine(YkXI s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_mark_row row hp key(n2w 1)ret Tables Member Field Row Ptr Align Hi Query Reads _
(path_mapped _ _ _ _ Map Visit)T K V Run).
intros base off peer Which Slot Live _.
exact(Ybyn s bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row
Tables Ptr Member ltac:(discriminate)Field Ready base off peer Which Slot Live).
Qed.

Theorem Yb9m {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
code s=Yi ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->
Yah bs tx ->R s ->YbS s bs tx ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx.
Proof.
intros R Code Key(Before & After)Tables Reads Run.
set(buf:=YE bs)in *.
destruct(Yjn s t buf ret Code Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split.
- exact(Yatw s t bs pl rows n bo arr tx log builder msg fence first
Tables Before After Names Domain Byte Words).
- pose proof Tables as(hp & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Names).
refine(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr Stop(N.le_refl _)Domain Byte _ _ _).
+ unfold Yj;apply Words;right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ unfold Yj;apply Words;left;rewrite Yq by(pose proof(w2n_lt buf);lia);lia.
+ intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(Buffer:YR bs pl rows n bo arr tx log builder fence first buf 64)
by(left;apply active_key_region).
specialize(Away buf 64 b len Buffer Seg);unfold YS in Away;unfold YA in Cell.
apply Words;lia.
Qed.
End QbC4.

Module Qblz.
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
Import QT QU Qax Qch Qdc Qaf Qao QJ QcR QN QDy Qam QAy.

Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation Yxy := (Yh guestFn_sk_make).

Local Definition storage_mark(p:prog 64):bool:=
match p with Call(Some(None,None))f
[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v] =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&bool_decide(off=n2w 24) &&
bool_decide(k=strlit "k") &&bool_decide(v=n2w 1)
| _=>false end.

Local Definition YdFJ(p:prog 64):bool:=
match p with
| Seq a b=>storage_mark a &&negb(storage_mark b)
| DecCall k One f _ b=>storage_mark b&&bool_decide(k=strlit "k")&&bool_decide(f=strlit "sk_make")
| _=>false end.

Local Definition Ygwt(p:prog 64):bool:=
match p with Seq a _=>storage_mark a|_=>false end.
Local Definition YjLG:=Eval vm_compute in call_closure 5000[](Qdc.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))YjLG.
Local Definition Yfgu(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")&&negb(storage_mark p)
| _=>false end.

Local Example storage_mark_checked:
YAm storage_mark YdFJ Yl2 /\
excludes_site(YhI storage_mark YdFJ)(fun _=>true)clear_storage=true /\
forallb(YaE Yfgu in_clear)(functions guestAst)=true /\
excludes_site Yfgu in_clear clear_storage=true /\
forallb(YaE Ygwt in_clear)(functions guestAst)=true /\
excludes_site Ygwt in_clear clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example storage_key_decl:
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yxy,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[in_clear].

Local Lemma YgMi {F}(en caller:state 64 F)site args:
code en=Yi ->reached clear_storage en site caller ->
YJ site(strlit "htab_set")args ->storage_mark site=true.
Proof.
intros Code At Call.
destruct storage_mark_checked as(_ & _ & Sites & Safe & _).
pose proof(YaT _ _ Sites _ _ _ _ Code Safe At)as Good.
destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];
cbn[Yfgu]in Good;apply Bool.negb_false_iff;exact Good.
Qed.

Theorem YfEu {F}(en caller:state 64 F)site args buf:
code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->
YJ site(strlit "htab_set")args ->Ya caller(strlit "k")buf.
Proof.
intros Code Buf Fit At Call.
destruct storage_mark_checked as((Decl & Parents) & Root & _ & _ & Local & Scope).
pose proof(YgMi en caller site args Code At Call)as Mark.
destruct(Ygb storage_mark YdFJ Yl2 Decl Parents clear_storage en caller site
Code Root eq_refl At Mark)as(p & s & Visit & Edge & [Parent|(f & xs & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(YaT _ _ Local _ _ _ _ Code Scope Visit)as Only.
pose proof(YN _ _ Code _ _ Visit)as Cs.
destruct p;try discriminate Parent.
- change(storage_mark p1=false)in Only.
change(storage_mark p1 &&negb(storage_mark p2)=true)in Parent.
rewrite Only in Parent;discriminate Parent.
- destruct s0;try discriminate Parent.
cbn[YdFJ]in Parent;apply andb_true_iff in Parent as[Both Name];apply andb_true_iff in Both as[_ Slot].
apply bool_decide_spec in Name,Slot;subst.
inversion Edge;subst.
+ match goal with Entry:QJ.entry_call s(strlit "sk_make")_ _ _ _|-_ =>
pose proof Entry as(vs & Operands & Lookup & Tick);
pose proof(Yai s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->
end.
discriminate Mark.
+ match goal with Entry:QJ.entry_call s(strlit "sk_make")_ _ _ _|-_ =>
pose proof Entry as(vs & Operands & Lookup & Tick);
pose proof(Yai s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->
end.
assert(ReachedKey:reached clear_storage en Yxy(set_locals ls(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Visit _);eapply bound_run;eassumption. }
assert(Global:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "sk_buf")=Some(ValWord buf)).
{ rewrite(Ym2 en _ _ _(or_intror(or_introl eq_refl))Code ReachedKey);
[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]. }
match goal with KeyRun:evaluate(Yxy,set_locals ls(dec_clock s))=(Some(panSem.Return ?ret),_)|-_ =>
pose proof(YD8(set_locals ls(dec_clock s))_ buf ret Cs Global Fit KeyRun)as ->
end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Local Lemma Ylmy p args:
storage_mark p=true ->YJ p(strlit "htab_set")args ->
exists field value,args=[field;Var Local(strlit "k");value].
Proof.
intros Mark Call;unfold storage_mark in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
cbn[YJ]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix _];apply andb_true_iff in Prefix as[_ Key].
apply bool_decide_spec in Key;subst;eauto.
Qed.

Local Example storage_mark_decl:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YbcF {F}(en caller:state 64 F)site args buf ls rt:
code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->
YJ site(strlit "htab_set")args ->
QJ.entry_call caller(strlit "htab_set")args(Yh guestFn_htab_set)ls rt ->
Ya(set_locals ls(dec_clock caller))(strlit "key")buf.
Proof.
intros Code Buf Fit At Call Enter.
pose proof(YfEu en caller site args buf Code Buf Fit At Call)as Key.
destruct(Ylmy site args(YgMi en caller site args Code At Call)Call)
as(field & value & ->).
destruct Enter as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(eval caller field)as[tab|]in Args;[|discriminate Args].
destruct(eval caller value)as[val|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ At),storage_mark_decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qblz.

Module Qb3d.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY Qjc QT QU QZ QaI QQ Qgr Qmy Qbf QaG QHK QaxT QN Qaq Qar QaO Qsz Qad Qa4 Qng QaT QeE Qcd Qae.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YdS7 {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YLE s hp r key ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/YfH s tx peer) ->YfH t tx peer) /\
forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(Yb9U s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(stop & target & Stop & Span & Address & Size & New & Tables & Keep).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(YpT t hp stop other(proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(Yed s t hp other Row Domain Byte).
assert(Apart:Yat(YV other)r).
{ exact(Ya84 s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(YjU s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run
b len a Low Len Top((proj1(YeZ _ _))Apart b len Seg)Cell).
Qed.

Theorem YkRL {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YLE s hp r key ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/YfH s tx peer) ->YfH t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(YdS7 s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(Tables & Cells & Links & Regions).
exact(conj Tables(conj Cells Links)).
Qed.

Theorem YdS8 {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))
key hp(Yas r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/YfH s tx peer) ->YfH t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
exact(YkRL s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit(or_introl Key)Map T K V Run).
Qed.
End Qb3d.

Module QaQ9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QY QT QaA Qf8 Qbwv QcF9 QbC4 QaqP QU Qax Qdl QZ Qbjx QQ Qa6 Qgr Qdc QeV Qa9 QPV Qab Qd7 QJz QeR Qag QbW Qaf Qao Qaq6 QJ Qbv Qblz QaG QQ3 Qb3d QN Qaq Qar Qaz Qby QaO Qsz Qad Qa4 Qeu Qam Qng QaT QAy Qcd Qae.

Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Abbreviation Yxy := (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdc.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(YaE clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yxy,One)) /\
Yeu(strlit "htab_set")=true /\Yeu(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YR3 {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
reached clear_storage en site caller ->YJ site f args ->storage_clear_summarized_call f=true ->
R caller /\YbS caller bs tx /\YbT caller tx /\
(forall spec,List.In spec tx_rows ->YfH caller tx spec) /\
(forall off,off+8<=72 ->Yj caller tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a) /\
(forall a,YA msg 176 a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>R s /\YbS s bs tx /\YbT s tx /\
(forall spec,List.In spec tx_rows ->YfH s tx spec) /\
(forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,YA msg 176 a ->memory s a=memory en a)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(Yz3 s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,Yj t tx off=Yj s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(Yhg s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(YAf s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(YavQ clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix(reached_root _ _)(conj Ready(conj Reads(conj Floor(conj Linked(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t(Ydf _(@YbP F 10)p Good s t r
(YN _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t(@YbP F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcG s t(strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
assert(Operand:Ya z(strlit "key")(YE bs)).
{ exact(YbcF en s p xs(YE bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yj z tx 24=Word(Yv row) ->
Ybb z hp row ->YaM z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(Yj z tx 24=Word(Yv current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya6 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yo z hp ->Yj z tx 24=Word(Yv row) ->
Ybb z hp row ->Ya z(strlit "key")key ->YaM z hp row /\
YIV(Yv row)(array_order(table_arrays_at row))
(YcT(table_arrays_at row))key hp(Yas row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YE bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row(Yv row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold Yo in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(Ya6 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(Yb1I z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
destruct(YgWL en z t bs pl rows n bo arr tx log builder msg fence first
ret Map Tables Indexes Entered Supported Run)as(Next & ReadNext).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YZb en z tx(proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(YdS8 z t bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query
(path_mapped _ _ _ _ Map Entered)T K V Run)as(_ & RecordCell & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(Yhg z t tx Ordered);intros spec MemberSpec.
exact(RecordCell(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(or_intror(Links spec MemberSpec))).
* split.
{ intros off FitOff;rewrite RecordCell by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High.
rewrite(Yczu en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run High).
exact(Scratch a High). }
intros a Cell.
rewrite(YkPE en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run Cell).
exact(Message a Cell).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcG s t(strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en Yxy z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym2 en z clear_storage Yxy
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(Yb9m z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(Yjn z t(YE bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Names).
assert(Buffer:YR bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(YSg z t bs pl rows n bo arr tx log builder msg fence first
hp hp(YE bs)64 Tables Ptr Stop(N.le_refl _)Buffer(proj2 Order)Domain Byte Writes)as(Keep & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(Yhg z t tx Ordered);intros spec MemberSpec.
exact(Keep(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(Links spec MemberSpec)).
* split.
{ intros off FitOff;rewrite Keep by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High;rewrite Words;[exact(Scratch a High)|right].
change(w2n hp<=scratchStart)in Hi;pose proof(proj2 Order);lia. }
intros a Cell;rewrite Words;[exact(Message a Cell)|right].
unfold YA in Cell;pose proof(proj2 Order);lia.
Qed.

Theorem YbIk {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
reached clear_storage en site caller ->YJ site f args ->storage_clear_summarized_call f=true ->
R caller /\YbS caller bs tx /\YbT caller tx /\
(forall spec,List.In spec tx_rows ->YfH caller tx spec) /\
(forall off,off+8<=72 ->Yj caller tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
destruct(YR3 en caller site f args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked At Call Marker)
as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Links(conj Cells Scratch))))).
Qed.
End QaQ9.

Module QXG.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qas QY QZ QaD Qge Qbn QeR QCQ Qbf QaG Qaq Qar Qad Qae.

Open Scope N_scope.

Theorem YahA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YbS s bs tx ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\YbS t bs tx.
Proof.
intros Tables Read Ptr Stop Al Span Before After BG TG Domain Byte Write.
split.
- exact(YaRs s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After BG TG Domain Byte Write).
- pose proof Tables as(h & past & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
refine(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Read Ptr Stop(proj1 Span)Domain Byte _ _ _).
+ unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(J:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents B Wide b len Seg)
as(_ & _ & Top).
specialize(Away log YH b len J Seg).
unfold YA in Cell;unfold YS in Away;apply Write;lia.
Qed.
End QXG.

Module Qa9A.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QY QT QDp QU QZ QaD Qge QaI QQ Qgr QPV Qab Qbn QeR QfY Qac Qag QbW QJ Qie QXG QaG QcGa QHK QQ3 QbOr Qb3d Qar QaO Qsz Qad Qa4 Qeu Qng QaT Qcd Qae.

Import Qaq.

Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation jset := (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YaDM {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yv row) ->Ybb z hp row ->
Ya z(strlit "key")key ->Yas row=20 ->w2n tx+72<=w2n(Yv row) ->
YLE z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
forall a,YA msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(YyG en s tx(proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(YCk jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\YbS z bs tx).
{ apply(YahA s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
destruct(YSg s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YH Tables Ptr Stop(proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:Yas row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yv row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaM z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(Yj z tx 16=Word(Yv current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya6 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
Yaj z base off(Yv q) ->YaM z stop q ->
Yat(YR bs pl rows n bo arr tx log builder fence first)q ->
Yat(YV q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(Ybyn z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(Ye3R z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast & ReadsLast).
destruct(YdS7 z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_ & CellsLast & LinkedLast & Message).
split;[exact(Ycd last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(YdD last t bs tx End ReadsLast)|split;[|split]].
- apply(Yhg s t tx Floor);intros spec MemberSpec.
change(Yj(Yl t)tx(record_offset spec)=Yj s tx(record_offset spec)).
rewrite End;change(Yj last tx(record_offset spec)=Yj s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YAf last t tx spec(f_equal(@Yx F)End)
(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros a Cell.
assert(OwnMsg:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Within:YA fence(w2n first-w2n fence)a)by(unfold YA in *;lia).
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold YA in Cell;apply Write;[left;lia|lia].
Qed.
End Qa9A.

Module QdrC.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU QZ QaL QnD QQ Qgr Qa9 QeR QbW Qjo Qe0 QkQ QaG QbOr Qaq Qar QaO Qad Qa4 QaT Qcd.

Open Scope N_scope.

Theorem YkXK {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first spec hp selected ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
let owns:=YR bs pl rows n bo arr tx log builder fence first in
R s ->YbS s bs tx ->List.In spec tx_rows ->record_offset spec<>8 ->
Yj s tx(record_offset spec)=Word(Yv selected) ->YaM s hp selected ->Yo s hp ->
mapped s ->Ya s(strlit "t")(Yv selected) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx.
Proof.
intros R owns Tables Reads Member Different Field Row Ptr Map Tab Run.
pose proof(proj1 Map)as Code.
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yo s frontier ->
YaP s tx spec row ->Ybb s frontier row ->
YWK t frontier(Yv row)(Yas row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=selected)
by(apply(Ya6 s hp hp row selected Ready(proj1 Row));congruence).
subst row;exact(proj1(Yadt s t hp selected ret(proj1 Row)(proj2 Row)Code Tab Run)). }
destruct(Ycz6 s t bs pl rows n bo arr tx log builder msg fence first transaction_fields
spec(Yv selected)ret Tables Member Field Map Tab Run Contents)as(TablesT & Keep & High).
split;[exact TablesT|].
pose proof Tables as(h & past & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(PtrT:Yo t hp)
by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
refine(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr PtrT(N.le_refl _)Domain Byte _ _ _).
- unfold Yj;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Live _ b len cell Seg Cell.
pose proof(Ybyn s bs pl rows n bo arr tx log builder msg fence first
hp spec selected Tables Ptr Member Different Field(proj1 Row)base off q Which Slot Live)as ApartRows.
apply(Yu7 s t selected hp ret(proj1 Row)Code Tab Run).
intros(addr & size & Target & CellIn).
pose proof(ApartRows b len addr size Seg Target)as Disjoint.
unfold YS in Disjoint;unfold YA in *;lia.
Qed.
End QdrC.

Module QcYA.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU QZ QaI QnD QQ Qgr Qa9 QbW Qe0 Qjo QkQ QaG QaxT QN Qaq Qar QaO Qad Qng QaT QeE Qcd Qae.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YgXk {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->
mapped s ->Ya s(strlit "t")(Yv r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/YfH s tx peer) ->YfH t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Map T Run.
pose proof(proj1 Map)as Code.
destruct(Yadt s t hp r ret(proj1 Linked)(proj2 Linked)Code T Run)as(Deleted & Links).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yo s frontier ->
YaP s tx spec row ->Ybb s frontier row ->
YWK t frontier(Yv row)(Yas row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=r)by(apply(Ya6 s hp hp row r Ready(proj1 Linked));congruence).
now subst row. }
destruct(Ycz6 s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec(Yv r)ret Layout Member Slot Map T Run Contents)as(Tables & Keep & High).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(Stop:Yo t hp)
by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists hp,r;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(proj1 Linked)as(Base & Width & Wide & _);exact(conj(conj Base(conj Width(conj Wide Deleted)))Links).
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists hp,other;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(Yed s t hp other Row Domain Byte).
assert(Apart:Yat(YV other)r).
{ exact(Ya84 s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell;apply(Yu7 s t r hp ret(proj1 Linked)Code T Run).
intros(addr & size & Target & CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold YS in Disjoint;unfold YA in *;lia.
Qed.
End QcYA.

Module QcGb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QP5 QU QaD Qge QQ QPV Qab Qbn QJz QeR Qac Qag QbW QJ QdrC QaGw QXG QaG QcYA QQ3 Qar QaO Qad Qeu Qng QaT Qcd Qae.

Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YgWQ {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Reads & Ordered & Link);split.
- exact(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv u v bs tx Reads(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(YAf u v tx spec Data Dom Byte(Link spec Member)). }
destruct(YVF en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(Yayf clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same s t Early Domain Byte(conj Layout(conj Indexes(conj Floor Links)))).
- assert(Frame:YwP s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
destruct(YahA s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Indexes Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)as(_ & ReadsZ).
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
destruct(YSg s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YH Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Ordered:YbT z tx).
{ apply(Yhg s z tx Floor);intros spec Member;exact(Old _(transaction_field_fits spec Member)). }
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:YaM z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(Yj z tx 32=Word(Yv current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya6 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
destruct(YkXK z last bs pl rows n bo arr tx log builder msg fence first
storage_outer_row stop row value Tables ReadsZ Member ltac:(discriminate)Slot
Selected Stop M T Eval)as(TablesLast & ReadsLast).
destruct(YgXk z last bs pl rows n bo arr tx log builder msg fence first
stop storage_outer_row row value Tables Member Slot Selected Stop M T Eval)as(_ & CellsLast & LinkedLast).
apply(Same last t(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
split;[exact TablesLast|split;[exact ReadsLast|split]].
+ apply(Yhg z last tx Ordered);intros spec MemberSpec;exact(CellsLast _(transaction_field_fits spec MemberSpec)).
+ intros spec MemberSpec;exact(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec)))).
Qed.
End QcGb.

Module QaZ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe QaB Qci QjN QT Qbu QaM Qac Qag Qaf QJ Qbs QN Qc0 Qav.

Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Definition Y4w:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Definition YHn:=Call(Some(None,None))(strlit "jdel")Y4w.
Local Definition Ye1n:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition YipL:=Seq YHn Ye1n.
Local Definition after_lookup:=
match clear_storage with Dec _ _ _(DecCall _ _ _ _ body)=>body|_=>Skip end.
Local Definition Yep7:=match after_lookup with Seq p _=>p|_=>Skip end.
Local Definition on_hit:=match after_lookup with Seq _ q=>q|_=>Skip end.
Local Definition lookup_mark(p:prog 64):=
match p with Seq(If _(panLang.Return _)Skip)(Dec _ _ _ _)=>true|_=>false end.
Local Definition YipM(p:prog 64):=
match p with Seq(Call _ f _)(panLang.Return _) => bool_decide(f=strlit "jdel")|_=>false end.

Local Example clear_prefix_checked:
prefix_target lookup_mark[]clear_storage=Some after_lookup /\
prefix_target YipM[]on_hit=Some YipL /\
arithmetic_read_only(arithmetic_reader 10)(before_mark lookup_mark clear_storage)=true /\
arithmetic_read_only(arithmetic_reader 10)Yep7=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example after_lookup_shape:after_lookup=Seq Yep7 on_hit.
Proof. reflexivity. Qed.

Local Example journal_delete_decl:
FLOOKUP Yi(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem Yatm {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
Yx t=Yx s \/
exists caller en last value,reached clear_storage s YHn caller /\
reached clear_storage s journal_del en /\Yl en=Yl caller /\
evaluate(journal_del,en)=(Some(panSem.Return value),last) /\Yl t=Yl last.
Proof.
intros Code Run.
destruct clear_prefix_checked as(Lookup & Delete & Pure & Guard).
destruct(YgP _ _ _ _ Lookup _ _ _ _ _(reached_root _ _)Run)
as(u & result & Path & At & _ & Suffix).
destruct(Yjy _ _ _ _ _ Path _ _ Suffix)as(v & Full & Frame).
rewrite Run in Full;injection Full as <-.
rewrite after_lookup_shape in At,Suffix.
rewrite evaluate_eqn in Suffix;cbn[evaluate_body]in Suffix;rewrite fix_clock_evaluate in Suffix.
destruct(evaluate(Yep7,u))as[[out|]z]eqn:Gate.
- left;assert(Out:out=panSem.Return ret)by(congruence);assert(EndState:z=result)by(congruence).
subst out z.
destruct(YfW _ _ _ _ _ Path)as(mid & Prefix & Entry).
pose proof(Ydf _(@YbP F 10)
_ Pure s mid None Code Prefix)as Begin.
pose proof(Ydf _(@YbP F 10)
_ Guard u result(Some(panSem.Return ret))
(YN _ _ Code _ _ At)Gate)as End.
change(Yx(Yl t)=Yx s).
rewrite Frame;change(Yx result=Yx s).
now rewrite End,<-Entry,Begin.
- pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Hit.
destruct(YgP _ _ _ _ Delete _ _ _ _ _ Hit Suffix)
as(caller & stop & Cut & Tail & _ & Exec).
destruct(Yjy _ _ _ _ _ Cut _ _ Exec)as(w & Whole & Same).
rewrite Suffix in Whole;injection Whole as <-.
destruct(YaB YHn Ye1n caller stop ret eq_refl Exec)
as(after & Call & Return).
unfold Ye1n in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return.
injection Return as <- <-.
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Seen.
destruct(YbI _ _ _ _ _ Call Logic.I)
as(vs & body & ls & rt & value & last & Args & Look & Body & _ & ->).
assert(Entered:entry_call caller(strlit "jdel")Y4w body ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply YkY;exact Call]]. }
pose proof(YN _ _ Code _ _ Seen)as C.
unfold lookup_code in Look;rewrite C,journal_delete_decl in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
right;exists caller,(set_locals ls(dec_clock caller)),last,value.
split;[exact Seen|split;[|split;[reflexivity|split;[exact Body|]]]].
+ exact(reached_child _ _ _ _ _ _ Seen(called_run _ _ _ _ _ _ _ Entered)).
+ now rewrite Frame,Same.
Qed.
End QaZ4.

Module QaYM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QY QT QcGb Qbwv QcF9 QaQ9 QaD QQ Qa6 QJz QeR Qac Qag QaG QN Qaq Qaz QaZ4 Qby QaO Qeu Qng QaT QAy.

Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation journal_del := (Yh guestFn_jdel).

Theorem Y13 {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YA msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Indexes & Ordered & Linked);split.
- exact(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yatm en t ret(proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live & Indexes & Ordered & Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked
(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
- destruct(YR3 en caller(YHn)(strlit "jdel")Y4w
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(Ym2 en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Same last t(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(YgWQ en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))
as(Live & IndexesLast & OrderedLast & LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+ intros a High;change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(Yczt en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(Yl z)a=memory en a);rewrite Entry;exact(Scratch a High).
+ intros a Cell;change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(YkPC en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(Yl z)a=memory en a);rewrite Entry;exact(Message a Cell).
Qed.

Theorem YgWP {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
destruct(Y13 en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Run)
as(Tables & Indexes & Ordered & Linked & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End QaYM.

Module QaDR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QY QT Qbpt Qa9A QU QaD QQ Qa6 Qab QJz QeR Qac Qag Qaf QJ Qei QaYM QaG QHK QN Qar Qaz Qby QaO Qsz Qad Qa4 Qeu Qng QaT QAy.

Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=
commit_writer f||arithmetic_reader 10 f||
match fuel with
| O=>false
| S k=>match FLOOKUP Yi f with
| Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p
| None=>false
end
end.

Local Example commit_control:
checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.

Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.

Import Qaq.

Theorem YYz {F}(en t:state 64 F)ret(P:state 64 F->Prop):
code en=Yi ->
(forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v) ->
YwI commit en P commit_writer ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->P en ->P t.
Proof.
intros Code Same Writers Run Seed.
assert(Callees:forall fuel,YwI commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;
cbn[indexed_commit_callee]in Check;
repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[
pose proof(YN _ _ Code _ _ Visit)as C;
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);
exact(Same(Yl u)(Yl v)
(@YbP F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B Inv)].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
exact(YKw commit en P Code(fun _=>false)(indexed_commit_callee fuel)
IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Same(Yl t)t eq_refl eq_refl eq_refl).
exact(YKw commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _
(reached_root _ _)Run Logic.I(Same en(Yl en)eq_refl eq_refl eq_refl Seed)).
Qed.

Theorem YgWN {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->
reached jset before(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yv row) ->Ybb z hp row ->
Ya z(strlit "key")key ->Yas row=20 ->w2n tx+72<=w2n(Yv row) ->YLE z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YA msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec) /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,YA msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Indexes & Ordered & Linked & Scratch & Message);split.
- exact(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:YwI commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Scratch & Message).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(YaDM en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High.
rewrite(Ybkc en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y13 u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(YYz en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))).
Qed.

Theorem YkQp {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->
reached jset before(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yv row) ->Ybb z hp row ->
Ya z(strlit "key")key ->Yas row=20 ->w2n tx+72<=w2n(Yv row) ->YLE z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
destruct(YgWN en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run)
as(Tables & Indexes & Ordered & Linked & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End QaDR.

Module QBZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QY QT QCT QU QaD QQ Qa6 QeR QaDR QaG QN Qar Qaz Qby Qsz Qeu Qng QaT Qae.

Open Scope N_scope.

Definition Yol tx(key:word 64):=
w2n key+27<=w2n(tx:word 64)+72 \/(w2n Yy<=w2n key /\w2n key+20<=dimword 64).

Theorem YkQn {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya en(strlit "addr")address ->Yol tx address ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(YkQp en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx3 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End QBZ.

Module Qbpu.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QQk Qav4 QT Qvz QQ QeR QaG QN Qad Qbo Qeu Qng QaT Qae.

Open Scope N_scope.

Local Abbreviation copy_body := (Yh guestFn_acct_copy).

Theorem YaZn {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
table_heap_frame s t hp(Yaa hp(n2w 56)).
Proof.
intros Map Ptr Al Hi Run.
destruct(YfmT s t hp ret Map Ptr Hi Run)as(_ & Span & G & Keep).
set(next:=Yaa hp(n2w 56))in *.
assert(Aligned:aligned 3 next).
{ apply aligned_iff in Al;apply aligned_iff.
change(w2n hp mod 8=0)in Al.
unfold next;change 56 with(8*7);rewrite YbTD by
(try exact Al;change(w2n Yy)with 2952790016 in Hi;
change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
constructor.
- exact Ptr.
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Aligned.
- lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Domain.
- exact Byte.
- exact Keep.
Qed.

Theorem YkPg {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Run.
pose proof Layout as(hp & old & fresh & warm & Ptr & Align & Hi & _).
exact(YrL s t bs pl rows n bo arr tx log builder msg fence first
hp(Yaa hp(n2w 56))Layout Indexes Floor Links(YaZn s t hp ret Map Ptr Align Hi Run)).
Qed.
End Qbpu.

Module QaJe.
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
Import QT QU QEl Qax Qch Qdc Qaf Qao QJ QcR QN Q8m.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation Ybpq := (strlit "modify_state_commit").

Local Definition YeiR(p:prog 64):bool:=
match p with Seq a(DecCall _ _ f _(Seq(If _ _ _) (panLang.Return _))) =>
invokes_name(strlit "set_account")a && bool_decide(f=strlit "acct_is_empty")
| _=>false end.

Local Definition Yd2z key account(p:prog 64):bool:=
match p with panLang.Call(Some(None,None))f[Var Local k;Var Local v] =>
bool_decide(f=Ybpq) && bool_decide(k=key) && bool_decide(v=account)
| _=>false end.

Local Definition YbkO:=Yd2z(strlit "sender")(strlit "s").
Local Definition Ya72:=Yd2z(strlit "recipient")(strlit "r").
Local Definition transfer_names:=Eval vm_compute in call_closure 5000[](Qdc.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition other_commit p:=invokes_name Ybpq p &&negb(YbkO p ||Ya72 p).
Local Definition YauZ mark(p:prog 64):bool:=
match p with Seq a b=>mark a &&negb(mark b)|_=>false end.

Local Example commit_origins_checked:
YAm YeiR Yl2(fun f=>bool_decide(f=Ybpq)) /\
excludes_site(YhI YeiR Yl2)(fun _=>true)move=true /\
forallb(YaE other_commit transfer_callee)(functions guestAst)=true /\
excludes_site other_commit transfer_callee move=true /\
YAm YbkO(YauZ YbkO)Yl2 /\
excludes_site(YhI YbkO(YauZ YbkO))(fun _=>true)move=true /\
forallb(YaE(YauZ YbkO)transfer_callee)(functions guestAst)=true /\
scoped_slot(strlit "sender")(YauZ YbkO)transfer_callee move=true /\
YAm Ya72(YauZ Ya72)Yl2 /\
excludes_site(YhI Ya72(YauZ Ya72))(fun _=>true)move=true /\
forallb(YaE(YauZ Ya72)transfer_callee)(functions guestAst)=true /\
scoped_slot(strlit "recipient")(YauZ Ya72)transfer_callee move=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example commit_decl:
FLOOKUP Yi Ybpq=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[transfer_callee].

Local Lemma YfFL key account site args:Yd2z key account site=true ->
YJ site Ybpq args ->args=[Var Local key;Var Local account].
Proof.
intros Mark Call;unfold Yd2z in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
cbn[YJ]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix V];apply andb_true_iff in Prefix as[_ K].
apply bool_decide_spec in K,V;subst;reflexivity.
Qed.

Local Lemma YfFD {F}(s:state 64 F)operand account key ls rt:
code s=Yi ->Ya s operand key ->
QJ.entry_call s Ybpq[Var Local operand;Var Local account]commit ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Key(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(FLOOKUP(locals s)account)as[v|]in Args;[injection Args as <-|discriminate].
unfold lookup_code in Lookup;rewrite Code,commit_decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Local Lemma YgLq {F}(en caller:state 64 F)mark site:
YAm mark(YauZ mark)Yl2 ->
excludes_site(YhI mark(YauZ mark))(fun _=>true)move=true ->mark move=false ->
code en=Yi ->reached move en site caller ->mark site=true ->
exists p,reached move en p caller /\YauZ mark p=true.
Proof.
intros(Decl & Parents)Root Off Code At Mark.
destruct(Ygb mark(YauZ mark)Yl2 Decl Parents move en caller site
Code Root Off At Mark)as(p & s & Visit & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[YauZ]in Good;apply andb_true_iff in Good as[Left Right].
inversion Edge;subst.
- exists(Seq site p2);split;[exact Visit|unfold YauZ;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Theorem YND {F}(en seen:state 64 F)sender recipient:
code en=Yi ->Ya en(strlit "sender")sender ->
Ya en(strlit "recipient")recipient ->reached move en commit seen ->
Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Sender Recipient Visit.
destruct commit_origins_checked as((Decl & Parents) & Root & Only & InRoot &
SenderOrigin & SenderRoot & StableSender & ScopedSender &
RecipientOrigin & RecipientRoot & StableRecipient & ScopedRecipient).
destruct(Ygb YeiR Yl2(fun f=>bool_decide(f=Ybpq))
Decl Parents move en seen commit Code Root eq_refl Visit eq_refl)
as(site & caller & At & _ & [Off|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Invoke:invokes_name Ybpq site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(YaT _ _ Only _ _ _ _ Code InRoot At)as Safe.
unfold other_commit in Safe;rewrite Invoke in Safe.
assert(C:code caller=Yi)by exact(YN _ _ Code _ _ At).
destruct(YbkO site)eqn:From.
- rewrite(YfFL _ _ _ _ From Call)in Entry.
left;refine(YfFD caller(strlit "sender")(strlit "s")sender ls rt C _ Entry).
destruct(YgLq en caller YbkO site SenderOrigin SenderRoot eq_refl Code At From)
as(p & P & Mark).
unfold Ya;rewrite(YbkF(strlit "sender")(YauZ YbkO)transfer_callee
StableSender move ScopedSender en caller p Code P Mark);exact Sender.
- assert(To:Ya72 site=true)by(destruct(Ya72 site);[reflexivity|discriminate Safe]).
rewrite(YfFL _ _ _ _ To Call)in Entry.
right;refine(YfFD caller(strlit "recipient")(strlit "r")recipient ls rt C _ Entry).
destruct(YgLq en caller Ya72 site RecipientOrigin RecipientRoot eq_refl Code At To)
as(p & P & Mark).
unfold Ya;rewrite(YbkF(strlit "recipient")(YauZ Ya72)transfer_callee
StableRecipient move ScopedRecipient en caller p Code P Mark);exact Recipient.
Qed.
End QaJe.

Module Q6Q.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QBZ QU Qbpu QaD QQ Qa6 QeV Qab Qd7 Q4K Qaf Qao QJ Qbv QN QdY Qaz Qby Qam QAy QaJe.

Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).
Local Abbreviation copy_body := (Yh guestFn_acct_copy).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).

Local Example transfer_writers_checked:
FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
Yeu(strlit "acct_copy")=true /\Yeu(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem Yf9U {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Yol tx sender ->Yol tx recipient ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ forall a,Parameters.scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(Ym2 en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,Ya z(strlit "addr")address /\Yol tx address).
{ destruct(YND en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address & Addr & Range).
destruct(YkQn z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New & NewIndexes & NewFloor & NewLinks & High).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))High).
Qed.

Theorem YkQs {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Yol tx sender ->Yol tx recipient ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run.
exact(proj1(Yf9U en z t bs pl rows n bo arr tx log builder msg fence first sender recipient ret
M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run)).
Qed.

Theorem YjaN {F}(en caller:state 64 F)site bs pl rows n bo arr tx log builder msg fence first sender recipient:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Yol tx sender ->Yol tx recipient ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
(forall p args,YJ p(strlit "get_account")args ->
YcC move_body en R p(strlit "get_account")args) ->
reached move_body en site caller ->Yaia site=true ->R caller.
Proof.
intros R Map Ready Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Read At Mark.
refine(YaZs en caller site R Map Ready _
(fun p Good=>YkQ5 en p bs pl rows n bo arr tx log builder msg fence first Map Ready Read Good)
_ At Mark).
- intros s t;exact(Yeb s t bs pl rows n bo arr tx log builder msg fence first).
- intros p f args Allowed Here.
unfold transfer_writer in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[ReadName|CopyName]|WriteName].
+ apply bool_decide_spec in ReadName;subst f;exact(Read p args Here).
+ apply bool_decide_spec in CopyName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YcG s t(strlit "acct_copy")args body ls rt r(proj1 Ms)
(proj1(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)(proj1 transfer_writers_checked)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
destruct(Yeb s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)as(Layout & Indexes & Floor & Links).
exact(YkPg z t bs pl rows n bo arr tx log builder msg fence first
ret Ms Layout Indexes Floor Links Run).
+ apply bool_decide_spec in WriteName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YcG s t(strlit "modify_state_commit")args body ls rt r(proj1 Ms)
(proj2(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)(proj1(proj2 transfer_writers_checked))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached move_body en commit z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
exact(YkQs en z t bs pl rows n bo arr tx log builder msg fence first
sender recipient ret Map
(Yeb s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run).
Qed.
End Q6Q.

Module Qbpv.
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
Import QaQn QfI Qbe QaB QY QT QU Qvz QQ QanS Qab Qac Qag Qaf QJ Qbs QN QdY QadL Qad Qbo Qam QawJ Qav Qae.

Open Scope N_scope.

Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y7w(strlit "r"))
(Seq add_amount(Seq(YaqB(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yh guestFn_u256_add,fields)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem YkQT {F}(s t:state 64 F)(R:state 64 F->Prop)ret:
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp /\alignment.aligned 3 hp /\w2n hp<=w2n Yy) ->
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
destruct(YPO _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(YaB(Y7w(strlit "r"))_ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(Yagt before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaB add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(YcW copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(YN _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@YsA F 8(strlit "u256_add")eq_refl vals fn ls' sh
L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yx sum=Yx copied).
{ change(Yx(Yl sum)=Yx copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in *;rewrite Bind;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YbCk copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(YaB(YaqB(strlit "r"))_ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yy)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(YbWz sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yaa hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yo;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(YbAH sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yy);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YP _ _ _ _ Write(YP _ _ _ _ Add(YP _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaB commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply YoG in Return;subst finish.
destruct(YcW updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(Yai updated _ _ _ _ _ _ _ _(YN _ _(proj1 Map)_ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End Qbpv.

Module Q9W.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QBZ QU Qbpv Q6Q QaD QNI QaM QQ Qa6 Qab Qe7 Qd7 Qag Q4K Qaf Qao QJ Qbv Qaa QN QdY Qaz Qby Qam.

Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target YakY[]move=Some receiver_balance_suffix /\
YakY receiver_balance_suffix=true /\YJ receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.
End Q9W.

Module QcsO.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import QdV QaA QY QT QBZ QU Qarm QKh QaI QQ QeR QfY Qac Qag QbW QaG QHK QQ3 Qb3d QN QdY Qaq Qar QaO Qsz Qad Qa4 Qeu Qng QTw QaT Qcd.

Open Scope N_scope.

Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma YdD6 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YfH s tx account_reads ->YXW s tx.
Proof.
intros Tables(hp & row & Ptr & Field & Linked).
destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first
account_reads(Yv row)Tables read_row Field)
as(h & actual & Heap & _ & Address & (Slot & Width & _) & Ready & _).
assert(Eq:actual=row)by(exact(Ya6 s h hp actual row Ready(proj1 Linked)Address)).
subst actual;exists hp,row;exact(conj Ptr(conj Slot(conj Linked Width))).
Qed.

Theorem Yez6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yaj s tx 8(Yv row) ->YaM s hp row ->
Yas row=20 ->YLE s hp row addr) ->
evaluate(YdR 8 "addr",s)=(None,t) ->R t /\
forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables & (Read & Block) & Floor & Links).
destruct Read as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(YkP s t 8 "addr" tx(Yv row)addr(proj1 Map)Ts Slot Addr Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yeb s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:Yj en tx(record_offset account_reads)=Word(Yv row)).
{ change(Yj(Yl en)tx 8=Word(Yv row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Safe:YLE en hp row addr).
{ destruct(KeyRange hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(Yb8T s en hp row addr Entry Resident). }
destruct(YdS7 en fin bs pl rows n bo arr tx log builder msg fence first
hp account_reads row addr(n2w 1)ret TablesE read_row Field(YhL s en hp row Entry Linked)
PtrE Align Hi Safe Me T K V Body)as(New & Cells & Kept & Regions).
assert(Layout:Yak t bs pl rows n bo arr tx log builder msg fence first)
by(exact(Ycd fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->YfH t tx spec).
{ intros spec Member;exact(YAf fin t tx spec(f_equal(@Yx F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+ exact(YdD6 t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+ exact(Y4G s t bs pl rows n bo arr tx log builder msg fence first
account_reads "addr" addr Tables Block read_row Map Addr Run).
+ apply(Yhg en t tx OrderE);intros spec Member.
change(Yj(Yl t)tx(record_offset spec)=Yj en tx(record_offset spec)).
rewrite Exit;exact(Cells _(field_fit spec Member)).
+ exact LinksT.
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
End QcsO.

Module QcYB.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import QaA Qbb QY Qjc QT QU QlY QZ Qarm Qg6 QcsO QaI QQ Qgr Qa9 Qac Qag QbW Qmy Qbf QaG QHK QN Qaq QdY Qar QaO Qsz Qad Qa4 Qeu Qbm Qng QaT QeE Qcd.

Open Scope N_scope.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp item spec peer:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yj s bs 72=Word(Yv item) ->Ybb s hp item ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yv peer) ->
Ybb s hp peer ->Yat(YV peer)item.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Hp Fld BlockItem Member Slot TxItem.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(MemberBlock:List.In YaC(block_rows++[YaC]))
by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block MemberBlock)
as(pre & selected & post & Old & ((_ & Cell) & _)).
destruct(Ybg s tx _ fresh spec Tx Member)
as(earlier & kept & later & Fresh & ((_ & Other) & _)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(Yj s bs 72=Word(Yv selected))in Cell.
assert(First:selected=item).
{ apply(Ya6 s hp hp selected item(proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(Ya6 s hp hp kept peer(proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj(map Yv old)(map Yv fresh)Unique(Yv item)
(in_map Yv old item Selected)ltac:(rewrite Equal;exact(in_map Yv fresh peer Kept))).
Qed.

Theorem Yf9e {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yaj s bs 72(Yv row) ->YaM s hp row ->
Yas row=20 ->YLE s hp row addr) ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t /\
forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables & (_ & Block) & Floor & Links).
destruct Block as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(Yoj s t bs(Yv row)ret(proj1 Map)Bs Slot Run)
as(en & fin & value & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yeb s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:Yj en bs 72=Word(Yv row)).
{ change(Yj(Yl en)bs 72=Word(Yv row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(RowE:YaM en hp row)by(exact(YhL s en hp row Entry Linked)).
assert(MemberBlock:List.In YaC(block_rows++[YaC]))
by(apply in_or_app;right;left;reflexivity).
assert(Safe:YLE en hp row addr).
{ destruct(Supported hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(Yb8T s en hp row addr Entry Resident). }
destruct(Yb9U en fin bs pl rows n bo arr tx log builder msg fence first
block_fields YaC row hp addr(n2w 1)value TablesE MemberBlock Field RowE
PtrE Align Hi Safe Me T K V Body)
as(stop & target & Next & Span & Address & Size & New & TablesF & Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain & _ & Byte & _).
assert(Cells:forall off,off+8<=72 ->Yj fin tx off=Yj en tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->YfH fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h & peer & H & Peer & Row).
unfold Yo in PtrE,H;rewrite PtrE in H;injection H as <-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(YpT fin hp stop peer(proj1 Span)).
apply(Yed en fin hp peer Row Domain Byte).
assert(Apart:Yat(YV peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first
hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base & W & Wide & Contents).
destruct(Ycu en hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(YjU en fin hp row addr(n2w 1)value(proj1 RowE)PtrE Hi Me T K V Body
b len a Low Len Top((proj1(YeZ _ _))Apart b len Seg)Cell). }
assert(BlockF:YcB fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold Yj;rewrite(Keep bs 80).
+ exact Field.
+ left;left;left;split;reflexivity.
+ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(Yeb fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(conj TablesF(conj(conj(YdD6 fin bs pl rows n bo arr tx log builder msg fence first
TablesF(LinksF(Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF)
(conj(Yhg en fin tx OrderE(fun spec Member=>Cells _(field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End QcYB.

Module QdrD.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdV QaA QaB Qcp Qas QT QBZ QU QcYB QcsO QaI QQ Qn5 QKg Qab Qac Qag Qip QJ QHK QN Qaq QdY Qar Qsz Qad Qa4 Qcd.

Open Scope N_scope.

Local Abbreviation optional := (Yh guestFn_get_account_optional).
Local Abbreviation block_mark := (Yh guestFn_record_pre_state_read).

Section OptionalAccountFrame.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64)(tracked:word 64->Prop).
Local Abbreviation R := (fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.

Local Lemma YbZq(s t:state 64 F):
Yl t=Yl s ->R s ->R t.
Proof.
intro Frame;exact(Yeb s t bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
Qed.

Hypothesis TxKey:forall(s:state 64 F)hp row,R s ->Yo s hp ->Yaj s tx 8(Yv row) ->
YaM s hp row ->Yas row=20 ->YLE s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
Yo s hp ->Yaj s bs 72(Yv row) ->YaM s hp row ->Yas row=20 ->
YLE s hp row addr.
Hypothesis Owned:forall(s:state 64 F),R s ->forall a,tracked a ->
exists b len,YR bs pl rows n bo arr tx log builder fence first b len /\YA b len a.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
R t /\forall a,tracked a ->memory t a=memory s a.

Local Lemma Yd2o(s t:state 64 F):
R s ->(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory t a=memory s a) ->
forall a,tracked a ->memory t a=memory s a.
Proof.
intros Ready Frame a Track;destruct(Owned s Ready a Track)as(b & len & Region & Cell).
exact(Frame b len a Region Cell).
Qed.

Local Lemma YbZr(s t:state 64 F):
Yl t=Yl s ->forall a,tracked a ->memory t a=memory s a.
Proof. intros Frame a _;exact(f_equal(fun st=>memory st a)Frame). Qed.

Local Lemma YkQl s t ret:
reached root start block_lookup_tail s ->R s ->Ya s(strlit "addr")addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t /\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
destruct(YoL root start s t addr ret At
(proj1(path_mapped _ _ _ _ Map At))Ptr Run)as[Same|(mark & marked & before & last & value &
AtMark & Entry & Key & Write & ReadEntry & _ & AtRead & Read & Exit)].
- exact(conj(YbZq s t Same Live)(YbZr s t Same)).
- pose proof(YbZq s mark Entry Live)as Rm.
destruct(Yf9e mark marked bs pl rows n bo arr tx log builder msg fence first
addr value(path_mapped _ _ _ _ Map AtMark)Rm Key(fun hp row=>BlockKey mark hp row AtMark Rm)Write)
as(Updated & KeepMark).
destruct(Witness before last ret AtRead(YbZq marked before ReadEntry Updated)Read)as(Rlast & KeepRead).
split;[exact(YbZq last t Exit Rlast)|].
intros a Track.
rewrite(YbZr last t Exit a Track), (KeepRead a Track),
(YbZr marked before ReadEntry a Track), (Yd2o mark marked Rm KeepMark a Track).
exact(YbZr s mark Entry a Track).
Qed.

Theorem YgWO s t ret:
reached root start optional s ->R s ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t /\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
pose proof(path_mapped _ _ _ _ Map At)as Ms.
rewrite(proj1 installed_account_marks)in At,Run.
destruct(YaB(YdR 8 "addr") (Ymp optional)s t ret eq_refl Run)
as(u & Mark & Tail).
destruct(Yez6 s u bs pl rows n bo arr tx log builder msg fence first addr
Ms Live Ptr(fun hp row=>TxKey s hp row Live)Mark)as(Ru & KeepFirst).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Mark))as AtTail.
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u addr Ptr Mark)as Au.
destruct(Yxt _ _ u t addr ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- split;[exact(YbZq u t Same Ru)|].
intros a Track;rewrite(YbZr u t Same a Track).
exact(Yd2o s u Live KeepFirst a Track).
- pose proof(YbZq u mark Entry Ru)as Rm.
assert(Mm:mapped mark).
{ change(mapped(Yl mark));rewrite Entry;exact Mu. }
destruct(Yez6 mark marked bs pl rows n bo arr tx log builder msg fence first
addr Mm Rm AddrM(fun hp row=>TxKey mark hp row Rm)MarkM)as(Rmarked & KeepSecond).
destruct(YkQl marked last value
AtBlock Rmarked(YCw mark marked addr AddrM MarkM)Read)as(Rlast & KeepRead).
split;[exact(YbZq last t Exit Rlast)|].
intros a Track;rewrite(YbZr last t Exit a Track), (KeepRead a Track),
(Yd2o mark marked Rm KeepSecond a Track), (YbZr u mark Entry a Track).
exact(Yd2o s u Live KeepFirst a Track).
Qed.
End OptionalAccountFrame.

Section OptionalAccount.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64).
Local Abbreviation R := (fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Hypothesis TxKey:forall(s:state 64 F)hp row,R s ->Yo s hp ->Yaj s tx 8(Yv row) ->
YaM s hp row ->Yas row=20 ->YLE s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
Yo s hp ->Yaj s bs 72(Yv row) ->YaM s hp row ->Yas row=20 ->
YLE s hp row addr.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t.

Theorem YkQr s t ret:
reached root start optional s ->R s ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros At Live Ptr Run.
refine(proj1(YgWO root start bs pl rows n bo arr tx log builder msg fence first addr
(fun _:word 64=>False)Map TxKey BlockKey _ _ s t ret At Live Ptr Run)).
- intros u Ready a[].
- intros st fin value Visit Ready Read;split;[exact(Witness st fin value Visit Ready Read)|intros a[]].
Qed.
End OptionalAccount.
End QdrD.

Module Qnl.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qcp Qbb QY QT QBZ QU Qan Qaj QdrD QMX QaI QQ QbZ Qcs Qab Qai Qbn QbW QJ Qaa QaG QHK QKO QN Qaq QdY Qar QG QaO Qsz Qad Qa4 Qbm Qcd Qae.

Open Scope N_scope.

Local Abbreviation optional := (Yh guestFn_get_account_optional).

Definition YcL(bs addr:word 64):=
w2n addr+27<=w2n bs+80 \/(w2n Yy<=w2n addr /\w2n addr+20<=dimword 64).

Local Lemma block_read_table_after_record {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp row:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yaj s bs 72(Yv row) ->YaM s hp row ->
w2n bs+80<=w2n(Yv row).
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Group & _ & Bounds)
Heap Slot Linked.
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Member:List.In YaC(block_rows++[YaC]))
by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Member)
as(pre & chosen & post & Old & ((_ & Cell) & _)).
assert(InRow:List.In chosen((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready & Apart).
assert(Same:chosen=row).
{ apply(Ya6 s hp hp chosen row Ready(proj1 Linked));change(Yj s bs 72=Word(Yv chosen))in Cell;
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:YR bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybp;right;right;right;right;right;auto. }
assert(Head:YV row(Yv row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold YS in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.

Theorem Yb9n input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start optional s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
w2n YF<=w2n bs ->Ya s(strlit "addr")addr ->YcL bs addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(TxRange:Yol tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(YkQr optional s bs pl rows n bo arr tx log builder msg fence first addr
Ms _ _ _ s t ret(reached_root _ _)Live Key Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32)
(Yv row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row
(proj1 Ready)Heap Slot Linked);lia.
- intros u v value Witness Ready Read.
pose proof(Yn _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
exact(YkR1 input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.

Import QaI QHK Qaq.

Theorem YkQu input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start optional s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
R s ->w2n YF<=w2n bs ->Ya s(strlit "addr")addr ->
(forall u hp row,R u ->Yo u hp ->Yaj u tx 8(Yv row) ->
YaM u hp row ->Yas row=20 ->YLE u hp row addr) ->
(forall u hp row,reached optional s(Yh guestFn_record_pre_state_read)u ->
R u ->Yo u hp ->Yaj u bs 72(Yv row) ->
YaM u hp row ->Yas row=20 ->YLE u hp row addr) ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
R t /\forall a,YA msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
refine(YgWO optional s bs pl rows n bo arr tx log builder msg fence first addr
(YA msg 176)Ms TxKey BlockKey _ _ s t ret(reached_root _ _)Live Key Run).
- intros u Ready a Cell.
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & _).
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|].
unfold YA in *;lia.
- intros u v value Witness Ready Read.
pose proof(Yn _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
exact(Ye2a input ctxt initial k u v lower
bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
End Qnl.

Module QbOs.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QT QU QEl Qax Qch Qbi Qbz Qdc Qac Qaf Qao QJ QcR QN Qam.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation account := (Yh guestFn_get_account).
Local Abbreviation optional := (Yh guestFn_get_account_optional).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation get_optional := (strlit "get_account_optional").

Local Definition Ycxz f b key(p:prog 64):bool :=
match p with DecCall x One n[Var Local k]_ =>
bool_decide(x=b) && bool_decide(n=f) && bool_decide(k=key)
| _=>false end.

Local Definition sender_site := Ycxz get(strlit "s") (strlit "sender").
Local Definition recipient_site := Ycxz get(strlit "r") (strlit "recipient").

Local Definition YbBL(p:prog 64):bool :=
Ycxz get_optional(strlit "a") (strlit "addr")p &&
match p with DecCall _ _ _ _(Seq(If _ call _) (panLang.Return _)) =>
invokes_name(strlit "acct_empty")call
| _=>false end.

Local Definition YeMR(p:prog 64):bool :=
match p with Seq(panLang.Call _ f[panLang.Load One(Op asm.Add[Var Global x;Const off]);Var Local k;Const one])
(DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global y;Const next]);_]_) =>
bool_decide(f=strlit "htab_set") && bool_decide(g=strlit "htab_get") &&
bool_decide(y=strlit "ts") && bool_decide(next=n2w 16) &&
bool_decide(x=strlit "ts") && bool_decide(off=n2w 8) &&
bool_decide(k=strlit "addr") && bool_decide(one=n2w 1)
| _=>false end.

Local Definition transfer_names:=Eval vm_compute in call_closure 5000[](Qdc.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition Yd3o p :=
(invokes_name get_optional p && negb(YbBL p)) ||
(invokes_name get p && negb(sender_site p || recipient_site p)).

Local Definition sender_tail :=
match move with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.

Local Example read_origins_checked:
YAm YeMR Yl2(fun f=>bool_decide(f=get_optional)) /\
YAm YbBL Yl2(fun f=>bool_decide(f=get)) /\
excludes_site(YhI YeMR Yl2)(fun _=>true)move=true /\
excludes_site(YhI YbBL Yl2)(fun _=>true)move=true /\
forallb(YaE Yd3o transfer_callee)(functions guestAst)=true /\
excludes_site Yd3o transfer_callee move=true /\
forallb(YaE sender_site transfer_callee)(functions guestAst)=true /\
excludes_site sender_site transfer_callee sender_tail=true /\
transfer_callee get=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example sender_binding:move=DecCall(strlit "s")One get[Var Local(strlit "sender")]sender_tail.
Proof. reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[transfer_callee].

Local Lemma Ygc2 f site args:YJ site f args ->invokes_name f site=true.
Proof.
destruct site;cbn[YJ];try contradiction;intros[-> _];apply bool_decide_spec;reflexivity.
Qed.

Local Lemma YeWC f b key p args:
Ycxz f b key p=true ->YJ p f args ->
exists tail,p=DecCall b One f[Var Local key]tail /\args=[Var Local key].
Proof.
destruct p;try discriminate;destruct s;try discriminate.
destruct l as[|e[|? es]];try discriminate.
all:destruct e;try discriminate;destruct v;try discriminate.
cbn[Ycxz YJ];intros Pass[-> <-].
apply andb_true_iff in Pass as[Left Key];apply andb_true_iff in Left as[Bind _].
apply bool_decide_spec in Bind;apply bool_decide_spec in Key;subst.
eexists;split;reflexivity.
Qed.

Local Lemma Yjbx {F}(en caller:state 64 F)site:
code en=Yi ->reached move en site caller ->sender_site site=true ->site=move /\caller=en.
Proof.
intros Code Visit Mark.
destruct read_origins_checked as(_ & _ & _ & _ & _ & _ & Closed & Tail & Get).
destruct(Ya5 _ _ _ _ Visit)as[(-> & ->)|(? & ? & Step & Rest)];[auto|].
rewrite sender_binding in Step;inversion Step;subst.
- match goal with Entry:QJ.entry_call en get _ _ _ _|-_ =>
pose proof(Yeh _ _ Closed _ _ _ _ _ _ Code Entry Get)as Safe
end.
pose proof(YaT _ _ Closed _ _ _ _(Ye5 _ _ _ _ Code Step)Safe Rest)as No;congruence.
- pose proof(YaT _ _ Closed _ _ _ _(Ye5 _ _ _ _ Code Step)Tail Rest)as No;congruence.
Qed.

Theorem Yhjk {F}(en on:state 64 F)p:
code en=Yi ->reached move en p on ->YbBL p=true ->
exists site caller args ls rt,reached move en site caller /\YJ site get args /\
QJ.entry_call caller get args account ls rt /\p=account /\on=set_locals ls(dec_clock caller) /\
((caller=en /\args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail /\args=[Var Local(strlit "recipient")]).
Proof.
intros Code AtOp Wrapper;destruct read_origins_checked as(_ & (DeclGet & ParentsGet) & _ & RootGet & NoBad & NoRootBad & _).
destruct(Ygb YbBL Yl2(fun f=>bool_decide(f=get))DeclGet ParentsGet
move en on p Code RootGet eq_refl AtOp Wrapper)
as(site & caller & AtRead & _ & [Off|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Decl:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs & E & Lookup & Tick).
pose proof(Yai caller _ _ _ _ _ _ _ _(YN _ _ Code _ _ AtRead)Decl Lookup)as ->.
do 5 eexists;repeat first[eassumption|reflexivity|split].
pose proof(YaT _ _ NoBad _ _ _ _ Code NoRootBad AtRead)as Safe.
unfold Yd3o in Safe;rewrite(Ygc2 _ _ _ Call)in Safe.
destruct(sender_site site)eqn:Sender.
- destruct(Yjbx en caller site Code AtRead Sender)as(_ & ->).
destruct(YeWC _ _ _ _ _ Sender Call)as(_ & _ & ->);left;auto.
- assert(Recipient:recipient_site site=true)
by(destruct(recipient_site site);[reflexivity|apply orb_false_iff in Safe as[_ Bad];discriminate Bad]).
right;exact(YeWC _ _ _ _ _ Recipient Call).
Qed.

Theorem YccX {F}(en seen:state 64 F):
code en=Yi ->reached move en optional seen ->
exists site caller args ls rt op_ls op_rt,
reached move en site caller /\
YJ site get args /\
QJ.entry_call caller get args account ls rt /\
QJ.entry_call(set_locals ls(dec_clock caller))get_optional
[Var Local(strlit "addr")]optional op_ls op_rt /\
seen=set_locals op_ls(dec_clock(set_locals ls(dec_clock caller))) /\
((caller=en /\ args=[Var Local(strlit "sender")]) \/
exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail /\
args=[Var Local(strlit "recipient")]).
Proof.
intros Code Visit.
destruct read_origins_checked as((DeclOp & ParentsOp) & (DeclGet & ParentsGet) &
RootOp & RootGet & NoBad & NoRootBad & _).
destruct(Ygb YeMR Yl2(fun f=>bool_decide(f=get_optional))DeclOp ParentsOp
move en seen optional Code RootOp eq_refl Visit eq_refl)
as(p & on & AtOp & _ & [Off|(f & xs & ols & ort & Name & CallOp & EnterOp & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
pose proof(YaT _ _ NoBad _ _ _ _ Code NoRootBad AtOp)as Form.
unfold Yd3o in Form;rewrite(Ygc2 _ _ _ CallOp)in Form.
assert(Wrapper:YbBL p=true).
{ destruct(YbBL p);[reflexivity|discriminate Form]. }
assert(Operands:xs=[Var Local(strlit "addr")]).
{ assert(Mark:Ycxz get_optional(strlit "a")(strlit "addr")p=true).
{ unfold YbBL in Wrapper;apply andb_true_iff in Wrapper;tauto. }
destruct(YeWC _ _ _ _ _ Mark CallOp)as(_ & _ & Args);exact Args.
}
subst xs.
destruct(Yhjk en on p Code AtOp Wrapper)as(site & caller & args & ls & rt & AtRead & Call & Entry & -> & -> & Role).
do 7 eexists;repeat first[eassumption|reflexivity|split].
Qed.
End QbOs.

Module QdrE.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQk Qav4 QT QQ QeV Qab Qd7 QfY QJ Qbv Qbf QaG QN Qad Qam Qae.

Open Scope N_scope.

Local Abbreviation copy_body := (Yh guestFn_acct_copy).




Local Example copy_decl:
FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
Yeu(strlit "acct_copy")=true.
Proof. vm_compute;split;reflexivity. Qed.
End QdrE.

Module QcYC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QdrE QOm QT QU Qax Qan QQ Qdc QeV Qab Qd7 QfY Qaf Qao QJ Qbv Q4K QaG QN Q8m Qbm1 Qaa QG Qam.

Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).
Local Abbreviation account_body := (Yh guestFn_get_account).
Local Abbreviation optional_body := (Yh guestFn_get_account_optional).
Local Definition YlBI:=Eval vm_compute in call_closure 5000[](Qdc.callees move_body).
Local Definition Yezw f:=existsb(fun k=>bool_decide(k=f))YlBI.

Local Example recipient_binding_checked:
forallb(YaE YakY Yezw)(functions guestAst)=true /\
scoped_slot(strlit "recipient")YakY Yezw move_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yffi {F}(en caller:state 64 F)site key:
code en=Yi ->reached move_body en site caller ->YakY site=true ->
Ya en(strlit "recipient")key ->Ya caller(strlit "recipient")key.
Proof.
intros Code Visit Mark Key;unfold Ya.
rewrite(YbkF(strlit "recipient")YakY Yezw
(proj1 recipient_binding_checked)move_body(proj2 recipient_binding_checked)en caller site Code Visit Mark).
exact Key.
Qed.




Local Opaque evaluate.
End QcYC.

Module Q1m.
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
Import QT QU Qn5 Qac Qaf QJ QfY QN1 QKh Qbf QaG QN QbOs QcYC.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation account := (Yh guestFn_get_account).
Local Abbreviation optional := (Yh guestFn_get_account_optional).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation get_optional := (strlit "get_account_optional").

Local Example read_declarations:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\
FLOOKUP Yi get_optional=Some([(strlit "addr",One)],(optional,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque Yi.

Local Lemma YcAk {F}(s:state 64 F)f body read_key key ls rt:
code s=Yi ->
FLOOKUP Yi f=Some([(strlit "addr",One)],(body,One)) ->
Ya s read_key key ->QJ.entry_call s f[Var Local read_key]body ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Decl Key(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Theorem YlBY {F}(en seen:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender:
let R:=fun s=>Yak s bs pl rows n bo arr tx log builder msg fence first in
code en=Yi ->reached move en optional seen ->
Ya en(strlit "sender")sender ->R en ->account_key_phase true en tx sender ->
(forall caller tail,reached move en(DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail)caller ->
exists key,Ya caller(strlit "recipient")key /\R caller /\account_key_phase true caller tx key) ->
exists key,R seen /\account_key_phase true seen tx key /\Ya seen(strlit "addr")key.
Proof.
intros R Code Visit Sender Start SenderPhase Recipient.
destruct(YccX en seen Code Visit)as
(site & caller & args & ls & rt & op_ls & op_rt & At & Called & Entry & Read & -> & Role).
assert(C:code caller=Yi)by exact(YN _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in *.
set(s:=set_locals op_ls(dec_clock a))in *.
assert(Same:Yl s=Yl caller)by reflexivity.
assert(Ca:code a=Yi)by exact C.
assert(Handoff:forall operand key,Ya caller operand key ->
QJ.entry_call caller get[Var Local operand]account ls rt ->
R caller ->account_key_phase true caller tx key ->
R s /\account_key_phase true s tx key /\Ya s(strlit "addr")key).
{ intros operand key Key Call Tables Phase;split.
- exact(Ycd caller s bs pl rows n bo arr tx log builder msg fence first Same Tables).
- split.
+ destruct Phase as[(Linked & Lo & Hi)|Heap].
* left;exact(conj(Y0B caller s tx Same Linked)(conj Lo Hi)).
* right;exact(YJd true caller s tx key Same Heap).
+
exact(YcAk a get_optional optional(strlit "addr")key op_ls op_rt
Ca(proj2 read_declarations)
(YcAk caller get account operand key ls rt C(proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail & -> & ->)].
- exists sender;exact(Handoff(strlit "sender")sender Sender Entry Start SenderPhase).
- destruct(Recipient caller tail At)as(key & Addr & Tables & Phase).
exists key;exact(Handoff(strlit "recipient")key Addr Entry Tables Phase).
Qed.

Theorem YSL {F}(en seen:state 64 F)sender recipient:
code en=Yi ->reached move en account seen ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(Yhjk en seen account Code Visit eq_refl)as(site & caller & args & ls & rt & At & Here & Enter & _ & -> & Role).
destruct Role as[(-> & ->)|(tail & -> & ->)].
- left;exact(YcAk en get account(strlit "sender")sender ls rt Code(proj1 read_declarations)Sender Enter).
- right;exact(YcAk caller get account(strlit "recipient")recipient ls rt(YN _ _ Code _ _ At)(proj1 read_declarations)
(Yffi en caller _ recipient Code At eq_refl Recipient)Enter).
Qed.

Theorem Yffg {F}(en seen:state 64 F)sender recipient:
code en=Yi ->reached move en optional seen ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(YccX en seen Code Visit)as
(site & caller & args & ls & rt & op_ls & op_rt & At & Called & Entry & Read & -> & Role).
assert(C:code caller=Yi)by exact(YN _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in *.
assert(Ca:code a=Yi)by exact C.
assert(Handoff:forall operand key,Ya caller operand key ->
QJ.entry_call caller get[Var Local operand]account ls rt ->
Ya(set_locals op_ls(dec_clock a))(strlit "addr")key).
{ intros operand key Key Call.
exact(YcAk a get_optional optional(strlit "addr")key op_ls op_rt
Ca(proj2 read_declarations)
(YcAk caller get account operand key ls rt C(proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail & -> & ->)].
- left;exact(Handoff(strlit "sender")sender Sender Entry).
- right;apply(Handoff(strlit "recipient")recipient);[|exact Entry].
exact(Yffi en caller _ recipient Code At eq_refl Recipient).
Qed.
End Q1m.

Module QcsP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.

Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate.

Theorem Yez8 input ctxt initial k en fin outcome lower site args
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
YJ site get args ->YcC move en R site get args.
Proof.
intros D start R Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Here s body ls rt r t At Live Enter Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct(YcG s t get args body ls rt r Code(proj2 get_declaration)Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached move en account z).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
refine(YkPi input ctxt initial k move en z t ret bs pl rows n bo arr tx log builder msg fence first
D Root Entered
(Yeb s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)
Sponge _ Run).
intros u v value Visit Ready Read.
destruct(Yffg en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(Yb9n input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first sender D(Yn _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge From SenderRange Read).
- exact(Yb9n input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first recipient D(Yn _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge To RecipientRange Read).
Qed.

Theorem Yjdc input ctxt initial k en fin outcome lower site caller
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached move en site caller ->Yaia site=true ->R caller.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer
Before After Log Cap At Mark.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(Range:forall addr,YcL bs addr ->Yol tx addr).
{ intros addr[Older|High];[left;lia|right;exact High]. }
exact(YjaN en caller site bs pl rows n bo arr tx log builder msg fence first sender recipient
(path_mapped _ _ _ _ Map Root)Live Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)
Order Buffer Before After Log Cap
(fun p args Here=>Yez8 input ctxt initial k en fin outcome lower p args
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Here)At Mark).
Qed.
End QcsP.

Module QcGc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.

Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Import QcsP Qn5 QeR QKh QN1 Qaf3 QrC QaA Qeu QaO QfY QaI Qa4 Qaq Qad QcYC QaG Qar.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Lemma YdAc {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
YcL bs addr ->account_key_phase true s tx addr.
Proof.
intros(Layout & (Read & _) & Floor & Links) [Older|High];[right|left;exact(conj Read High)].
pose proof Layout as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
destruct Read as(hp & row & H & Slot & Ready & Width).
exists hp,row;refine(conj H(conj Slot(conj Ready(conj Width _)))).
unfold Ya4S,Y5y,YaJ5;left;rewrite Width.
pose proof(Floor(Build_record_table 8 20 24 32)(Yv row)
(or_introl eq_refl)(proj2 Slot))as Sep;clear - Older BsTx Sep;lia.
Qed.
Theorem Yjec input ctxt initial k en fin outcome lower seen
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached move en(Yh guestFn_get_account_optional)seen ->
exists addr,Yak seen bs pl rows n bo arr tx log builder msg fence first /\
account_key_phase true seen tx addr /\Ya seen(strlit "addr")addr.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Visit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(YN _ _(proj1 Map)_ _ Root)as Code.
apply(YlBY en seen bs pl rows n bo arr tx log builder msg fence first sender Code Visit Sender
(proj1 Live)(YdAc en bs pl rows n bo arr tx log builder msg fence first sender Live SenderRange)).
intros caller tail At;exists recipient.
split;[exact(Yffi en caller _ recipient Code At eq_refl Recipient)|].
pose proof(Yjdc input ctxt initial k en fin outcome lower _ caller
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Live Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap At eq_refl)as Ready.
exact(conj(proj1 Ready)(YdAc caller bs pl rows n bo arr tx log builder msg fence first recipient Ready RecipientRange)).
Qed.
End QcGc.

Module Qa22.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa6G.
Import QT QBZ QU Qbpv Q6Q QaD QNI QaM QQ Qa6 Qab Qe7 Qd7 Qag Q4K Qaf Qao QJ Qbv Qaa QN QdY Qaz Qby Qam.

Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target YakY[]move=Some receiver_balance_suffix /\
YakY receiver_balance_suffix=true /\YJ receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import Qav4 Qbpu Qbm1 Qbm0 Qbo Qad Qae Qc5 QeV QaV.
Import alignment.
Local Example move_writer_decls:
FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
Yeu(strlit "acct_copy")=true /\Yeu(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QjN Qac.
Local Opaque Yi.
Theorem YaZr {F}(en t:state 64 F)(R:state 64 F->Prop)ret:
mapped en ->R en ->
(forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
(forall p args,YJ p getter args ->YcC move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(YgP _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(YaZs en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ya0V en pre R M Init Same Read At)as Before.
destruct(YaZq en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YP _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(YcG x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(YaZn u y h v Mx Ptr Al Max Body)as Frame.
destruct(Yaur u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YP _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ destruct(YcG x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(YbQ _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(YkQT s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(Yn _ _ _ _ _ _ Found At)). }
destruct(Yjy _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qa22.

Module Q97.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.

Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import QcsP QcGc Qa22 Qvz Qc5 Qn5 QabN QbZ Qcp Qag Qac.
Import Parameters.
Theorem YgaR input ctxt initial k en fin value lower a
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
scratchStart<=w2n a ->YQ3 move en a ->R fin /\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ memory x a=memory en a).
assert(Range:forall addr,YcL bs addr ->Yol tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YaZr en fin P value M(conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables & Word);split.
+ exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ now rewrite(f_equal fst Same:memory y=memory x).
- intros x((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My((Tables & Idx & Floor & Links) & Word)Frame Upper _ _;split.
+ exact(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ now rewrite(Upper a High).
- intros site args Here x body ls rt r y At(Tables & Word)Enter Run Flow;split.
+ exact(Yez8 input ctxt initial k en fin _ lower site args bs pl rows n bo arr tx log builder msg fence first
sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here x body ls rt r y At Tables Enter Run Flow).
+ pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
assert(Optional:YgWW move en a).
{ intros u last rv Seen Read.
destruct(Yjec input ctxt initial k en fin _ lower u bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Seen)
as(key & Ready & Phase & Addr).
exact(Yczx move en u last key rv a bs pl rows n bo arr tx log builder msg fence first
M Seen Ready Phase Addr High Witness Read). }
exact(eq_trans(Yga5 input ctxt initial k move en(set_locals ls(dec_clock x))y v a D Root Optional
(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)High Run)Word).
- intros u last rv Seen(Ready & Word)Run.
destruct(Yf9U en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New & Upper).
exact(conj New(eq_trans(Upper a High)Word)).
Qed.
End Q97.

Module QB0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY QT QU QQ Qab QdW Q3B Qag Qaf Qao QJ QN.

Local Lemma Ygkl {F}(s:state 64 F)msg offset value:
Ya s(strlit "msg")msg ->memaddrs s(msg+n2w offset)%w ->
Yj s msg offset=panSem.Word value ->
eval s(panLang.Load One(increment(strlit "msg")(n2w offset)))=Some(ValWord value).
Proof.
intros Msg Domain Cell.
cbn[eval];rewrite(Ybc _ _ _ _ Msg);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[|contradiction].
unfold Yj in Cell;rewrite Cell;reflexivity.
Qed.

Local Example prologue_move_decl:
exists amount,FLOOKUP Yi(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(Yh guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem Y8B {F}(en caller:state 64 F)site args body ls rt ev msg from dst:
mapped en ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->
Yj en ev 112=panSem.Word msg ->
memaddrs en(msg+n2w 16)%w ->Yj en msg 16=panSem.Word from ->
memaddrs en(msg+n2w 32)%w ->Yj en msg 32=panSem.Word dst ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
let entry:=set_locals ls(dec_clock caller)in
body=Yh guestFn_move_ether /\Yx entry=Yx en /\
Ya entry(strlit "sender")from /\Ya entry(strlit "recipient")dst.
Proof.
intros Map At Called Ev Domain Msg FromDomain Sender ToDomain Recipient Enter entry.
pose proof(path_mapped _ _ _ _ Map At)as Mc.
pose proof(YbiG en caller site args(proj1 Map)At Called)as Same.
pose proof(Ybwn en caller site args(proj1 Map)At Called)as ->.
assert(Loc:Ya caller(strlit "msg")msg).
{ exact(YbMy en caller site _ msg(proj1 Map)At Called
(YUX _ _ _ Ev Domain Msg)). }
assert(Dom:memaddrs caller=memaddrs en)by(rewrite(proj2 Mc),(proj2 Map);reflexivity).
assert(Mem:memory caller=memory en)by exact(f_equal fst Same).
assert(A:eval caller(panLang.Load One(increment(strlit "msg")(n2w 16)))=Some(ValWord from)).
{ apply(Ygkl _ msg 16);[exact Loc|now rewrite Dom|unfold Yj;now rewrite Mem]. }
assert(B:eval caller(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord dst)).
{ apply(Ygkl _ msg 32);[exact Loc|now rewrite Dom|unfold Yj;now rewrite Mem]. }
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
unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End QB0.

Module QC6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QjC Qcp QT Qdd QcA Qax Qiq QbO QiB Qbi Qj5 QcS QQ Qdc Qat Qf9 QdW Qaf QJ QN QlF QLN QG Qjv Qae.

Open Scope N_scope.

Import QcrO.

Import QdC Qau QaD2 Qaj Qss Qcs Qai QV8 Qaa.

Theorem Yahv input ctxt initial k en s t value a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start prologue en ->
reached prologue en after_block_read s ->scratchStart<=w2n a ->
YdS(w2n a)(globals en) ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(YN _ _(proj1 Map)_ _ Pro)as Code.
pose proof(Qau.Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Pro Read)as Visit.
destruct(YgHp en s(w2n a)Code Order Read)as(fp & sp & Fp & Sp & Range).
destruct(YgLd start s Map Base Visit)as(hp & Heap & _ & Fit & _).
destruct nibble_global_sources as(Only & Observe & Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Yb1i YNf 64 Small eq_refl _ _ D)as Init.
destruct(Yb7E YNf 64 Small Only Observe Callees start Map Base Init
after_block_read s Visit)as(buf & Buf & End).
exact(YadZ input ctxt initial k s t value buf a hp sp lower D Visit Above
Heap Fit Sp(proj2 Range)Releases Pairs Low Buf ltac:(lia)Run).
Qed.
End QC6.

Module QcYD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA Qbe QY QT QP5 QaqP QU Qax Qdl QZ QQ Qdc Qbc QeV Qab Qd7 Qac Qag Qaf Qao Qaq6 QJ Qbv Qmy QaG QQ3 QN Qaq Qar Qaz Qby QaO Qad Qam QaT Qae.

Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Local Abbreviation sk_make := (Yh guestFn_sk_make).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem YkPF {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret off:
mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
off+8<=72 ->Yj t tx off=Yj s tx off.
Proof.
intros Map Layout Visit Run Fit.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Hi0 & Bs & Tx & Fence & Msg & First & Block & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(YZb en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Own:YR bs pl rows n bo arr tx log builder fence first tx 72).
{ left;right;split;reflexivity. }
destruct(Bounds tx 72 Own)as(Low & Width & End).
subst tab;unfold Yj.
apply(YjU s t hp row key(n2w 1)ret Ready Hp Hi
(path_mapped _ _ _ _ Map Visit)T K V Run tx 72);try assumption.
- exact(proj1(YeZ _ _)Apart tx 72 Own).
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qdc.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(YaE Y7E in_clear)(functions guestAst)=true /\
reached_prefix_check Y7E in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
Yeu(strlit "htab_set")=true /\Yeu(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.

Theorem YjXd {F}(en s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first:
mapped en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->
w2n(YE bs)+64<=w2n tx ->
(forall z,reached clear_storage en table_set z ->
Yak z bs pl rows n bo arr tx log builder msg fence first) ->
(forall z,reached clear_storage en sk_make z ->
FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))) ->
reached clear_storage en journal_del s ->
Yj s tx 32=Yj en tx 32.
Proof.
intros Map Layout Buffer Tables Key Visit.
assert(TxFit:w2n tx+72<=dimword 64).
{ destruct Layout as(hp & xs & ys & zs & Ptr & Align & Hi & Bs & Tx & Fence & Msg & First & _).
pose proof(w2n_lt hp);lia. }
destruct(Yh4k en s(proj1 Map)Visit)
as(site & caller & At & Mark & Entry).
set(P:=fun z:state 64 F=>Yj z tx 32=Yj en tx 32).
assert(Same:forall u v,Yx v=Yx u ->P u ->P v).
{ intros u v Data Old;unfold P,Yj in *;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed & Check).
assert(Before:P caller).
{ refine(reached_prefix_sound Y7E in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en site caller(proj1 Map)(reached_root _ _)eq_refl At Mark).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(Ydf _(@YbP F 10)p Good u v out
(YN _ _(proj1 Map)_ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(YN _ _(proj1 Map)_ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in *.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs & Args & Lookup & Tick).
destruct clear_prefix_decls as(SetDecl & KeyDecl & SetQuiet & KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+ rewrite Code in Lookup;refine(Same u v _ Live).
exact(@YbP F 10 f Pure vs body ls rt Lookup z v out Code Run).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(YcG u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(ret & ->).
pose proof(Yai u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
unfold P;rewrite(YkPF en z v bs pl rows n bo arr tx
log builder msg fence first ret 32 Map(Tables z AtBody)AtBody Run ltac:(lia));exact Live.
+ unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(YcG u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(ret & ->).
pose proof(Yai u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(Yjn z v(YE bs)ret Code(Key z AtBody)
ltac:(pose proof(w2n_lt tx);lia)Run)as(_ & Words).
unfold P,Yj;rewrite Words.
* exact Live.
* right;rewrite Yq by lia;lia. }
change(Yj(Yl s)tx 32=Yj en tx 32);rewrite Entry;exact Before.
Qed.
End QcYD.

Module Qae4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qei QJ Qac Qag Qbe Qaf QN QT.

Open Scope N_scope.

Local Definition set_body:=Yh guestFn_set_account.
Local Definition delete_storage_body:=Yh guestFn_destroy_storage.
Local Definition destroy_body:=Yh guestFn_destroy_account.
Local Definition commit_body:=Yh guestFn_modify_state_commit.

Local Definition account_writes f:bool:=
bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=
account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.

Local Example commit_control_checked:
checked_frame_control(fun _=>false)account_writes destroy_body=true /\
checked_frame_control(fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_leaf_declarations:
FLOOKUP Yi(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP Yi(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi evaluate.

Definition YkPl {F} root(start:state 64 F)a:Prop:=
forall body s t value,
(body=set_body \/body=delete_storage_body) ->reached root start body s ->
evaluate(body,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.

Theorem YkQC {F} root(start s t:state 64 F)a ret:
code start=Yi ->YkPl root start a ->
reached root start commit_body s ->evaluate(commit_body,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code Writes Visit Run.
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_leaf_declarations as(SetDecl & StorageDecl & DestroyDecl).
assert(Leaf:YwI root start P account_writes).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold account_writes in Allowed;apply orb_true_iff in Allowed as[Name|Name];
apply bool_decide_spec in Name;subst f;unfold lookup_code in Lookup;
[rewrite SetDecl in Lookup|rewrite StorageDecl in Lookup];
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup|injection Lookup as <- _ _|discriminate Lookup];
unfold P in *;change(memory v a=memory s a).
- rewrite(Writes _ _ _ _(or_introl eq_refl)At Eval);exact Before.
- rewrite(Writes _ _ _ _(or_intror eq_refl)At Eval);exact Before. }
assert(Commit:YwI root start P commit_calls).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold commit_calls in Allowed;repeat rewrite orb_true_iff in Allowed;destruct Allowed as[[LeafName|Destroy]|Pure].
- exact(Leaf _ _ _ _ _ LeafName Lookup _ _ _ At Eval Before).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite DestroyDecl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(YKw root start P Code(fun _=>false)account_writes Leaf
ltac:(intros p No;discriminate No)destroy_body(proj1 commit_control_checked)
u v _ At Eval Logic.I Before).
- pose proof(YN _ _ Code _ _ At)as Cu.
pose proof(YbP 8 f Pure vs body ls rt Lookup u v _ Cu Eval)as Same.
unfold P in *;change(memory v a=memory s a).
pose proof(f_equal fst Same)as Mem;change(memory v=memory u)in Mem;rewrite Mem;exact Before. }
exact(YKw root start P Code(fun _=>false)commit_calls Commit
ltac:(intros p No;discriminate No)commit_body(proj2 commit_control_checked)
s t _ Visit Run Logic.I eq_refl).
Qed.

Import SourceSemantics Parameters.
Import QG Qau QQ Qaj Qab Qby Qt4 Qbw Qam Qaa.




















Local Transparent Yi.
End Qae4.

Module QbXM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbe QY QT Qbpt Qbwv QcYD QU Qdl QaD QQ Qbc Qab Qac Qag Qaf QJ Qei QaG Qaa QN Qaz Qby Qam Qae4 Qae.

Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation set_account := (Yh guestFn_set_account).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Local Abbreviation journal_set := (Yh guestFn_jset).
Local Abbreviation Yxy := (Yh guestFn_sk_make).

Definition YeCI {F}(s:state 64 F)log:Prop:=
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)).

Definition Yhbz {F}(s:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
R s /\(forall z,reached clear_storage s table_set z ->R z) /\
(forall z,reached clear_storage s Yxy z ->
FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))) /\
(forall z,reached clear_storage s journal_del z ->R z /\YeCI z log).

Local Definition is_mark f:=bool_decide(f=strlit "htab_set").
Local Definition is_key f:=bool_decide(f=strlit "sk_make").
Local Definition Ygdd f:=bool_decide(f=strlit "jdel").
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Definition clear_callee f:=arithmetic_reader 10 f||is_mark f||is_key f||Ygdd f.

Local Example commit_high_control:
checked_frame_control(fun _=>false)clear_callee clear_storage=true /\
checked_frame_control(fun _=>false)is_jset set_account=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_high_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yxy,One)) /\
FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)) /\
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(journal_set,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.

Theorem YgWB {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>Yak state bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Yhbz s R bs log ->w2n bs+80<=w2n log ->
w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros R Map(Layout & Marks & Key & Deletes)Before After Buffer High Run.
pose proof Layout as(hp & xs & ys & zs & H & Al & Hi & Bs & Tx & Fence & Msg & First & _ & Ts & _).
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_high_decls as(SetDecl & KeyDecl & DeleteDecl & _).
assert(Callees:YwI clear_storage s P clear_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Keep.
unfold clear_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|Mark]|Make]|Delete].
- pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
pose proof(@YbP F 10 f Pure vs body ls sh Lookup u v _ Code Eval)as Same.
change(memory v a=memory s a);rewrite(f_equal fst Same:memory v=memory u);exact Keep.
- unfold is_mark in Mark;apply bool_decide_spec in Mark;subst f.
unfold lookup_code in Lookup;rewrite SetDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
change(memory v a=memory s a).
rewrite(Yczu s u v bs pl rows n bo arr tx log builder msg
fence first value a Map(Marks u Visit)Visit Eval High);exact Keep.
- unfold is_key in Make;apply bool_decide_spec in Make;subst f.
unfold lookup_code in Lookup;rewrite KeyDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
destruct(Yjn u v(YE bs)value Code(Key u Visit)
ltac:(pose proof(w2n_lt hp);lia)Eval)as(_ & Words).
change(memory v a=memory s a);rewrite Words;[exact Keep|right;change scratchStart with(w2n Yy)in High;lia].
- unfold Ygdd in Delete;apply bool_decide_spec in Delete;subst f.
unfold lookup_code in Lookup;rewrite DeleteDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
destruct(Deletes u Visit)as(Tables & Log & Cap).
pose proof(YjXd s u bs pl rows n bo arr tx log builder msg fence first
Map Layout Buffer Marks Key Visit)as Outer.
change(memory v a=memory s a).
rewrite(Yczt s u v bs pl rows n bo arr tx log builder msg
fence first value a Map Tables Ts Outer Before After Log Cap Visit Eval High);exact Keep. }
exact(YKw clear_storage s P(proj1 Map)(fun _=>false)clear_callee
Callees ltac:(intros p No;discriminate No)clear_storage(proj1 commit_high_control)
s t _(reached_root _ _)Run Logic.I eq_refl).
Qed.

Definition YeiT {F}(en:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
(forall u,reached commit en journal_set u ->R u /\YeCI u log) /\
(forall u,reached commit en clear_storage u ->Yhbz u R bs log).

Theorem YkPG {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>Yak state bs pl rows n bo arr tx log builder msg fence first in
mapped en ->YeiT en R bs log ->w2n bs+80<=w2n log ->
w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros R Map(Journal & Clear)Before After Buffer High Run.
refine(YkQC commit en en t a ret(proj1 Map)_(reached_root _ _)Run).
intros body u v value[->| ->]Visit Eval.
- set(P:=fun z:state 64 F=>memory z a=memory u a).
assert(Setter:YwI set_account u P is_jset).
{ intros f vs p ls rt Allowed Lookup s z rv At Run' Keep.
unfold is_jset in Allowed;apply bool_decide_spec in Allowed;subst f.
unfold lookup_code in Lookup;rewrite(proj2(proj2(proj2 commit_high_decls)))in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
pose proof(Yn _ _ _ _ _ _ Visit At)as Within.
destruct(Journal s Within)as(Tables & Log & Cap).
change(memory z a=memory u a).
rewrite(Ybkc en s z bs pl rows n bo arr tx log builder msg fence
first rv a Map Tables Before After Log Cap Within Run' High);exact Keep. }
exact(YKw set_account u P(YN _ _(proj1 Map)_ _ Visit)
(fun _=>false)is_jset Setter ltac:(intros p No;discriminate No)set_account(proj2 commit_high_control)
u v _(reached_root _ _)Eval Logic.I eq_refl).
- exact(YgWB u v bs pl rows n bo arr tx log builder msg fence
first value a(path_mapped _ _ _ _ Map Visit)(Clear u Visit)Before After Buffer High Eval).
Qed.
End QbXM.

Module Qfg.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcp QT Qdd QU Qaj QbXM QaD QQ QbZ QacF Qn5 Qab Qai QkG QdW QC6 Qaf Qao QJ QaG Qaz Qaa QN QG Qam QabN.

Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).
Local Abbreviation optional_body := (Yh guestFn_get_account_optional).

Local Abbreviation commit := (Yh guestFn_modify_state_commit).

Definition YktR {F}(en:state 64 F):Prop:=
(forall s t value,
reached move_body en commit s ->
evaluate(commit,s)=(Some(panSem.Return value),t) ->
exists bs pl rows n bo arr tx log builder msg fence first,
YeiT s
(fun z=>Yak z bs pl rows n bo arr tx log builder msg fence first)bs log /\
w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\w2n(YE bs)+64<=w2n tx) /\
(forall s t value,
reached move_body en optional_body s ->
evaluate(optional_body,s)=(Some(panSem.Return value),t) ->
exists key bs pl rows n bo arr tx log builder msg fence first,
Yak s bs pl rows n bo arr tx log builder msg fence first /\
account_key_phase true s tx key /\Ya s(strlit "addr")key).

Definition YgMa {F}(en:state 64 F):Prop:=
forall move,reached prologue en move_body move ->YktR move.

Local Example prologue_move_decl:
exists amount,FLOOKUP Yi(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],(move_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem YkiW input ctxt initial k en r fin a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->
lower<=clock fin ->scratchStart<=w2n a ->YdS(w2n a)(globals en) ->
YgMa en ->
YgHo start en a.
Proof.
intros D start Earlier Saved Pro Whole Low Above Order Rows site s args body ls rt At Called Entry Global.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(YN _ _(proj1 Map)_ _ Pro)as Code.
destruct prologue_move_decl as(amount & Decl).
pose proof Entry as(vs & Args & Look & Tick).
pose proof(Yai s _ _ _ _ _ _ _ _(YN _ _ Code _ _ At)Decl Look)as ->.
set(move:=set_locals ls(dec_clock s))in *.
assert(Within:reached prologue en move_body move).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(path_mapped _ _ _ _ Map Global)as Mm.
destruct(Rows move Within)as(Commit & Optional).
assert(Witness:YQ3 move_body move a).
{ intros u v value Visit Run.
pose proof(Yn _ _ _ _ _ _ Within Visit)as Actual.
pose proof(Ya4 _ _ _ _ _ _ _ _ Actual Whole Run)as Time.
exact(Yahv input ctxt initial k en u v value a lower
D Earlier Saved ltac:(lia)Pro Actual Above Order Run). }
intros fn u v value[->| ->]Visit Run.
- refine(Yga5 input ctxt initial k move_body move u v value a
D Global _ Visit Above Run).
intros entry last result ReadAt Eval.
destruct(Optional entry last result ReadAt Eval)
as(key & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Tables & Phase & Addr).
exact(Yczx move_body move entry last key result a bs pl rows n bo arr tx
log builder msg fence first Mm ReadAt Tables Phase Addr Above Witness Eval).
- destruct(Commit u v value Visit Run)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Layout & Before & After & Buffer).
exact(YkPG u v bs pl rows n bo arr tx log builder msg fence
first value a(path_mapped _ _ _ _ Mm Visit)Layout Before After Buffer Above Run).
Qed.
End Qfg.

Module Q9X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qax Qak Qdu Qbi Qdc Qat QkG QdW Qaf Qao QJ QbG QN.

Open Scope N_scope.

Local Definition move_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qdc.callees YjT).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_move_away_from_transfer_branch:
forallb(YaE move_site dispatch_name)(functions guestAst)=true /\
excludes_site move_site dispatch_name YjT=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya7(strlit "ev")112)(Seq Yug YjT)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match Yug with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
Yug=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate Yi.

Local Lemma zero_transfer_guard {F}(en:state 64 F)msg:
memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->
eval(YBV en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=YBV en msg).
pose proof(Ybc s(strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(YNt s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))
with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0)then n2w 1 else n2w 0))
|_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.

Theorem YlUx {F}(en caller:state 64 F)site args ev msg:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->
reached prologue en site caller ->YJ site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:move_site site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed & Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & First)].
{ pose proof(YaT move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(Ya5 _ _ _ _ Rest)as[(<- & <-)|(body & entry & Step' & Rest')];[discriminate Move|].
pose proof(YUX en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ya7 _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as <- end.
set(s:=YBV en msg)in *.
destruct(Ya5 _ _ _ _ Rest')as[(<- & <-)|(body & at_body & Edge & Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya5 _ _ _ _ Within)as[(<- & <-)|(body & selected & Branch & After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>
is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;
rewrite Off in Tested;injection Tested as <-
end.
change(reached panLang.Skip s site caller)in After.
pose proof(YaT move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaT move_site dispatch_name Closed YjT at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Q9X.
